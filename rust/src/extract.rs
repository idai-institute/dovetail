//! Typed syntax export plus translation-validated control-flow lowering.
//! Syntax, aggregate layout, pattern export and helper expansion are trusted;
//! Lean checks the subsequent structured-command to CFG translation independently.
use proc_macro2::Span;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use syn::{spanned::Spanned, BinOp, Expr, FnArg, Item, Pat, Stmt, Type};

type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Value {
    Constant {
        value: u64,
    },
    Register {
        register: usize,
    },
    Binary {
        op: String,
        left: Box<Value>,
        right: Box<Value>,
    },
}
#[derive(Clone, Serialize)]
struct Instruction {
    op: String,
    dst: usize,
    args: Vec<Value>,
    yes: usize,
    no: usize,
    line: usize,
}
#[derive(Serialize)]
struct Function {
    name: String,
    entry: usize,
    registers: usize,
    parameters: Vec<usize>,
    body: Vec<Command>,
    controls: Vec<Control>,
    code: Vec<Instruction>,
}
#[derive(Serialize)]
struct Program {
    schema: &'static str,
    functions: Vec<Function>,
}
// keep: Structured syntax is exported independently of its subsequent CFG lowering.
#[derive(Clone, Serialize, PartialEq, Eq, PartialOrd, Ord)]
struct Command {
    op: String,
    dst: usize,
    args: Vec<Value>,
    yes: Vec<Command>,
    no: Vec<Command>,
    line: usize,
}
#[derive(Clone, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Control {
    Done,
    Seq {
        command: Command,
        tail: Box<Control>,
    },
    Loop {
        condition: Value,
        body: Vec<Command>,
        after: Box<Control>,
    },
}
fn prepend(body: &[Command], mut tail: Control) -> Control {
    for command in body.iter().rev() {
        tail = if command.op == "loop" {
            Control::Loop {
                condition: command.args[0].clone(),
                body: command.yes.clone(),
                after: Box::new(tail),
            }
        } else {
            Control::Seq {
                command: command.clone(),
                tail: Box::new(tail),
            }
        };
    }
    tail
}
fn loop_target(control: &Control, is_break: bool) -> Control {
    match control {
        Control::Done => Control::Done,
        Control::Seq { tail, .. } => loop_target(tail, is_break),
        Control::Loop { after, .. } => {
            if is_break {
                *after.clone()
            } else {
                control.clone()
            }
        }
    }
}
fn label(
    control: Control,
    controls: &mut Vec<Control>,
    labels: &mut BTreeMap<Control, usize>,
) -> usize {
    if let Some(pc) = labels.get(&control) {
        return *pc;
    }
    let pc = controls.len();
    labels.insert(control.clone(), pc);
    controls.push(control);
    pc
}
fn lower(body: &[Command]) -> Result<(Vec<Instruction>, Vec<Control>)> {
    fn count(body: &[Command]) -> usize {
        body.iter().map(|c| 1 + count(&c.yes) + count(&c.no)).sum()
    }
    // keep: ponytail: explicit continuations duplicate tails; intern them before lifting this proof-artifact limit.
    if count(body) > 512 {
        return Err("unsupported: function exceeds 512 structured commands".into());
    }
    let mut controls = Vec::new();
    let mut labels = BTreeMap::new();
    let mut code = Vec::new();
    label(prepend(body, Control::Done), &mut controls, &mut labels);
    while code.len() < controls.len() {
        let control = controls[code.len()].clone();
        let mut target = |c| label(c, &mut controls, &mut labels);
        let mut i = Instruction {
            op: String::new(),
            dst: 0,
            args: Vec::new(),
            yes: 0,
            no: 0,
            line: 0,
        };
        match control.clone() {
            Control::Done => return Err("unsupported: reachable end without a return".into()),
            Control::Loop {
                condition,
                body,
                after,
            } => {
                i.op = "branch".into();
                i.args.push(condition);
                i.yes = target(prepend(&body, control));
                i.no = target(*after);
            }
            Control::Seq { command, tail } => {
                i.op = command.op;
                i.dst = command.dst;
                i.args = command.args;
                i.line = command.line;
                match i.op.as_str() {
                    "halt" => (),
                    "break" | "continue" => {
                        i.yes = target(loop_target(&tail, i.op == "break"));
                        i.op = "jump".into();
                    }
                    "branch" => {
                        i.yes = target(prepend(&command.yes, *tail.clone()));
                        i.no = target(prepend(&command.no, *tail));
                    }
                    _ => {
                        i.yes = target(*tail);
                        i.no = i.yes;
                    }
                }
            }
        }
        code.push(i);
        if code.len() > 512 {
            return Err("unsupported: function exceeds 512 control points".into());
        }
    }
    Ok((code, controls))
}
#[derive(Deserialize)]
struct TypeRecord {
    start: [usize; 2],
    end: [usize; 2],
    kind: String,
    r#type: String,
    resolved: Option<String>,
}
#[derive(Deserialize)]
struct Typed {
    schema: String,
    pointer_width: u32,
    records: Vec<TypeRecord>,
}
impl Typed {
    fn type_at(&self, span: Span, kind: &str) -> Result<Type> {
        let record = self
            .records
            .iter()
            .find(|r| {
                r.start == [span.start().line, span.start().column]
                    && r.end == [span.end().line, span.end().column]
                    && r.kind == kind
            })
            .ok_or_else(|| error(span, "missing rustc type evidence"))?;
        syn::parse_str(&record.r#type).map_err(|_| error(span, "unsupported inferred type"))
    }
    fn check(&self, span: Span, kind: &str, resolved: Option<&str>) -> Result<()> {
        let start = [span.start().line, span.start().column];
        let end = [span.end().line, span.end().column];
        let matches: Vec<_> = self
            .records
            .iter()
            .filter(|r| r.start == start && r.end == end && r.kind == kind)
            .collect();
        if matches.is_empty() {
            return Err(error(span, "missing rustc type evidence"));
        }
        for record in matches {
            if let Some(expected) = resolved {
                if record.resolved.as_deref() != Some(expected) {
                    return Err(error(span, "effect definition differs from the pinned API"));
                }
            } else if record.r#type != "u64" && record.r#type != "bool" && record.r#type != "usize"
            {
                return Err(error(
                    span,
                    format!(
                        "inferred type {} is outside the scalar subset",
                        record.r#type
                    ),
                ));
            }
        }
        Ok(())
    }
}
#[derive(Clone, PartialEq, Eq)]
enum Shape {
    Scalar,
    Tuple(Vec<Shape>),
    Array(Box<Shape>, usize),
    Record(Vec<(String, Shape)>),
    Enum(Vec<(String, Vec<(String, Shape)>)>),
    Reference(Box<Shape>),
}
impl Shape {
    fn width(&self) -> usize {
        match self {
            Self::Scalar => 1,
            Self::Tuple(fields) => fields.iter().map(Shape::width).sum(),
            Self::Array(element, count) => element.width() * count,
            Self::Record(fields) => fields.iter().map(|(_, s)| s.width()).sum(),
            Self::Enum(variants) => {
                1 + variants
                    .iter()
                    .map(|(_, fields)| fields.iter().map(|(_, s)| s.width()).sum::<usize>())
                    .max()
                    .unwrap_or(0)
            }
            Self::Reference(_) => 0,
        }
    }
    fn has_reference(&self) -> bool {
        match self {
            Self::Reference(_) => true,
            Self::Tuple(fields) => fields.iter().any(Shape::has_reference),
            Self::Array(element, _) => element.has_reference(),
            Self::Record(fields) => fields.iter().any(|(_, s)| s.has_reference()),
            Self::Enum(variants) => variants
                .iter()
                .any(|(_, fields)| fields.iter().any(|(_, s)| s.has_reference())),
            Self::Scalar => false,
        }
    }
}
#[derive(Clone)]
struct Place {
    base: usize,
    shape: Shape,
}
fn array_length(expr: &Expr) -> Result<usize> {
    let Expr::Lit(lit) = expr else {
        return Err(error(
            expr.span(),
            "array lengths and indices must be literal constants",
        ));
    };
    let syn::Lit::Int(value) = &lit.lit else {
        return Err(error(expr.span(), "expected an integer index"));
    };
    value
        .base10_parse()
        .map_err(|_| error(expr.span(), "invalid array length or index"))
}
fn shape(ty: &Type, records: &BTreeMap<String, Item>, depth: usize) -> Result<Shape> {
    if depth > 16 {
        return Err(error(ty.span(), "aggregate nesting exceeds 16"));
    }
    let result = match ty {
        t if scalar(t) => Shape::Scalar,
        Type::Tuple(t) => Shape::Tuple(
            t.elems
                .iter()
                .map(|t| shape(t, records, depth + 1))
                .collect::<Result<_>>()?,
        ),
        Type::Array(t) => {
            let count = array_length(&t.len)?;
            if count > 256 {
                return Err(error(t.span(), "fixed arrays are limited to 256 elements"));
            }
            Shape::Array(Box::new(shape(&t.elem, records, depth + 1)?), count)
        }
        Type::Reference(t) => Shape::Reference(Box::new(shape(&t.elem, records, depth + 1)?)),
        Type::Path(t) if t.qself.is_none() => {
            let segment = t
                .path
                .segments
                .last()
                .ok_or_else(|| error(ty.span(), "empty type path"))?;
            let name = segment.ident.to_string();
            if let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments {
                let args = arguments
                    .args
                    .iter()
                    .map(|arg| match arg {
                        syn::GenericArgument::Type(t) => shape(t, records, depth + 1),
                        _ => Err(error(arg.span(), "expected an Option/Result payload type")),
                    })
                    .collect::<Result<Vec<_>>>()?;
                match (name.as_str(), args.as_slice()) {
                    ("Option", [payload]) => Shape::Enum(vec![
                        ("None".into(), vec![]),
                        ("Some".into(), vec![("0".into(), payload.clone())]),
                    ]),
                    ("Result", [ok, err]) => Shape::Enum(vec![
                        ("Ok".into(), vec![("0".into(), ok.clone())]),
                        ("Err".into(), vec![("0".into(), err.clone())]),
                    ]),
                    _ => {
                        return Err(error(
                            ty.span(),
                            "only Option and Result accept type parameters",
                        ))
                    }
                }
            } else {
                let definition = records.get(&name).ok_or_else(|| {
                    error(
                        ty.span(),
                        format!("inferred type {name} is outside the supported subset"),
                    )
                })?;
                let fields = |fields: &syn::Fields| -> Result<Vec<(String, Shape)>> {
                    fields
                        .iter()
                        .enumerate()
                        .map(|(i, field)| {
                            Ok((
                                field
                                    .ident
                                    .as_ref()
                                    .map(ToString::to_string)
                                    .unwrap_or_else(|| i.to_string()),
                                shape(&field.ty, records, depth + 1)?,
                            ))
                        })
                        .collect()
                };
                match definition {
                    Item::Struct(s) => Shape::Record(fields(&s.fields)?),
                    Item::Enum(e) => Shape::Enum(
                        e.variants
                            .iter()
                            .map(|v| Ok((v.ident.to_string(), fields(&v.fields)?)))
                            .collect::<Result<_>>()?,
                    ),
                    _ => unreachable!(),
                }
            }
        }
        _ => return Err(error(ty.span(), "unsupported aggregate or scalar type")),
    };
    if !matches!(result, Shape::Reference(_))
        && (result.width() == 0 || result.width() > 256 || result.has_reference())
    {
        return Err(error(
            ty.span(),
            "aggregates require 1..256 scalar cells and cannot contain references",
        ));
    }
    Ok(result)
}
struct Builder<'a> {
    functions: &'a BTreeMap<String, usize>,
    helpers: &'a BTreeMap<String, syn::ItemFn>,
    call_stack: Vec<String>,
    records: &'a BTreeMap<String, Item>,
    typed: Option<&'a Typed>,
    locals: BTreeMap<String, Place>,
    registers: usize,
    loops: usize,
}
fn error(span: Span, message: impl std::fmt::Display) -> String {
    format!(
        "{}:{}: unsupported: {message}",
        span.start().line,
        span.start().column + 1
    )
}
fn ident(pat: &Pat) -> Result<String> {
    match pat {
        Pat::Ident(p) if p.by_ref.is_none() && p.subpat.is_none() => Ok(p.ident.to_string()),
        _ => Err(error(pat.span(), "expected a scalar binding")),
    }
}
fn scalar(ty: &Type) -> bool {
    matches!(ty, Type::Path(p) if p.qself.is_none() && (p.path.is_ident("u64") || p.path.is_ident("bool") || p.path.is_ident("usize")))
}
impl Builder<'_> {
    fn register(&mut self) -> usize {
        let n = self.registers;
        self.registers += 1;
        n
    }
    fn command(
        &self,
        op: &str,
        dst: usize,
        args: Vec<Value>,
        yes: Vec<Command>,
        no: Vec<Command>,
        span: Span,
    ) -> Vec<Command> {
        vec![Command {
            op: op.into(),
            dst,
            args,
            yes,
            no,
            line: span.start().line,
        }]
    }
    fn value(&self, expr: &Expr) -> Result<Value> {
        self.value_inner(expr, 0)
    }
    fn place(&self, expr: &Expr) -> Result<Place> {
        match expr {
            Expr::Path(e) if e.qself.is_none() => {
                let name = e
                    .path
                    .get_ident()
                    .ok_or_else(|| error(e.span(), "expected a local place"))?
                    .to_string();
                self.locals
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| error(e.span(), format!("unknown local {name}")))
            }
            Expr::Paren(e) => self.place(&e.expr),
            Expr::Unary(e) if matches!(e.op, syn::UnOp::Deref(_)) => {
                let Place {
                    base,
                    shape: Shape::Reference(inner),
                } = self.place(&e.expr)?
                else {
                    return Err(error(e.span(), "dereference requires a local reference"));
                };
                Ok(Place {
                    base,
                    shape: *inner,
                })
            }
            Expr::Field(e) => {
                let base = self.place(&e.base)?;
                let (fields, index): (Vec<Shape>, usize) =
                    match (&base.shape, &e.member) {
                        (Shape::Tuple(fields), syn::Member::Unnamed(index)) => {
                            (fields.clone(), index.index as usize)
                        }
                        (Shape::Record(fields), syn::Member::Named(name)) => (
                            fields.iter().map(|(_, s)| s.clone()).collect(),
                            fields
                                .iter()
                                .position(|(n, _)| name == n)
                                .ok_or_else(|| error(e.span(), "unknown field"))?,
                        ),
                        _ => return Err(error(
                            e.span(),
                            "field requires a tuple or record; dereference references explicitly",
                        )),
                    };
                let field = fields
                    .get(index)
                    .ok_or_else(|| error(e.span(), "field index out of bounds"))?;
                Ok(Place {
                    base: base.base + fields[..index].iter().map(Shape::width).sum::<usize>(),
                    shape: field.clone(),
                })
            }
            Expr::Index(e) => {
                let Place {
                    base,
                    shape: Shape::Array(element, count),
                } = self.place(&e.expr)?
                else {
                    return Err(error(e.span(), "indexing requires a fixed array local"));
                };
                let index = array_length(&e.index)?;
                if index >= count {
                    return Err(error(e.span(), "array index out of bounds"));
                }
                Ok(Place {
                    base: base + index * element.width(),
                    shape: *element,
                })
            }
            _ => Err(error(
                expr.span(),
                "expected a local, field, array cell, or local dereference",
            )),
        }
    }
    fn values(&self, expr: &Expr, expected: &Shape) -> Result<Vec<Value>> {
        if *expected == Shape::Scalar {
            return Ok(vec![self.value(expr)?]);
        }
        // keep: A local's spelling cannot turn it into a variant constructor.
        if let Ok(place) = self.place(expr) {
            if place.shape != *expected {
                return Err(error(expr.span(), "aggregate shape mismatch"));
            }
            return Ok((place.base..place.base + expected.width())
                .map(|register| Value::Register { register })
                .collect());
        }
        if let Shape::Enum(variants) = expected {
            let (path, positional, named) = match expr {
                Expr::Path(e) => (Some(&e.path), None, None),
                Expr::Call(e) => match &*e.func {
                    Expr::Path(p) => (Some(&p.path), Some(&e.args), None),
                    _ => (None, None, None),
                },
                Expr::Struct(e) if e.rest.is_none() => (Some(&e.path), None, Some(&e.fields)),
                _ => (None, None, None),
            };
            if let Some(path) = path {
                if let Some((tag, (_, fields))) = variants
                    .iter()
                    .enumerate()
                    .find(|(_, (n, _))| path.segments.last().is_some_and(|s| s.ident == n))
                {
                    let mut values = vec![Value::Constant { value: tag as u64 }];
                    for (i, (name, layout)) in fields.iter().enumerate() {
                        let value = positional.and_then(|args| args.get(i)).or_else(|| named.and_then(|fields| fields.iter()
                            .find(|f| matches!(&f.member, syn::Member::Named(n) if n == name)).map(|f| &f.expr)))
                            .ok_or_else(|| error(expr.span(), "missing variant payload"))?;
                        values.extend(self.values(value, layout)?);
                    }
                    values.resize(expected.width(), Value::Constant { value: 0 });
                    return Ok(values);
                }
            }
        }
        match (expr, expected) {
            (Expr::Tuple(e), Shape::Tuple(fields)) if e.elems.len() == fields.len() => e
                .elems
                .iter()
                .zip(fields)
                .map(|(e, s)| self.values(e, s))
                .collect::<Result<Vec<_>>>()
                .map(|v| v.concat()),
            (Expr::Array(e), Shape::Array(element, count)) if e.elems.len() == *count => e
                .elems
                .iter()
                .map(|e| self.values(e, element))
                .collect::<Result<Vec<_>>>()
                .map(|v| v.concat()),
            (Expr::Repeat(e), Shape::Array(element, count)) if array_length(&e.len)? == *count => {
                Ok(vec![self.values(&e.expr, element)?; *count].concat())
            }
            (Expr::Struct(e), Shape::Record(fields)) if e.rest.is_none() => {
                let mut values = Vec::new();
                for (name, field) in fields {
                    let value = e
                        .fields
                        .iter()
                        .find(|f| matches!(&f.member, syn::Member::Named(n) if n == name))
                        .ok_or_else(|| error(e.span(), "missing record field"))?;
                    values.extend(self.values(&value.expr, field)?);
                }
                Ok(values)
            }
            (Expr::Paren(e), _) => self.values(&e.expr, expected),
            _ => {
                let place = self.place(expr)?;
                if place.shape != *expected {
                    return Err(error(expr.span(), "aggregate shape mismatch"));
                }
                Ok((place.base..place.base + expected.width())
                    .map(|register| Value::Register { register })
                    .collect())
            }
        }
    }
    fn assign(&mut self, expr: &Expr, target: &Place, simultaneous: bool) -> Result<Vec<Command>> {
        if target.shape == Shape::Scalar {
            return self.expression(expr, target.base);
        }
        if target.shape.has_reference() {
            return Err(error(expr.span(), "reference reassignment is unsupported"));
        }
        match expr {
            Expr::Call(e) if matches!(&*e.func, Expr::Path(p) if p.path.get_ident().is_some_and(|n| self.helpers.contains_key(&n.to_string()))) => {
                return self.helper(e, target, false)
            }
            Expr::Block(e) => return self.block_to(&e.block, target),
            Expr::Index(e) if array_length(&e.index).is_err() => {
                return self.indexed(e, target, false)
            }
            Expr::Match(e) => return self.match_value(e, target),
            Expr::If(e) => {
                let yes = self.block_to(&e.then_branch, target)?;
                let (_, other) = e
                    .else_branch
                    .as_ref()
                    .ok_or_else(|| error(e.span(), "aggregate if requires else"))?;
                let no = self.assign(other, target, simultaneous)?;
                return Ok(self.command(
                    "branch",
                    0,
                    vec![self.value(&e.cond)?],
                    yes,
                    no,
                    e.span(),
                ));
            }
            _ => (),
        }
        let mut values = self.values(expr, &target.shape)?;
        let mut body = Vec::new();
        // keep: Rust evaluates a whole aggregate before overwriting an aliased destination.
        if simultaneous {
            for value in &mut values {
                let temporary = self.register();
                body.extend(self.command(
                    "set",
                    temporary,
                    vec![value.clone()],
                    vec![],
                    vec![],
                    expr.span(),
                ));
                *value = Value::Register {
                    register: temporary,
                };
            }
        }
        for (offset, value) in values.into_iter().enumerate() {
            body.extend(self.command(
                "set",
                target.base + offset,
                vec![value],
                vec![],
                vec![],
                expr.span(),
            ));
        }
        Ok(body)
    }
    fn indexed(
        &mut self,
        expr: &syn::ExprIndex,
        operand: &Place,
        write: bool,
    ) -> Result<Vec<Command>> {
        let Place {
            base,
            shape: Shape::Array(element, count),
        } = self.place(&expr.expr)?
        else {
            return Err(error(
                expr.span(),
                "dynamic indexing requires a fixed array local",
            ));
        };
        if *element != operand.shape {
            return Err(error(expr.span(), "indexed element shape mismatch"));
        }
        let index = self.register();
        let mut body = self.command(
            "set",
            index,
            vec![self.value(&expr.index)?],
            vec![],
            vec![],
            expr.span(),
        );
        let mut cases = self.command(
            "set",
            65536,
            vec![Value::Constant { value: 0 }],
            vec![],
            vec![],
            expr.span(),
        );
        for offset in (0..count).rev() {
            let test = Value::Binary {
                op: "eq".into(),
                left: Box::new(Value::Register { register: index }),
                right: Box::new(Value::Constant {
                    value: offset as u64,
                }),
            };
            let cell = base + offset * element.width();
            let (dst, value) = if write {
                (cell, operand.base)
            } else {
                (operand.base, cell)
            };
            let mut yes = Vec::new();
            for field in 0..element.width() {
                yes.extend(self.command(
                    "set",
                    dst + field,
                    vec![Value::Register {
                        register: value + field,
                    }],
                    vec![],
                    vec![],
                    expr.span(),
                ));
            }
            cases = self.command("branch", 0, vec![test], yes, cases, expr.span());
        }
        body.extend(cases);
        Ok(body)
    }
    fn pattern(&mut self, pat: &Pat, place: &Place) -> Result<Value> {
        let yes = Value::Constant { value: 1 };
        match pat {
            Pat::Wild(_) => Ok(yes),
            Pat::Ident(p) if p.by_ref.is_none() && p.subpat.is_none() => {
                let name = p.ident.to_string();
                // keep: syn represents `None` as an identifier too. rustc distinguishes
                // constructor patterns from bindings; ignoring this makes None a wildcard.
                let binding = self
                    .typed
                    .ok_or_else(|| error(p.span(), "patterns require rustc evidence"))?
                    .type_at(p.ident.span(), "binding");
                if binding.is_err() {
                    if let Shape::Enum(variants) = &place.shape {
                        if let Some((tag, _)) = variants
                            .iter()
                            .enumerate()
                            .find(|(_, (n, fields))| *n == name && fields.is_empty())
                        {
                            return Ok(Value::Binary {
                                op: "eq".into(),
                                left: Box::new(Value::Register {
                                    register: place.base,
                                }),
                                right: Box::new(Value::Constant { value: tag as u64 }),
                            });
                        }
                    }
                    return Err(error(
                        p.span(),
                        "identifier pattern is not a rustc binding or unit variant",
                    ));
                }
                if self.locals.contains_key(&name) {
                    return Err(error(p.span(), "pattern shadowing is unsupported"));
                }
                self.locals.insert(name, place.clone());
                Ok(yes)
            }
            Pat::Tuple(p) => {
                let Shape::Tuple(fields) = &place.shape else {
                    return Err(error(p.span(), "tuple pattern shape mismatch"));
                };
                if p.elems.len() != fields.len() {
                    return Err(error(p.span(), "tuple pattern arity mismatch"));
                }
                let mut base = place.base;
                let mut condition = yes;
                for (pat, field) in p.elems.iter().zip(fields) {
                    let test = self.pattern(
                        pat,
                        &Place {
                            base,
                            shape: field.clone(),
                        },
                    )?;
                    condition = Value::Binary {
                        op: "and".into(),
                        left: Box::new(condition),
                        right: Box::new(test),
                    };
                    base += field.width();
                }
                Ok(condition)
            }
            Pat::Path(_) | Pat::TupleStruct(_) | Pat::Struct(_) => {
                let (path, positional, named) = match pat {
                    Pat::Path(p) => (&p.path, None, None),
                    Pat::TupleStruct(p) => (&p.path, Some(&p.elems), None),
                    Pat::Struct(p) => (&p.path, None, Some(&p.fields)),
                    _ => unreachable!(),
                };
                let variant = path.segments.last().unwrap().ident.to_string();
                let (tag, fields) = match &place.shape {
                    Shape::Enum(variants) => {
                        let (tag, (_, fields)) = variants
                            .iter()
                            .enumerate()
                            .find(|(_, (n, _))| *n == variant)
                            .ok_or_else(|| error(pat.span(), "unknown variant"))?;
                        (Some(tag), fields)
                    }
                    Shape::Record(fields) => (None, fields),
                    _ => return Err(error(pat.span(), "expected a record or enum pattern")),
                };
                let mut condition = if let Some(tag) = tag {
                    Value::Binary {
                        op: "eq".into(),
                        left: Box::new(Value::Register {
                            register: place.base,
                        }),
                        right: Box::new(Value::Constant { value: tag as u64 }),
                    }
                } else {
                    yes
                };
                let mut base = place.base + usize::from(tag.is_some());
                for (i, (name, field)) in fields.iter().enumerate() {
                    let subpattern = positional.and_then(|p| p.get(i)).or_else(|| {
                        named.and_then(|p| {
                            p.iter()
                                .find(|f| matches!(&f.member, syn::Member::Named(n) if n == name))
                                .map(|f| &*f.pat)
                        })
                    });
                    if let Some(pat) = subpattern {
                        let test = self.pattern(
                            pat,
                            &Place {
                                base,
                                shape: field.clone(),
                            },
                        )?;
                        condition = Value::Binary {
                            op: "and".into(),
                            left: Box::new(condition),
                            right: Box::new(test),
                        };
                    }
                    base += field.width();
                }
                Ok(condition)
            }
            _ => Err(error(pat.span(), "unsupported match pattern")),
        }
    }
    fn value_inner(&self, expr: &Expr, depth: usize) -> Result<Value> {
        if depth > 32 {
            return Err(error(
                expr.span(),
                "expression nesting exceeds the portable object limit of 32",
            ));
        }
        if matches!(
            expr,
            Expr::Lit(_)
                | Expr::Path(_)
                | Expr::Binary(_)
                | Expr::Field(_)
                | Expr::Index(_)
                | Expr::Unary(_)
        ) {
            if let Some(typed) = self.typed {
                typed.check(expr.span(), "expression", None)?;
            }
        }
        Ok(match expr {
            Expr::Lit(e) => match &e.lit {
                syn::Lit::Int(x)
                    if x.suffix().is_empty() || x.suffix() == "u64" || x.suffix() == "usize" =>
                {
                    Value::Constant {
                        value: x.base10_parse().map_err(|e| error(x.span(), e))?,
                    }
                }
                syn::Lit::Bool(x) => Value::Constant {
                    value: u64::from(x.value),
                },
                _ => return Err(error(e.span(), "only u64 and bool literals are supported")),
            },
            Expr::Path(_) | Expr::Field(_) | Expr::Index(_) | Expr::Unary(_) => {
                let place = self.place(expr)?;
                if place.shape != Shape::Scalar {
                    return Err(error(expr.span(), "expected a scalar field"));
                }
                Value::Register {
                    register: place.base,
                }
            }
            Expr::Paren(e) => self.value_inner(&e.expr, depth + 1)?,
            Expr::Group(e) => self.value_inner(&e.expr, depth + 1)?,
            Expr::Cast(e) if matches!(&*e.ty, Type::Path(p) if p.path.is_ident("u64") || p.path.is_ident("usize")) =>
            {
                if self.typed.is_none_or(|t| t.pointer_width != 64) {
                    return Err(error(e.span(), "word casts require a 64-bit rustc target"));
                }
                self.value_inner(&e.expr, depth + 1)?
            }
            Expr::Binary(e) => {
                let op = match e.op {
                    BinOp::Add(_) => "add",
                    BinOp::Sub(_) => "sub",
                    BinOp::Mul(_) => "mul",
                    BinOp::Div(_) => "div",
                    BinOp::Rem(_) => "rem",
                    BinOp::Eq(_) => "eq",
                    BinOp::Ne(_) => "ne",
                    BinOp::Lt(_) => "lt",
                    BinOp::Le(_) => "le",
                    BinOp::Gt(_) => "gt",
                    BinOp::Ge(_) => "ge",
                    BinOp::And(_) => "and",
                    BinOp::Or(_) => "or",
                    _ => return Err(error(e.span(), "unsupported binary operator")),
                };
                Value::Binary {
                    op: op.into(),
                    left: Box::new(self.value_inner(&e.left, depth + 1)?),
                    right: Box::new(self.value_inner(&e.right, depth + 1)?),
                }
            }
            _ => {
                return Err(error(
                    expr.span(),
                    "expected a scalar expression; effects must be separate awaited statements",
                ))
            }
        })
    }
    fn match_value(&mut self, e: &syn::ExprMatch, target: &Place) -> Result<Vec<Command>> {
        let ty = self
            .typed
            .ok_or_else(|| error(e.span(), "match requires rustc type evidence"))?
            .type_at(e.expr.span(), "expression")?;
        let layout = shape(&ty, self.records, 0)?;
        let scrutinee = Place {
            base: self.registers,
            shape: layout,
        };
        self.registers += scrutinee.shape.width();
        let mut body = self.assign(&e.expr, &scrutinee, false)?;
        let outer = self.locals.clone();
        // keep: The rustc exhaustiveness check makes this invalid register unreachable.
        let mut arms = self.command(
            "set",
            65536,
            vec![Value::Constant { value: 0 }],
            vec![],
            vec![],
            e.span(),
        );
        for arm in e.arms.iter().rev() {
            self.locals = outer.clone();
            let mut condition = self.pattern(&arm.pat, &scrutinee)?;
            if let Some((_, guard)) = &arm.guard {
                condition = Value::Binary {
                    op: "and".into(),
                    left: Box::new(condition),
                    right: Box::new(self.value(guard)?),
                };
            }
            let yes = self.assign(&arm.body, target, true)?;
            arms = self.command("branch", 0, vec![condition], yes, arms, arm.span());
        }
        self.locals = outer;
        body.extend(arms);
        Ok(body)
    }
    fn helper(&mut self, e: &syn::ExprCall, target: &Place, awaited: bool) -> Result<Vec<Command>> {
        let Expr::Path(path) = &*e.func else {
            return Err(error(e.span(), "indirect calls are unsupported"));
        };
        let name = path
            .path
            .get_ident()
            .ok_or_else(|| error(e.span(), "helper calls must use a local name"))?
            .to_string();
        let helper = self
            .helpers
            .get(&name)
            .ok_or_else(|| error(e.span(), "unknown pure helper; async tasks use spawn/join"))?
            .clone();
        if helper.sig.asyncness.is_some() != awaited {
            return Err(error(e.span(), "async helper calls must be awaited"));
        }
        if self.call_stack.contains(&name) || self.call_stack.len() >= 16 {
            return Err(error(
                e.span(),
                "recursive helpers or more than 16 nested calls are unsupported",
            ));
        }
        if e.args.len() != helper.sig.inputs.len() {
            return Err(error(e.span(), "helper arity mismatch"));
        }
        let syn::ReturnType::Type(_, result_type) = &helper.sig.output else {
            return Err(error(e.span(), "helpers require an explicit result type"));
        };
        if shape(result_type, self.records, 0)? != target.shape {
            return Err(error(e.span(), "helper result shape mismatch"));
        }
        let mut arguments = BTreeMap::new();
        let mut body = Vec::new();
        for (arg, value) in helper.sig.inputs.iter().zip(&e.args) {
            let FnArg::Typed(p) = arg else {
                return Err(error(arg.span(), "helper methods are unsupported"));
            };
            let layout = shape(&p.ty, self.records, 0)?;
            if layout.has_reference() {
                return Err(error(p.span(), "helper parameters must be owned values"));
            }
            let place = Place {
                base: self.registers,
                shape: layout,
            };
            self.registers += place.shape.width();
            body.extend(self.assign(value, &place, false)?);
            arguments.insert(ident(&p.pat)?, place);
        }
        let outer = std::mem::replace(&mut self.locals, arguments);
        let outer_loops = self.loops;
        self.loops = 0;
        self.call_stack.push(name);
        body.extend(self.block_to(&helper.block, target)?);
        self.call_stack.pop();
        self.locals = outer;
        self.loops = outer_loops;
        Ok(body)
    }
    fn expression(&mut self, expr: &Expr, dst: usize) -> Result<Vec<Command>> {
        match expr {
            Expr::Call(e) => self.helper(
                e,
                &Place {
                    base: dst,
                    shape: Shape::Scalar,
                },
                false,
            ),
            Expr::Await(e) => {
                if self.locals.values().any(|p| p.shape.has_reference()) {
                    return Err(error(
                        e.span(),
                        "local references must leave their lexical block before await",
                    ));
                }
                let Expr::Call(call) = &*e.base else {
                    return Err(error(e.span(), "await requires a Dovetail primitive"));
                };
                let Expr::Path(path) = &*call.func else {
                    return Err(error(call.span(), "indirect calls are unsupported"));
                };
                if path.qself.is_none()
                    && path
                        .path
                        .get_ident()
                        .is_some_and(|n| self.helpers.contains_key(&n.to_string()))
                {
                    return self.helper(
                        call,
                        &Place {
                            base: dst,
                            shape: Shape::Scalar,
                        },
                        true,
                    );
                }
                let segments: Vec<_> = path
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if path.qself.is_some() || segments.len() != 2 || segments[0] != "dovetail_machine"
                {
                    return Err(error(
                        path.span(),
                        "use fully qualified dovetail_machine primitives",
                    ));
                }
                let op = &segments[1];
                if let Some(typed) = self.typed {
                    typed.check(
                        path.span(),
                        "expression",
                        Some(&format!("dovetail_machine::{op}")),
                    )?;
                }
                let count = match op.as_str() {
                    "send" | "recv_until" | "service" | "spawn" => 2,
                    "recv" | "sleep_until" | "sample" | "join" | "cancel" | "emit" => 1,
                    "yield_now" => 0,
                    _ => return Err(error(path.span(), "unknown effect")),
                };
                if call.args.len() != count {
                    return Err(error(call.span(), "wrong effect arity"));
                }
                let mut args = Vec::new();
                for (i, arg) in call.args.iter().enumerate() {
                    if op == "spawn" && i == 0 {
                        let Expr::Path(p) = arg else {
                            return Err(error(arg.span(), "spawn requires a named local function"));
                        };
                        let Some(name) = p.path.get_ident() else {
                            return Err(error(
                                arg.span(),
                                "spawn requires an unqualified local function",
                            ));
                        };
                        let index = self
                            .functions
                            .get(&name.to_string())
                            .ok_or_else(|| error(arg.span(), "unknown task entrypoint"))?;
                        args.push(Value::Constant {
                            value: *index as u64,
                        });
                    } else {
                        args.push(self.value(arg)?);
                    }
                }
                Ok(self.command(op, dst, args, vec![], vec![], expr.span()))
            }
            Expr::If(e) => {
                let yes = self.block(&e.then_branch, dst)?;
                let no = if let Some((_, other)) = &e.else_branch {
                    self.expression(other, dst)?
                } else {
                    vec![]
                };
                Ok(self.command(
                    "branch",
                    0,
                    vec![self.value(&e.cond)?],
                    yes,
                    no,
                    expr.span(),
                ))
            }
            Expr::Block(e) => self.block(&e.block, dst),
            Expr::Match(e) => self.match_value(
                e,
                &Place {
                    base: dst,
                    shape: Shape::Scalar,
                },
            ),
            Expr::While(e) => {
                if e.label.is_some() {
                    return Err(error(e.span(), "loop labels are unsupported"));
                }
                let condition = self.value(&e.cond)?;
                self.loops += 1;
                let body = self.block(&e.body, dst)?;
                self.loops -= 1;
                Ok(self.command("loop", 0, vec![condition], body, vec![], e.span()))
            }
            Expr::Loop(e) => {
                if e.label.is_some() {
                    return Err(error(e.span(), "loop labels are unsupported"));
                }
                self.loops += 1;
                let body = self.block(&e.body, dst)?;
                self.loops -= 1;
                Ok(self.command(
                    "loop",
                    0,
                    vec![Value::Constant { value: 1 }],
                    body,
                    vec![],
                    e.span(),
                ))
            }
            Expr::Break(e) if e.label.is_none() && e.expr.is_none() && self.loops > 0 => {
                Ok(self.command("break", 0, vec![], vec![], vec![], e.span()))
            }
            Expr::Continue(e) if e.label.is_none() && self.loops > 0 => {
                Ok(self.command("continue", 0, vec![], vec![], vec![], e.span()))
            }
            Expr::Return(e) => {
                if !self.call_stack.is_empty() {
                    return Err(error(e.span(), "pure helpers must return their final expression; early return is unsupported"));
                }
                let value = e
                    .expr
                    .as_ref()
                    .ok_or_else(|| error(e.span(), "return requires a u64 result"))?;
                Ok(self.command(
                    "halt",
                    0,
                    vec![self.value(value)?],
                    vec![],
                    vec![],
                    e.span(),
                ))
            }
            Expr::Assign(e) => {
                if let Expr::Index(index) = &*e.left {
                    if array_length(&index.index).is_err() {
                        let Place {
                            shape: Shape::Array(element, _),
                            ..
                        } = self.place(&index.expr)?
                        else {
                            return Err(error(
                                index.span(),
                                "dynamic indexing requires a fixed array local",
                            ));
                        };
                        let temporary = Place {
                            base: self.registers,
                            shape: *element,
                        };
                        self.registers += temporary.shape.width();
                        // keep: Rust assignment evaluates its right side before the place.
                        let mut body = self.assign(&e.right, &temporary, false)?;
                        body.extend(self.indexed(index, &temporary, true)?);
                        return Ok(body);
                    }
                }
                let place = self.place(&e.left)?;
                self.assign(&e.right, &place, true)
            }
            Expr::Index(e) if array_length(&e.index).is_err() => self.indexed(
                e,
                &Place {
                    base: dst,
                    shape: Shape::Scalar,
                },
                false,
            ),
            _ => Ok(self.command(
                "set",
                dst,
                vec![self.value(expr)?],
                vec![],
                vec![],
                expr.span(),
            )),
        }
    }
    fn block(&mut self, block: &syn::Block, dst: usize) -> Result<Vec<Command>> {
        self.block_to(
            block,
            &Place {
                base: dst,
                shape: Shape::Scalar,
            },
        )
    }
    fn block_to(&mut self, block: &syn::Block, target: &Place) -> Result<Vec<Command>> {
        let dst = target.base;
        let outer = self.locals.clone();
        let mut body = Vec::new();
        for (index, stmt) in block.stmts.iter().enumerate() {
            match stmt {
                Stmt::Local(local) => {
                    let pat = match &local.pat {
                        Pat::Type(p) => &*p.pat,
                        p => p,
                    };
                    let name = ident(pat)?;
                    if self.locals.contains_key(&name) {
                        return Err(error(pat.span(), "local shadowing is unsupported"));
                    }
                    let init = local
                        .init
                        .as_ref()
                        .ok_or_else(|| error(local.span(), "locals require initializers"))?;
                    if init.diverge.is_some() {
                        return Err(error(local.span(), "let-else is unsupported"));
                    }
                    let ty = if let (Some(typed), Pat::Ident(binding)) = (self.typed, pat) {
                        typed.type_at(binding.ident.span(), "binding")?
                    } else if let Pat::Type(p) = &local.pat {
                        *p.ty.clone()
                    } else {
                        syn::parse_str("u64").unwrap()
                    };
                    let layout = shape(&ty, self.records, 0)?;
                    let place = if let Shape::Reference(ref inner) = layout {
                        let Expr::Reference(reference) = &*init.expr else {
                            return Err(error(
                                init.expr.span(),
                                "references require an explicit local borrow",
                            ));
                        };
                        let borrowed = self.place(&reference.expr)?;
                        if borrowed.shape != **inner {
                            return Err(error(reference.span(), "borrowed shape mismatch"));
                        }
                        Place {
                            base: borrowed.base,
                            shape: layout,
                        }
                    } else {
                        let place = Place {
                            base: self.registers,
                            shape: layout,
                        };
                        self.registers += place.shape.width();
                        body.extend(self.assign(&init.expr, &place, false)?);
                        place
                    };
                    self.locals.insert(name, place);
                }
                Stmt::Expr(expr, None)
                    if index + 1 == block.stmts.len() && target.shape != Shape::Scalar =>
                {
                    body.extend(self.assign(expr, target, true)?)
                }
                Stmt::Expr(expr, _) => body.extend(self.expression(expr, dst)?),
                _ => {
                    return Err(error(
                        stmt.span(),
                        "items and macros inside functions are unsupported",
                    ))
                }
            }
        }
        self.locals = outer;
        Ok(body)
    }
}
fn extract(text: &str, typed: Option<&Typed>) -> Result<Program> {
    let file = syn::parse_file(text).map_err(|e| e.to_string())?;
    struct Attributes(Option<Span>);
    impl<'ast> syn::visit::Visit<'ast> for Attributes {
        fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
            self.0 = Some(attr.span());
        }
    }
    let mut attributes = Attributes(None);
    syn::visit::Visit::visit_file(&mut attributes, &file);
    if let Some(span) = attributes.0 {
        return Err(error(span, "attributes, including cfg, are unsupported"));
    }
    if !file.attrs.is_empty() {
        return Err("crate attributes are unsupported".into());
    }
    let mut functions = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    let mut records = BTreeMap::new();
    for item in &file.items {
        match item {
            Item::Fn(f) => {
                helpers.insert(f.sig.ident.to_string(), f.clone());
                if f.sig.asyncness.is_some()
                    && functions
                        .insert(f.sig.ident.to_string(), functions.len())
                        .is_some()
                {
                    return Err(error(f.span(), "duplicate entrypoint"));
                }
            }
            Item::Struct(s)
                if s.generics.params.is_empty() && s.generics.where_clause.is_none() =>
            {
                records.insert(s.ident.to_string(), item.clone());
            }
            Item::Enum(e) if e.generics.params.is_empty() && e.generics.where_clause.is_none() => {
                records.insert(e.ident.to_string(), item.clone());
            }
            _ => {
                return Err(error(
                    item.span(),
                    "expected async functions or nongeneric plain records",
                ))
            }
        }
    }
    if functions.is_empty() {
        return Err("no protocol functions".into());
    }
    let mut output = Vec::new();
    for item in file.items {
        let Item::Fn(f) = item else {
            continue;
        };
        let sig = &f.sig;
        if !f.attrs.is_empty()
            || sig.unsafety.is_some()
            || sig.abi.is_some()
            || sig.constness.is_some()
            || !sig.generics.params.is_empty()
            || sig.generics.where_clause.is_some()
            || sig.variadic.is_some()
        {
            return Err(error(
                f.span(),
                "expected plain safe async fn without generics or attributes",
            ));
        }
        if sig.asyncness.is_none() {
            let syn::ReturnType::Type(_, result) = &sig.output else {
                return Err(error(sig.span(), "helpers require an explicit result type"));
            };
            if shape(result, &records, 0)?.has_reference() {
                return Err(error(sig.span(), "helpers must return owned values"));
            }
            continue;
        }
        if !matches!(&sig.output, syn::ReturnType::Type(_, t) if matches!(&**t, Type::Path(p) if p.path.is_ident("u64")))
        {
            return Err(error(sig.span(), "task result must be u64"));
        }
        let mut b = Builder {
            functions: &functions,
            helpers: &helpers,
            call_stack: Vec::new(),
            records: &records,
            typed,
            locals: BTreeMap::new(),
            registers: 0,
            loops: 0,
        };
        let mut parameters = Vec::new();
        for arg in &sig.inputs {
            let FnArg::Typed(p) = arg else {
                return Err(error(arg.span(), "methods are unsupported"));
            };
            if !matches!(&*p.ty, Type::Path(t) if t.path.is_ident("u64")) {
                return Err(error(p.span(), "task inputs must be u64"));
            }
            let name = ident(&p.pat)?;
            let reg = b.register();
            b.locals.insert(
                name,
                Place {
                    base: reg,
                    shape: Shape::Scalar,
                },
            );
            parameters.push(reg);
        }
        let dst = b.register();
        let mut body = b.block(&f.block, dst)?;
        body.extend(b.command(
            "halt",
            0,
            vec![Value::Register { register: dst }],
            vec![],
            vec![],
            f.span(),
        ));
        let (code, controls) = lower(&body)?;
        if b.registers > 65536 {
            return Err(error(f.span(), "task exceeds 65536 registers"));
        }
        output.push(Function {
            name: sig.ident.to_string(),
            entry: 0,
            registers: b.registers,
            parameters,
            body,
            controls,
            code,
        });
    }
    Ok(Program {
        schema: "dovetail-rust-machine-v1",
        functions: output,
    })
}
fn main() {
    let result = (|| -> Result<Program> {
        let path = std::env::args()
            .nth(1)
            .ok_or("usage: dovetail-extract SOURCE.rs")?;
        let typed = std::env::args()
            .nth(2)
            .map(|path| -> Result<Typed> {
                let data: Typed = serde_json::from_str(
                    &std::fs::read_to_string(path).map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
                if data.schema != "dovetail-rust-typed-v1" {
                    return Err("unsupported typed evidence schema".into());
                }
                if data.pointer_width != 64 {
                    return Err("unsupported: native target must have 64-bit usize".into());
                }
                Ok(data)
            })
            .transpose()?;
        extract(
            &std::fs::read_to_string(path).map_err(|e| e.to_string())?,
            typed.as_ref(),
        )
    })();
    match result {
        Ok(p) => println!("{}", serde_json::to_string_pretty(&p).unwrap()),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    }
}
