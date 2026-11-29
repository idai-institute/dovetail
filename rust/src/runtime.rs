//! Native interpreter for the portable channel-machine object.
//! Instruction correspondence is checked through fresh Hax/Aeneas extraction.
//! The native task scheduler and transport remain separate proof obligations.
use serde::{Deserialize, Serialize};
use std::{
    collections::VecDeque,
    io::{self, BufRead, Read, Write},
    net::TcpStream,
    sync::mpsc,
};

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}
impl Binary {
    // keep: Keep the discriminant read in Binary's namespace for pinned Aeneas.
    fn code(self) -> u8 {
        self as u8
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Expr {
    Constant {
        value: u64,
    },
    Register {
        register: usize,
    },
    Binary {
        op: Binary,
        left: Box<Expr>,
        right: Box<Expr>,
    },
}
impl Expr {
    // keep: The pinned Aeneas extraction consumes the explicit Option match.
    #[allow(clippy::manual_map)]
    pub fn eval(&self, registers: &[u64]) -> Option<u64> {
        match self {
            Self::Constant { value } => Some(*value),
            Self::Register { register } => match registers.get(*register) {
                Some(value) => Some(*value),
                None => None,
            },
            Self::Binary { op, left, right } => {
                let a = left.eval(registers)?;
                if *op == Binary::And && a == 0 {
                    return Some(0);
                }
                if *op == Binary::Or && a != 0 {
                    return Some(1);
                }
                let b = right.eval(registers)?;
                crate::arithmetic::binary(op.code(), a, b)
            }
        }
    }
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Instruction {
    pub opcode: u8,
    pub dst: usize,
    pub args: Vec<Expr>,
    pub yes: usize,
    pub no: usize,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Function {
    pub name: String,
    pub entry: usize,
    pub registers: usize,
    pub parameters: Vec<usize>,
    pub code: Vec<Instruction>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Program {
    pub functions: Vec<Function>,
}
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Request {
    pub effect: u8,
    pub arguments: Vec<u64>,
}
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Status {
    Running,
    Waiting {
        request: Request,
        destination: usize,
        next: usize,
    },
    Returned {
        value: u64,
    },
    Fault {
        code: u64,
    },
    Cancelled,
}
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct State {
    pub pc: usize,
    pub registers: Vec<u64>,
    pub status: Status,
    pub cancel_requested: bool,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Input {
    Tick,
    Reply { value: u64 },
    Failure { code: u64 },
    Cancel,
}

fn arity(op: u8) -> Option<usize> {
    match op {
        4 | 6 | 9 | 11 => Some(2),
        10 => Some(0),
        5 | 7 | 8 | 12 | 13 | 14 => Some(1),
        _ => None,
    }
}
fn fault(s: &mut State, code: u64) {
    s.status = Status::Fault { code };
}
fn store(s: &mut State, dst: usize, value: u64, next: usize) {
    if let Some(cell) = s.registers.get_mut(dst) {
        *cell = value;
        s.pc = next;
        s.status = Status::Running;
    } else {
        fault(s, 1);
    }
}
fn eval_arguments(expressions: &[Expr], registers: &[u64]) -> Option<Vec<u64>> {
    let mut values = Vec::new();
    for expression in expressions {
        values.push(expression.eval(registers)?);
    }
    Some(values)
}
// keep: The scalar return scopes operand borrowing for the pinned extractor.
#[allow(clippy::get_first)]
fn first_operand(values: &[u64]) -> u64 {
    match values.get(0) {
        Some(value) => *value,
        None => 0,
    }
}
pub fn step(code: &[Instruction], s: &mut State, input: Input) {
    match s.status {
        Status::Returned { .. } | Status::Fault { .. } | Status::Cancelled => (),
        Status::Waiting {
            destination, next, ..
        } => match input {
            Input::Tick => (),
            Input::Cancel => s.status = Status::Cancelled,
            Input::Reply { value } => store(s, destination, value, next),
            Input::Failure { code } => fault(s, code),
        },
        Status::Running => match input {
            Input::Cancel => s.cancel_requested = true,
            Input::Reply { .. } | Input::Failure { .. } => fault(s, 3),
            Input::Tick => {
                let Some(i) = code.get(s.pc) else {
                    fault(s, 2);
                    return;
                };
                if i.opcode >= 4 && s.cancel_requested {
                    s.status = Status::Cancelled;
                    return;
                }
                let Some(args) = eval_arguments(&i.args, &s.registers) else {
                    fault(s, 1);
                    return;
                };
                let value = first_operand(&args);
                match i.opcode {
                    0 if args.len() == 1 => store(s, i.dst, value, i.yes),
                    1 if args.len() == 1 => s.pc = if value == 0 { i.no } else { i.yes },
                    2 if args.is_empty() => s.pc = i.yes,
                    3 if args.len() == 1 => s.status = Status::Returned { value },
                    op if arity(op) == Some(args.len()) => {
                        s.status = Status::Waiting {
                            request: Request {
                                effect: op,
                                arguments: args,
                            },
                            destination: i.dst,
                            next: i.yes,
                        };
                    }
                    _ => fault(s, 2),
                }
            }
        },
    }
}
impl Function {
    pub fn initial(&self, args: &[u64]) -> io::Result<State> {
        if args.len() != self.parameters.len() || self.registers > 65536 {
            return Err(io::Error::other(
                "invalid task arguments or excessive register count",
            ));
        }
        let mut registers = vec![0; self.registers];
        for (index, value) in self.parameters.iter().zip(args) {
            *registers
                .get_mut(*index)
                .ok_or_else(|| io::Error::other("invalid parameter register"))? = *value;
        }
        Ok(State {
            pc: self.entry,
            registers,
            status: Status::Running,
            cancel_requested: false,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Response {
    task: usize,
    sequence: u64,
    value: Option<u64>,
    error: Option<u64>,
}
struct Task {
    function: usize,
    state: State,
    parent: Option<usize>,
    sequence: u64,
    issued: bool,
    announced: bool,
}

fn line(writer: &mut dyn Write, value: serde_json::Value) -> io::Result<()> {
    serde_json::to_writer(&mut *writer, &value)?;
    writer.write_all(b"\n")?;
    writer.flush()
}
fn ready(tasks: &mut [Task], queue: &mut VecDeque<usize>, id: usize, input: Input) {
    // keep: Reply/cancel races are resolved in this single owner of task state.
    let was_running = tasks[id].state.status == Status::Running;
    step(&[], &mut tasks[id].state, input);
    tasks[id].issued = false;
    if !was_running && tasks[id].state.status == Status::Running {
        queue.push_back(id);
    }
}

pub fn execute(
    program: Program,
    function: usize,
    arguments: &[u64],
    node: u64,
    reader: Box<dyn BufRead + Send>,
    mut writer: Box<dyn Write>,
) -> io::Result<()> {
    let initial = program
        .functions
        .get(function)
        .ok_or_else(|| io::Error::other("unknown entrypoint"))?
        .initial(arguments)?;
    let (tx, rx) = mpsc::sync_channel(1024);
    std::thread::spawn(move || {
        let mut reader = reader;
        loop {
            let mut bytes = Vec::new();
            // keep: Bounded frame reads, including a peer that never sends a newline.
            let result = (&mut reader).take(65537).read_until(b'\n', &mut bytes);
            let message = match result {
                Ok(0) => Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "environment disconnected",
                )),
                Ok(_) if bytes.len() > 65536 || bytes.last() != Some(&b'\n') => {
                    Err(io::Error::other("oversized or truncated reply"))
                }
                Ok(_) => serde_json::from_slice::<Response>(&bytes).map_err(io::Error::other),
                Err(e) => Err(e),
            };
            let stop = message.is_err();
            if tx.send(message).is_err() || stop {
                break;
            }
        }
    });
    let mut tasks = vec![Task {
        function,
        state: initial,
        parent: None,
        sequence: 0,
        issued: false,
        announced: false,
    }];
    let mut queue = VecDeque::from([0]);
    line(
        &mut writer,
        serde_json::json!({"kind":"hello", "node":node}),
    )?;
    loop {
        while let Ok(response) = rx.try_recv() {
            apply_response(&mut tasks, &mut queue, response?)?;
        }
        if let Some(id) = queue.pop_front() {
            if tasks[id].state.status != Status::Running {
                continue;
            }
            // keep: Cooperative semantics: no task switch within local computation.
            while tasks[id].state.status == Status::Running {
                let f = tasks[id].function;
                step(
                    &program.functions[f].code,
                    &mut tasks[id].state,
                    Input::Tick,
                );
            }
        }
        let mut progressed = false;
        for id in 0..tasks.len() {
            if let Status::Waiting { request, .. } = tasks[id].state.status.clone() {
                if tasks[id].issued {
                    continue;
                }
                let a = &request.arguments;
                match request.effect {
                    10 => {
                        ready(&mut tasks, &mut queue, id, Input::Reply { value: 0 });
                        progressed = true;
                    }
                    11 => {
                        let function = usize::try_from(a[0])
                            .ok()
                            .filter(|f| *f < program.functions.len());
                        if let Some(function) = function {
                            if tasks.len() >= 65536 {
                                ready(&mut tasks, &mut queue, id, Input::Failure { code: 4 });
                            } else {
                                let initial = program.functions[function].initial(&[a[1]])?;
                                let child = tasks.len();
                                tasks.push(Task {
                                    function,
                                    state: initial,
                                    parent: Some(id),
                                    sequence: 0,
                                    issued: false,
                                    announced: false,
                                });
                                queue.push_back(child);
                                ready(
                                    &mut tasks,
                                    &mut queue,
                                    id,
                                    Input::Reply {
                                        value: child as u64,
                                    },
                                );
                            }
                        } else {
                            ready(&mut tasks, &mut queue, id, Input::Failure { code: 2 });
                        }
                        progressed = true;
                    }
                    12 | 13 => {
                        let child = usize::try_from(a[0])
                            .ok()
                            .filter(|c| *c < tasks.len() && tasks[*c].parent == Some(id));
                        if let Some(child) = child {
                            if request.effect == 13 {
                                if tasks[child].issued {
                                    line(
                                        &mut writer,
                                        serde_json::json!({"kind":"cancel", "node":node, "task":child, "sequence":tasks[child].sequence}),
                                    )?;
                                }
                                ready(&mut tasks, &mut queue, child, Input::Cancel);
                                ready(&mut tasks, &mut queue, id, Input::Reply { value: 0 });
                                progressed = true;
                            } else {
                                match tasks[child].state.status {
                                    Status::Returned { value } => {
                                        ready(&mut tasks, &mut queue, id, Input::Reply { value });
                                        progressed = true;
                                    }
                                    Status::Fault { code } => {
                                        ready(&mut tasks, &mut queue, id, Input::Failure { code });
                                        progressed = true;
                                    }
                                    Status::Cancelled => {
                                        ready(
                                            &mut tasks,
                                            &mut queue,
                                            id,
                                            Input::Failure { code: 5 },
                                        );
                                        progressed = true;
                                    }
                                    _ => (),
                                }
                            }
                        } else {
                            ready(&mut tasks, &mut queue, id, Input::Failure { code: 6 });
                            progressed = true;
                        }
                    }
                    _ => {
                        tasks[id].sequence = tasks[id]
                            .sequence
                            .checked_add(1)
                            .ok_or_else(|| io::Error::other("request sequence exhausted"))?;
                        tasks[id].issued = true;
                        line(
                            &mut writer,
                            serde_json::json!({"kind":"request", "node":node, "task":id, "sequence":tasks[id].sequence, "request":request}),
                        )?;
                    }
                }
            } else if !tasks[id].announced && tasks[id].state.status != Status::Running {
                line(
                    &mut writer,
                    serde_json::json!({"kind":"complete", "node":node, "task":id, "status":tasks[id].state.status}),
                )?;
                tasks[id].announced = true;
                progressed = true;
            }
        }
        if tasks.iter().all(|t| t.announced) {
            return Ok(());
        }
        if queue.is_empty() && !progressed {
            apply_response(
                &mut tasks,
                &mut queue,
                rx.recv().map_err(io::Error::other)??,
            )?;
        }
    }
}
fn apply_response(
    tasks: &mut [Task],
    queue: &mut VecDeque<usize>,
    reply: Response,
) -> io::Result<()> {
    let task = tasks
        .get(reply.task)
        .ok_or_else(|| io::Error::other("reply for unknown task"))?;
    // keep: A completed/cancelled request can race with a transport reply. It cannot
    // resume a later operation or reverse cancellation.
    if !task.issued || task.sequence != reply.sequence {
        return Ok(());
    }
    let input = match (reply.value, reply.error) {
        (Some(value), None) => Input::Reply { value },
        (None, Some(code)) => Input::Failure { code },
        _ => {
            return Err(io::Error::other(
                "reply needs exactly one of value or error",
            ))
        }
    };
    ready(tasks, queue, reply.task, input);
    Ok(())
}

pub fn main(object: &str) -> io::Result<()> {
    let program: Program = serde_json::from_str(object)?;
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--step") {
        #[derive(Deserialize)]
        struct Check {
            function: usize,
            state: State,
            input: Input,
        }
        let mut input = String::new();
        io::stdin().read_to_string(&mut input)?;
        let mut check: Check = serde_json::from_str(&input)?;
        let function = program
            .functions
            .get(check.function)
            .ok_or_else(|| io::Error::other("unknown function"))?;
        step(&function.code, &mut check.state, check.input);
        println!("{}", serde_json::to_string(&check.state)?);
        return Ok(());
    }
    if args.len() < 3 {
        return Err(io::Error::other(
            "usage: NODE ENTRY NODE_ID ADDRESS|- [u64 arguments...]",
        ));
    }
    let function = program
        .functions
        .iter()
        .position(|f| f.name == args[0])
        .ok_or_else(|| io::Error::other("unknown entrypoint"))?;
    let node = args[1].parse().map_err(io::Error::other)?;
    let values = args[3..]
        .iter()
        .map(|s| s.parse::<u64>())
        .collect::<Result<Vec<_>, _>>()
        .map_err(io::Error::other)?;
    let (reader, writer): (Box<dyn BufRead + Send>, Box<dyn Write>) = if args[2] == "-" {
        (
            Box::new(io::BufReader::new(io::stdin())),
            Box::new(io::stdout()),
        )
    } else {
        let stream = TcpStream::connect(&args[2])?;
        stream.set_nodelay(true)?;
        (
            Box::new(io::BufReader::new(stream.try_clone()?)),
            Box::new(stream),
        )
    };
    execute(program, function, &values, node, reader, writer)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn lit(n: u64) -> Expr {
        Expr::Constant { value: n }
    }
    #[test]
    fn malformed_operands_do_not_execute() {
        for (opcode, args) in [
            (0, vec![]),
            (1, vec![lit(0), lit(1)]),
            (2, vec![lit(1)]),
            (3, vec![]),
            (4, vec![lit(7)]),
        ] {
            let mut state = State {
                pc: 0,
                registers: vec![9],
                status: Status::Running,
                cancel_requested: false,
            };
            step(
                &[Instruction {
                    opcode,
                    dst: 0,
                    args,
                    yes: 42,
                    no: 43,
                }],
                &mut state,
                Input::Tick,
            );
            assert_eq!(state.status, Status::Fault { code: 2 });
            assert_eq!(state.pc, 0);
            assert_eq!(state.registers, vec![9]);
        }
    }
    #[test]
    fn arithmetic_waiting_and_cancellation() {
        for (op, a, b, expected) in [
            ("add", 7, 3, Some(10)),
            ("sub", 7, 3, Some(4)),
            ("mul", 7, 3, Some(21)),
            ("div", 7, 3, Some(2)),
            ("rem", 7, 3, Some(1)),
            ("eq", 7, 3, Some(0)),
            ("ne", 7, 3, Some(1)),
            ("lt", 7, 3, Some(0)),
            ("le", 7, 7, Some(1)),
            ("gt", 7, 3, Some(1)),
            ("ge", 7, 7, Some(1)),
            ("and", 2, 3, Some(1)),
            ("or", 0, 3, Some(1)),
            ("sub", 0, 1, None),
            ("mul", u64::MAX, 2, None),
            ("rem", 1, 0, None),
        ] {
            let expr: Expr = serde_json::from_value(serde_json::json!({"kind":"binary", "op":op,
                "left":{"kind":"constant", "value":a}, "right":{"kind":"constant", "value":b}}))
            .unwrap();
            assert_eq!(expr.eval(&[]), expected, "{op}({a}, {b})");
        }
        assert!(serde_json::from_str::<Binary>("\"unknown\"").is_err());
        let divide = Expr::Binary {
            op: Binary::Div,
            left: Box::new(lit(1)),
            right: Box::new(lit(0)),
        };
        assert_eq!(divide.eval(&[]), None);
        let expr = Expr::Binary {
            op: Binary::And,
            left: Box::new(lit(0)),
            right: Box::new(divide),
        };
        assert_eq!(expr.eval(&[]), Some(0));
        let add = Expr::Binary {
            op: Binary::Add,
            left: Box::new(lit(u64::MAX)),
            right: Box::new(lit(1)),
        };
        assert_eq!(add.eval(&[]), None);
        let mut state = State {
            pc: 0,
            registers: vec![0],
            status: Status::Running,
            cancel_requested: false,
        };
        let code = vec![Instruction {
            opcode: 5,
            dst: 0,
            args: vec![lit(7)],
            yes: 1,
            no: 1,
        }];
        step(&code, &mut state, Input::Tick);
        assert!(matches!(state.status, Status::Waiting { .. }));
        let before = state.clone();
        step(&code, &mut state, Input::Tick);
        assert_eq!(state, before);
        step(&code, &mut state, Input::Cancel);
        step(&code, &mut state, Input::Reply { value: 8 });
        assert_eq!(state.status, Status::Cancelled);
        assert_eq!(state.registers, vec![0]);
    }
}
