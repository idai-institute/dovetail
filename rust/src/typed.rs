//! Pinned rustc HIR/type exporter, before coroutine state-machine lowering.
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_hir::{intravisit::{self, Visitor}, Expr, ExprKind, Pat, PatKind};
use rustc_middle::ty::{TyCtxt, TypeckResults};
use serde_json::{json, Value};

struct Export<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx TypeckResults<'tcx>,
    records: Vec<Value>,
}
impl Export<'_> {
    fn record(&mut self, span: rustc_span::Span, kind: &str, ty: String, resolved: Option<String>) {
        if span.from_expansion() { return; }
        let map = self.tcx.sess.source_map();
        let start = map.lookup_char_pos(span.lo());
        let end = map.lookup_char_pos(span.hi());
        self.records.push(json!({"start": [start.line, start.col.0], "end": [end.line, end.col.0],
            "kind": kind, "type": ty, "resolved": resolved}));
    }
}
impl<'tcx> Visitor<'tcx> for Export<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let resolved = if let ExprKind::Path(ref path) = expr.kind {
            self.types.qpath_res(path, expr.hir_id).opt_def_id().map(|id| self.tcx.def_path_str(id))
        } else { None };
        self.record(expr.span, "expression", self.types.expr_ty(expr).to_string(), resolved);
        intravisit::walk_expr(self, expr);
    }
    fn visit_pat(&mut self, pat: &'tcx Pat<'tcx>) {
        if let PatKind::Binding(_, _, ident, _) = pat.kind {
            self.record(ident.span, "binding", self.types.pat_ty(pat).to_string(), None);
        }
        intravisit::walk_pat(self, pat);
    }
}
struct Callbacks { output: String }
impl rustc_driver::Callbacks for Callbacks {
    fn after_analysis<'tcx>(&mut self, _: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> rustc_driver::Compilation {
        let mut records = Vec::new();
        for owner in tcx.hir_body_owners() {
            let mut visitor = Export { tcx, types: tcx.typeck(owner), records: Vec::new() };
            visitor.visit_body(tcx.hir_body_owned_by(owner));
            records.extend(visitor.records);
        }
        std::fs::write(&self.output, serde_json::to_string_pretty(&json!({
            "schema": "dovetail-rust-typed-v1", "pointer_width": tcx.sess.target.pointer_width, "records": records
        })).unwrap()).expect("write typed source evidence");
        rustc_driver::Compilation::Continue
    }
}
fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    if args.len() < 3 { panic!("usage: dovetail-typed OUTPUT.json RUSTC_ARGUMENTS..."); }
    let output = args.remove(1);
    rustc_driver::run_compiler(&args, &mut Callbacks { output });
}
