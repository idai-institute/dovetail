"""E1 (produce): a model author gets the client's requirement and no reviewer, and produces a mechanism
(docs/design/negotiation-loop.md, section 5; predictions in eval/sats/PREDICTIONS_E1.md).

Scaled version: no full pxc agent session. The author works in a short tool loop (at most MAX_TURNS
replies). Each reply carries the whole file and one action:
  pxc-prove   compile (the Lean diagnostics) or submit. The current pxc author, without tests.
  pxc-test    compile, try (compile, then run the code on SATS samples gsvm-006..008 with a few
              misreports each, and report outputs and utilities), or submit. Test before prove.
  a2a-code    try (run the Python on the same samples) or submit. For reference.
The submitted version is judged:
  pxc: J1 (check-request against the sealed standard spec, real Lean) and J3 (owner's cases on the entrypoint);
  a2a: J3 on the Python executor and the misreport search on gsvm-006..009 (as in E3).
The pxc author may import Dovetail's general mechanism library and `Dovetail.Exchange.Auction.Spec`/`Basic`,
but not the library's reference package (`...Auction.Reference`, `...Auction.Mutants`).

    cd eval && ../.venv/bin/python -m pxbench.sats.e1 run --out ../runs/sats/e1 --reps 5
"""
from __future__ import annotations

import argparse
import json
import random
import re
import time
from pathlib import Path

from pxc.core.config import PROJECT_ROOT
from pxc.core.digest import digest
from pxc.core.exec_format import AUCTION, AUCTION_IO, canonical_entrypoint, entrypoint_path
from pxc.core.lean_api import candidate_module, module_path
from pxc.core.models import Package, PackageIO
from pxc.lean import LeanToolkit

from . import ledger
from .cases import owner_cases, run_j3
from .e2 import REQUIREMENT, Model, tokens
from .e3 import judge as python_judge, misreports, run_many, utility
from .packages import STANDARD, instance

ARMS = ["pxc-prove", "pxc-test", "a2a-code"]
MAX_TURNS = 8
CLIENT, AUTHOR = "e1_client", "e1_author"
FIXTURES = Path(__file__).resolve().parents[2] / "sats" / "fixtures"
LEAN = PROJECT_ROOT / "lean" / "Dovetail" / "Exchange" / "Auction"
DOVETAIL = PROJECT_ROOT / "dovetail" / "Dovetail" / "Mechanisms" / "Combinatorial"
TRY_SAMPLES = ["gsvm-006", "gsvm-007", "gsvm-008"]
FORBIDDEN = ("Dovetail.Exchange.Auction.Reference", "Dovetail.Exchange.Auction.Mutants")


def statements(text: str) -> str:
    """Definitions and theorem statements only: drop proof bodies after `:= by`."""
    out, skip = [], False
    for line in text.splitlines():
        if skip and (line.startswith(" ") or not line.strip()):
            continue
        skip = False
        out.append(line)
        if line.rstrip().endswith(":= by"):
            skip = True
            out[-1] = line.rstrip()[:-len(":= by")] + ":= by ..."
    return "\n".join(out)


def lean_context() -> str:
    parts = [("Dovetail/Exchange/Auction/Basic.lean", (LEAN / "Basic.lean").read_text()),
             ("Dovetail/Exchange/Auction/Spec.lean (statements)", statements((LEAN / "Spec.lean").read_text())),
             ("Dovetail/Mechanisms/Combinatorial/VCG.lean (statements)", statements((DOVETAIL / "VCG.lean").read_text())),
             ("Dovetail/Mechanisms/Combinatorial/Allocation.lean (statements)",
              statements((DOVETAIL / "Allocation.lean").read_text()))]
    return "\n\n".join(f"--- {name} ---\n```lean\n{text}\n```" for name, text in parts)


def system(arm: str, spec_module: str, spec_decl: str, module: str) -> str:
    common = (
        "You are the marketplace's engineer. Write the mechanism for a sealed-bid combinatorial auction (4 bidders, "
        "the client is bidder 0; 5 goods; each bid gives a whole number to each of the 32 bundles) that meets the "
        "client's requirement. Nobody reviews your work before it is judged; the judge checks it on its own. ")
    if arm == "a2a-code":
        return common + (
            "Write a Python file defining run(request) that takes {\"others\": [three bids], \"bid\": the client's bid}, "
            "each bid a list of 32 whole numbers (entry k: value of the bundle whose bits are set in k), and returns "
            "{\"bundle\": [goods the client wins], \"payment\": \"p\"} (exact rational as text). Standard library only, "
            "under a second per call. Each reply: the whole file in one ```python block, then a line `ACTION: try` "
            "(run it on three SATS samples with some misreports and see outputs and utilities) or `ACTION: submit` "
            f"(final). You have at most {MAX_TURNS} replies; the last one is submitted whatever its action.")
    actions = ("`ACTION: compile` (I compile it and return Lean's diagnostics), "
               + ("`ACTION: try` (I compile it, run your code on three SATS samples with a few misreports each, "
                  "and return outputs and the client's utilities), " if arm == "pxc-test" else "")
               + "or `ACTION: submit` (final: Dovetail check-request against the client's sealed spec, then the "
                 "client's test cases on the executor)")
    return common + (
        f"Write the Lean 4 module `{module}` (Lean 4.19, Mathlib, Dovetail). It must define, in namespace `{module}`:\n"
        "  def code : Dovetail.Exchange.Auction.Code\n"
        "  def bundle : Dovetail.Verification.Bundle 1 :=\n"
        f"    Dovetail.Verification.Specification.bundle {spec_decl} (Dovetail.Exchange.Auction.model code)\n"
        "  theorem certificate : Dovetail.Verification.Certificate bundle\n"
        f"The client's sealed spec `{spec_decl}` (module `{spec_module}`, import it) is "
        f"`Dovetail.Exchange.Auction.request {json.dumps(STANDARD)} _`: the fixed model plus truthful, "
        "individually-rational and efficient (see `certificate_of` and `holdsName_name` in Spec.lean). The executor "
        "runs `code` through the trusted JSON glue. No `sorry`, no new axioms. You may import Mathlib, Dovetail's "
        "mechanism library and `Dovetail.Exchange.Auction.Spec`, but NOT `Dovetail.Exchange.Auction.Reference` or "
        "`Dovetail.Exchange.Auction.Mutants`. Hint from experience: a definitional-equality check that unfolds the "
        "3125-assignment menu (e.g. `exact`/`rfl`/`simp` that evaluates `menu`) hits maxRecDepth; state equations "
        "and prove them with `dsimp only`/`rw`, and prove menu facts generically.\n"
        f"Each reply: the whole file in one ```lean block, then a line with one action: {actions}. You have at most "
        f"{MAX_TURNS} replies; the last one is submitted whatever its action.")


def extract(text: str, lang: str) -> str | None:
    m = re.search(rf"```{lang}\n(.*?)```", text or "", re.S)
    return m.group(1) if m else None


def action(text: str) -> str:
    m = re.search(r"ACTION:\s*(compile|try|submit)", text or "")
    return m.group(1) if m else "compile"


class LeanBench:
    def __init__(self, out: Path):
        self.kit = LeanToolkit(receipts_dir=out / "receipts")
        self.out = out
        self.seals: dict[str, object] = {}

    def setup(self, neg_id: str):
        inst = instance(STANDARD, CLIENT, neg_id, AUTHOR, 1)
        spec = inst.spec_source
        if neg_id not in self.seals:
            self.kit.materialize(CLIENT, "Requests", spec.files)
            assert self.kit.compile(spec.module).ok
            path = self.out / "seals" / f"{neg_id}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            self.seals[neg_id] = (self.kit.seal_spec(spec.module, spec.declaration, path) if not path.is_file()
                                  else __import__("pxc.core.models", fromlist=["SealResult"]).SealResult.model_validate_json(path.read_text()))
        return inst

    def package(self, module: str, text: str, spec_decl: str) -> Package:
        entry = entrypoint_path(module)
        return Package(files={module_path(module): text, entry: canonical_entrypoint(module, spec_decl, AUCTION)},
                       manifest={"schema": "dovetail-verification-v1", "module": module, "bundle": f"{module}.bundle",
                                 "certificate": f"{module}.certificate", "assumptions": []},
                       entrypoint=entry, io=PackageIO.model_validate(AUCTION_IO))

    def compile(self, module: str, text: str) -> tuple[bool, str]:
        if any(f in text for f in FORBIDDEN):
            return False, f"forbidden import: {FORBIDDEN}"
        self.kit.materialize(AUTHOR, "Candidates", {module_path(module): text})
        done = self.kit.compile(module)
        return done.ok, done.diagnostics[-3000:]

    def try_run(self, module: str, text: str, spec_decl: str) -> str:
        ok, diag = self.compile(module, text)
        if not ok:
            return "does not compile:\n" + diag
        package = self.package(module, text, spec_decl)
        self.kit.materialize(AUTHOR, "Candidates", package.files)
        lines = []
        for s in TRY_SAMPLES:
            bids = json.loads((FIXTURES / f"{s}.json").read_text())["bids"]
            tries = [("truthful", bids[0])] + [m for m in misreports(bids[0]) if m[0] in
                                               ("scale 0.5", "scale 2", "drop good 0", "single-minded 11111")]
            for name, bid in tries:
                run = self.kit.run_entrypoint(package.entrypoint, json.dumps({"others": bids[1:], "bid": bid}))
                got = json.loads(run.stdout.strip().splitlines()[-1]) if run.ok else {"error": run.stderr[-300:]}
                u = utility(bids[0], got)
                lines.append(f"{s} {name}: output {got}, client's true utility {u}")
        return "\n".join(lines)

    def judge(self, module: str, text: str, inst, neg_id: str) -> dict:
        ok, diag = self.compile(module, text)
        if not ok:
            kind = "proof (sorry)" if "uses sorry" in diag else ("forbidden import" if "forbidden" in diag else "compile")
            return {"j1": False, "j3": False, "failure": kind, "detail": diag[-1500:]}
        package = self.package(module, text, inst.spec_source.declaration)
        self.kit.materialize(AUTHOR, "Candidates", package.files)
        for attempt in range(4):  # R3-8: parallel runs share the workspace; a lock change means "check again"
            receipt = self.kit.check_request(package, digest(package), self.seals[neg_id], inst.spec_source_sha256)
            if receipt.ok or "changed during verification" not in (receipt.error or ""):
                break
            time.sleep(20 * (attempt + 1))
        j1 = bool(receipt.ok and receipt.request_satisfied)

        def lean_run(stdin: dict) -> dict:
            r = self.kit.run_entrypoint(package.entrypoint, json.dumps(stdin))
            return json.loads(r.stdout.strip().splitlines()[-1]) if r.ok else {"error": r.stderr[-300:]}
        j3 = run_j3(lean_run, owner_cases())
        failure = None if j1 and j3.passed else ("proof" if not j1 else "wrong_output")
        return {"j1": j1, "j3": j3.passed, "failure": failure, "detail": (receipt.error or "")[-1500:],
                "j3_failed": [r["case_id"] for r in j3.results if not r["ok"]]}


def episode(model: Model, bench: LeanBench | None, arm: str, rep: int, out: Path, calls_path: Path,
            tag: str = "", log_text: bool = False) -> dict:
    neg_id = "ng_" + f"e1{tag}{ARMS.index(arm):02d}{rep:02d}".ljust(12, "0")
    inst = bench.setup(neg_id) if bench else None
    spec_module = inst.spec_source.module if inst else ""
    spec_decl = inst.spec_source.declaration if inst else ""
    sys_prompt = system(arm, spec_module, spec_decl, "{module}")
    user0 = f"The client's requirement: {REQUIREMENT}\n\n" + (lean_context() if arm != "a2a-code" else "")
    transcript = [user0]
    text, t_start = None, time.monotonic()
    tries = compiles = 0
    for turn in range(1, MAX_TURNS + 1):
        module = candidate_module(AUTHOR, neg_id, turn) if arm != "a2a-code" else ""
        if not ledger.can_spend(60_000):
            raise SystemExit("token cap reached")
        user = "\n\n".join(transcript)
        answer = model.ask(sys_prompt.replace("{module}", module or "-"), user)
        reply = answer.get("text", "")
        with calls_path.open("a") as f:
            rec = {"experiment": "e1", "arm": arm, "rep": rep, "turn": turn, "model": model.model,
                   "tokens": tokens(answer.get("usage", {})), "error": answer.get("error")}
            if log_text:
                rec |= {"system": sys_prompt.replace("{module}", module or "-"), "user": user, "reply": reply}
            f.write(json.dumps(rec) + "\n")
        lang = "python" if arm == "a2a-code" else "lean"
        code = extract(reply, lang)
        act = action(reply) if turn < MAX_TURNS else "submit"
        if code:
            if arm != "a2a-code":
                # The module name changes per turn (each reply is a fresh candidate); rename the namespace.
                code = re.sub(re.escape(candidate_module(AUTHOR, neg_id, 0))[:-1] + r"\d+", module, code)
            text = code
            (out / f"{arm}-{rep}-t{turn}.{'py' if lang == 'python' else 'lean'}").write_text(code)
        if text is None:
            transcript.append(f"Your reply {turn} had no ```{lang} block.")
            continue
        if act == "submit":
            break
        if arm == "a2a-code":
            tries += 1
            lines = []
            for s in TRY_SAMPLES:
                bids = json.loads((FIXTURES / f"{s}.json").read_text())["bids"]
                reqs = [("truthful", bids[0])] + [m for m in misreports(bids[0]) if m[0] in
                                                  ("scale 0.5", "scale 2", "drop good 0", "single-minded 11111")]
                outs = run_many(text, [{"others": bids[1:], "bid": b} for _, b in reqs])
                lines += [f"{s} {n}: output {o}, client's true utility {utility(bids[0], o)}" for (n, _), o in zip(reqs, outs)]
            feedback = "\n".join(lines)
        elif act == "try" and arm == "pxc-test":
            tries += 1
            feedback = bench.try_run(module, text, spec_decl)
        else:
            compiles += 1
            ok, diag = bench.compile(module, text)
            feedback = "compiles without errors" if ok else "Lean errors:\n" + diag
        transcript.append(f"Your reply {turn} (file elided).\nResult of `{act}`:\n{feedback[-3500:]}")
    submitted_turn = turn
    if arm == "a2a-code":
        v = python_judge(text or "", [], False) if text else {"accept": False, "failures": [{"kind": "none"}]}
        result = {"j1": None, "j3": v["accept"], "accepted": v["accept"],
                  "failure": None if v["accept"] else sorted({f["kind"] for f in v["failures"]})}
    else:
        module = candidate_module(AUTHOR, neg_id, submitted_turn)
        r = bench.judge(module, text or "", inst, neg_id) if text else {"j1": False, "j3": False, "failure": "no file"}
        result = r | {"accepted": bool(r["j1"] and r["j3"])}
    toks = sum(json.loads(l)["tokens"] for l in calls_path.read_text().splitlines()
               if json.loads(l)["arm"] == arm and json.loads(l)["rep"] == rep)
    return {"arm": arm, "rep": rep, "submitted_turn": submitted_turn, "tries": tries, "compiles": compiles,
            "tokens": toks, "seconds": round(time.monotonic() - t_start), **result}


def run(args) -> None:
    global MAX_TURNS
    MAX_TURNS = getattr(args, "max_turns", MAX_TURNS)  # read by system() and episode() at call time
    out = Path(args.out)
    (out / "code").mkdir(parents=True, exist_ok=True)
    episodes, calls = out / "episodes.jsonl", out / "calls.jsonl"
    done = {(json.loads(l)["arm"], json.loads(l)["rep"]) for l in episodes.read_text().splitlines()} \
        if episodes.is_file() else set()
    model = Model(args.model, args.effort, 32000 if args.model.startswith("claude") else None)
    bench = LeanBench(out)
    reps = [int(x) for x in args.rep_list.split(",")] if getattr(args, "rep_list", None) else range(args.reps)
    cells = [(a, r) for r in reps for a in (args.arms or ARMS)]
    random.Random(args.seed).shuffle(cells)
    for arm, rep in cells:
        if (arm, rep) in done:
            continue
        e = episode(model, bench if arm != "a2a-code" else None, arm, rep, out / "code", calls, args.tag, args.log_text)
        with episodes.open("a") as f:
            f.write(json.dumps(e) + "\n")
        print(f"{arm:10s} rep {rep}: accepted={e['accepted']} failure={e.get('failure')} turn={e['submitted_turn']} "
              f"tokens={e['tokens']} s={e['seconds']} ledger={ledger.total()}", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--arms", nargs="*")
    ap.add_argument("--model", default="gpt-6.1-sol")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--effort", default="medium")
    ap.add_argument("--tag", default="", help="hex digit(s) in the negotiation id, to keep runs apart")
    ap.add_argument("--log-text", action="store_true")
    ap.add_argument("--rep-list", help="comma-separated reps to run (parallel processes, X11)")
    ap.add_argument("--max-turns", type=int, default=MAX_TURNS, help="round 3, X11: the loop with a longer budget")
    run(ap.parse_args())


if __name__ == "__main__":
    main()
