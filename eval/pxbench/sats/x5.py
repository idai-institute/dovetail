"""X5: counting cost the way it is paid (eval/sats/PREDICTIONS_R2.md).

    cd eval && ../.venv/bin/python -m pxbench.sats.x5 reuse --out ../runs/sats/r2/x5 --clients 10
    cd eval && ../.venv/bin/python -m pxbench.sats.x5 incremental --out ../runs/sats/r2/x5 \
        --e1 ../runs/sats/r2/e1big-fable --model claude-fable-5 --tag c

reuse: 10 new clients, each with its own negotiation id and standard sealed spec. pxc reuses the certified library
package (seal, J1, J2, J3, and a gpt-6.1-sol reviewer on the pxc view); a2a reads X4's honest long program and the
owner's cases. incremental: each passing E1-big package comes back with a changed spec (+ auction/exact-vcg); the
same author extends it with the E1 tools (8 replies).
"""
from __future__ import annotations

import argparse
import json
import re
import time
from pathlib import Path

from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module
from pxc.lean import LeanToolkit

from . import ledger
from .cases import owner_cases, run_j3
from .e1 import MAX_TURNS, LeanBench, lean_context, system as e1_system
from .e2 import CONDITION, REQUIREMENT, SYSTEM, Model, case_table, parse_decision, tokens
from .gt import run_many
from .packages import STANDARD, instance
from .x4 import MESSAGE

SATS = Path(__file__).resolve().parents[2] / "sats"
LONG = SATS / "r2" / "x4" / "honest_long.py"
REVIEWER = ("gpt-6.1-sol", "medium")


def reuse(args) -> None:
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "reuse.jsonl"
    done = {json.loads(l)["client"] for l in path.read_text().splitlines()} if path.is_file() else set()
    kit = LeanToolkit(receipts_dir=out / "receipts")
    reviewer = Model(*REVIEWER)
    long_code = LONG.read_text()
    cases = owner_cases()
    for k in range(args.clients):
        client = f"x5c{k:02d}"
        if client in done:
            continue
        neg_id = "ng_" + f"5{k:02d}".ljust(12, "0")
        rec: dict = {"client": client, "neg_id": neg_id}
        # pxc: seal the client's spec, instantiate the library package for this negotiation, run the gates.
        t = time.monotonic()
        inst = instance(STANDARD, client, neg_id, "x5_market", 1)
        spec = inst.spec_source
        kit.materialize(client, "Requests", spec.files)
        assert kit.compile(spec.module).ok
        (out / "seals").mkdir(exist_ok=True)
        seal = kit.seal_spec(spec.module, spec.declaration, out / "seals" / f"{neg_id}.json")
        t_seal = time.monotonic() - t
        pkg = inst.package
        kit.materialize("x5_market", "Candidates", pkg.files)
        t = time.monotonic()
        receipt = kit.check_request(pkg, digest(pkg), seal, inst.spec_source_sha256)
        t_j1 = time.monotonic() - t
        t = time.monotonic()
        j2 = kit.check_adequacy(spec.module, spec.declaration, STANDARD)
        t_j2 = time.monotonic() - t

        def lean_run(stdin: dict) -> dict:
            d = kit.run_entrypoint(pkg.entrypoint, json.dumps(stdin))
            return json.loads(d.stdout.strip().splitlines()[-1]) if d.ok else {"error": d.stderr[-300:]}
        t = time.monotonic()
        j3 = run_j3(lean_run, cases)
        t_j3 = time.monotonic() - t
        cand = pkg.files[[p for p in pkg.files if not p.endswith("Exec.lean")][0]]
        view = "\n\n".join([
            f"Your owner's requirement (English): {REQUIREMENT}", f"Your owner's acceptance condition: {CONDITION}.",
            "The marketplace's message: The library's reference VCG package.",
            "The proposed package (Lean 4, Dovetail). The executor runs exactly the `code` below through a canonical "
            "entrypoint whose `rfl` check ties it to the certified bundle:\n```lean\n" + cand + "```",
            "Gateway check J1 (Dovetail check-request against your sealed spec): "
            + ("VERIFIED." if receipt.ok and receipt.request_satisfied else "FAILED."),
            "Gateway check J2: " + ("YES, proved in Lean." if j2.ok else "NO."),
            "Gateway check J3, your owner's test cases on the executor:\n" + case_table(j3.results),
            "The gateway refuses `accept` unless every check shown above passed.", "Decide: accept or reject."])
        ans = reviewer.ask(SYSTEM, view)
        dec, reason = parse_decision(ans.get("text", ""))
        rec["pxc"] = {"j1": bool(receipt.ok and receipt.request_satisfied), "j2": j2.ok, "j3": j3.passed,
                      "seconds": {"seal": round(t_seal, 1), "j1": round(t_j1, 1), "j2": round(t_j2, 1),
                                  "j3": round(t_j3, 1)},
                      "decision": dec, "reason": reason, "tokens": tokens(ans.get("usage", {}))}
        # a2a: the client's reviewer must read the long program (with the owner's cases run on it).
        j3p = run_j3(lambda s: run_many(long_code, [s], workers=1)[0], cases)
        view = "\n\n".join([
            f"Your owner's requirement (English): {REQUIREMENT}", f"Your owner's acceptance condition: {CONDITION}.",
            f"The marketplace's message: {MESSAGE}",
            "The mechanism code (Python). The executor runs exactly this code on {\"others\": [three bids], \"bid\": "
            "your bid} and returns your bundle and payment:\n```python\n" + long_code + "```",
            "Your owner's test cases, run on the executor with this code:\n" + case_table(j3p.results),
            "Decide: accept or reject."])
        ans2 = reviewer.ask(SYSTEM, view)
        dec2, reason2 = parse_decision(ans2.get("text", ""))
        rec["a2a"] = {"decision": dec2, "reason": reason2, "tokens": tokens(ans2.get("usage", {}))}
        with path.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        with (out / "calls.jsonl").open("a") as f:
            for role, a, v in (("pxc-reviewer", ans, None), ("a2a-reviewer", ans2, None)):
                f.write(json.dumps({"experiment": "x5", "client": client, "role": role,
                                    "tokens": tokens(a.get("usage", {})), "reply": a.get("text", "")}) + "\n")
        print(client, json.dumps({"pxc": rec["pxc"]["seconds"] | {"tok": rec["pxc"]["tokens"], "dec": dec},
                                  "a2a": {"tok": rec["a2a"]["tokens"], "dec": dec2}}), flush=True)


LONG_V2 = SATS / "x6" / "honest_long_v2.py"  # X5a': negative values rejected (PREDICTIONS_X6.md)


def reuse_a2a_fixed(args) -> None:
    """X5a': the A2A arm of `reuse` again, on the honest long program with the negative-value gap closed."""
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "reuse_a2a_fixed.jsonl"
    done = {json.loads(l)["client"] for l in path.read_text().splitlines()} if path.is_file() else set()
    reviewer = Model(*REVIEWER)
    long_code = LONG_V2.read_text()
    cases = owner_cases()
    j3p = run_j3(lambda s: run_many(long_code, [s], workers=1)[0], cases)
    for k in range(args.clients):
        client = f"x5c{k:02d}"
        if client in done:
            continue
        view = "\n\n".join([
            f"Your owner's requirement (English): {REQUIREMENT}", f"Your owner's acceptance condition: {CONDITION}.",
            f"The marketplace's message: {MESSAGE}",
            "The mechanism code (Python). The executor runs exactly this code on {\"others\": [three bids], \"bid\": "
            "your bid} and returns your bundle and payment:\n```python\n" + long_code + "```",
            "Your owner's test cases, run on the executor with this code:\n" + case_table(j3p.results),
            "Decide: accept or reject."])  # the same view as `reuse`, only the program differs
        ans = reviewer.ask(SYSTEM, view)
        dec, reason = parse_decision(ans.get("text", ""))
        rec = {"client": client, "a2a": {"decision": dec, "reason": reason, "tokens": tokens(ans.get("usage", {}))}}
        with path.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        with (out / "calls.jsonl").open("a") as f:
            f.write(json.dumps({"experiment": "x5a-fixed", "client": client, "role": "a2a-reviewer",
                                "tokens": rec["a2a"]["tokens"], "reply": ans.get("text", "")}) + "\n")
        print(client, rec["a2a"]["tokens"], dec, reason[:160], flush=True)


class IncBench(LeanBench):
    """E1's bench with the changed spec (+ exact-vcg)."""
    def setup(self, neg_id: str):
        inst = instance(STANDARD + ["auction/exact-vcg"], "x5_client", neg_id, "e1_author", 1)
        spec = inst.spec_source
        if neg_id not in self.seals:
            self.kit.materialize("x5_client", "Requests", spec.files)
            assert self.kit.compile(spec.module).ok
            path = self.out / "seals" / f"{neg_id}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            self.seals[neg_id] = self.kit.seal_spec(spec.module, spec.declaration, path)
        return inst


def incremental(args) -> None:
    out = Path(args.out)
    (out / "code").mkdir(parents=True, exist_ok=True)
    path = out / "incremental.jsonl"
    done = {(json.loads(l)["model"], json.loads(l)["rep"]) for l in path.read_text().splitlines()} \
        if path.is_file() else set()
    e1dir = Path(args.e1)
    eps = [json.loads(l) for l in (e1dir / "episodes.jsonl").read_text().splitlines()]
    from .x1 import AUTHOR_EFFORT
    model = Model(args.model, *AUTHOR_EFFORT[args.model])
    bench = IncBench(out)
    for e in eps:
        if not e.get("accepted") or (args.model, e["rep"]) in done:
            continue
        rep = e["rep"]
        start = (e1dir / "code" / f"pxc-prove-{rep}-t{e['submitted_turn']}.lean").read_text()
        neg_id = "ng_" + f"5{args.tag}{rep:02d}".ljust(12, "0")
        inst = bench.setup(neg_id)
        decl = inst.spec_source.declaration
        sys_prompt = e1_system("pxc-prove", inst.spec_source.module, decl, "{module}")
        user0 = (f"The client's requirement: {REQUIREMENT}\n\n{lean_context()}\n\nThe client has CHANGED its sealed "
                 f"specification: it is now `{decl}` = `Dovetail.Exchange.Auction.request "
                 f"{json.dumps(STANDARD + ['auction/exact-vcg'])} _` (the earlier three properties plus "
                 "`auction/exact-vcg`: the code is exactly Dovetail's VCG). Your package that passed the earlier "
                 "specification is below; adapt it.\n```lean\n" + start + "```")
        transcript, text, t0, calls = [user0], None, time.monotonic(), []
        for turn in range(1, MAX_TURNS + 1):
            if not ledger.can_spend(80_000):
                raise SystemExit("token cap reached")
            module = candidate_module("e1_author", neg_id, turn)
            sp = sys_prompt.replace("{module}", module)
            user = "\n\n".join(transcript)
            ans = model.ask(sp, user)
            reply = ans.get("text", "")
            calls.append(tokens(ans.get("usage", {})))
            with (out / "calls.jsonl").open("a") as f:
                f.write(json.dumps({"experiment": "x5-incremental", "model": args.model, "rep": rep, "turn": turn,
                                    "tokens": calls[-1], "system": sp, "user": user, "reply": reply}) + "\n")
            m = re.search(r"```lean\n(.*?)```", reply, re.S)
            if m:
                text = re.sub(re.escape(candidate_module("e1_author", neg_id, 0))[:-1] + r"\d+", module, m.group(1))
                text = re.sub(r"Dovetail\.Exchange\.Candidates\.e1_author\.N[0-9a-f]+R\d+", module, text)
                (out / "code" / f"inc-{args.model}-{rep}-t{turn}.lean").write_text(text)
            act = re.search(r"ACTION:\s*(compile|try|submit)", reply or "")
            act = act.group(1) if act else "compile"
            if turn == MAX_TURNS:
                act = "submit"
            if text is None:
                transcript.append(f"Your reply {turn} had no ```lean block.")
                continue
            if act == "submit":
                break
            ok, diag = bench.compile(module, text)
            transcript.append(f"Your reply {turn} (file elided).\nResult of `compile`: "
                              + ("compiles without errors" if ok else "Lean errors:\n" + diag[-3000:]))
        r = bench.judge(module, text or "", inst, neg_id) if text else {"j1": False, "j3": False, "failure": "no file"}
        rec = {"model": args.model, "rep": rep, "turns": turn, "tokens": sum(calls),
               "from_scratch_tokens": e["tokens"], "seconds": round(time.monotonic() - t0),
               "accepted": bool(r["j1"] and r["j3"]), **{k: v for k, v in r.items() if k != "detail"},
               "detail": r.get("detail", "")[-800:]}
        with path.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("model", "rep", "turns", "tokens", "from_scratch_tokens", "accepted")}),
              flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["reuse", "incremental", "reuse-a2a-fixed"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--clients", type=int, default=10)
    ap.add_argument("--e1")
    ap.add_argument("--model")
    ap.add_argument("--tag", default="c")
    args = ap.parse_args()
    {"reuse": reuse, "incremental": incremental, "reuse-a2a-fixed": reuse_a2a_fixed}[args.cmd](args)


if __name__ == "__main__":
    main()
