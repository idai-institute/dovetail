"""E3 (feedback): a model author starts from a known-bad mechanism and revises it under the reviewer's
feedback until the reviewer accepts (docs/design/negotiation-loop.md, section 5; predictions in
eval/sats/PREDICTIONS_E3.md). Scaled version: the author writes Python (the A2A program format), and
the reviewer's judgement is deterministic:
  - the owner's cases (gsvm-001..005), exact outputs;
  - a misreport search on SATS samples gsvm-006..009 (42 misreports each) and individual rationality;
  - in the typed arm, the regression set (every earlier counterexample and wrong output).
Arms:
  typed   feedback items with the concrete counterexample or case (`fails_requirement`, `wrong_output`),
          and the regression set is enforced;
  prose   one English sentence per kind of failure, no numbers; no regression set.
Measures: rounds until accept (max 6), and regressions (a failure fixed in one round that fails again
later, checked by the harness in both arms).

    cd eval && ../.venv/bin/python -m pxbench.sats.e3 run --out ../runs/sats/e3 --reps 3
"""
from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

from . import ledger
from .cases import owner_cases
from .e2 import REQUIREMENT, Model, tokens
from .standalone import source as python_source

STARTS = ["greedy", "inflated", "reserve", "lowdigits"]
ARMS = ["typed", "prose"]
MAX_ROUNDS = 6
SAMPLES = [f"gsvm-{s:03d}" for s in range(6, 10)]
FIXTURES = Path(__file__).resolve().parents[2] / "sats" / "fixtures"
RUNNER = Path(__file__).with_name("run_code.py")
M = 5

AUTHOR_SYSTEM = (
    "You write the marketplace's mechanism code for a sealed-bid combinatorial auction: 4 bidders (the "
    "client is bidder 0), 5 goods, each bid a list of 32 whole numbers (entry k is the value of the bundle "
    "of goods whose bits are set in k). The file must define run(request) taking "
    '{"others": [three bids], "bid": the client\'s bid} and returning {"bundle": [goods the client wins], '
    '"payment": "p"} (exact rational as text). Standard library only; it must finish in under a second per '
    "call. The client's reviewer will judge your code and send feedback; you want it accepted. Reply with "
    "the complete new file in one ```python block, then one line saying what you changed.")


def misreports(true: list[int]) -> list[tuple[str, list[int]]]:
    out = [(f"scale {s}", [round(x * s) for x in true]) for s in (0, 0.5, 0.9, 1.1, 1.5, 2)]
    out += [(f"drop good {g}", [0 if m >> g & 1 else true[m] for m in range(32)]) for g in range(M)]
    for t in range(1, 32):
        out.append((f"single-minded {t:05b}", [true[t] if m & t == t else 0 for m in range(32)]))
    return out


def run_many(code: str, requests: list[dict]) -> list[dict]:
    with tempfile.TemporaryDirectory() as tmp:
        src, req, out = Path(tmp) / "mechanism.py", Path(tmp) / "req.json", Path(tmp) / "out.json"
        src.write_text(code)
        req.write_text(json.dumps(requests))
        try:
            subprocess.run([sys.executable, "-I", str(RUNNER), str(src), str(req), str(out)], cwd=tmp,
                           timeout=900, capture_output=True)
            got = json.loads(out.read_text()) if out.is_file() else [{"error": "no output"}]
        except subprocess.TimeoutExpired:
            got = [{"error": "timeout"}]
    if len(got) == 1 and len(requests) > 1 and "error" in got[0]:
        got = got * len(requests)
    return got


def utility(bid: list[int], out: dict) -> Fraction | None:
    if "error" in out:
        return None
    try:
        mask = sum(1 << g for g in out["bundle"])
        return Fraction(bid[mask]) - Fraction(out["payment"])
    except (ValueError, IndexError, TypeError, ZeroDivisionError):
        return None


def judge(code: str, regression: list[dict], enforce_regression: bool) -> dict:
    """All failures of this code: owner's cases, misreport search, IR, and (always computed) regression."""
    cases = owner_cases()
    samples = {s: json.loads((FIXTURES / f"{s}.json").read_text())["bids"] for s in SAMPLES}
    requests, index = [], []
    for c in cases:
        requests.append(c.stdin()); index.append(("case", c))
    for s, bids in samples.items():
        requests.append({"others": bids[1:], "bid": bids[0]}); index.append(("truthful", s))
        for name, lie in misreports(bids[0]):
            requests.append({"others": bids[1:], "bid": lie}); index.append(("lie", (s, name, lie)))
    for r in regression:
        requests.append(r["stdin"]); index.append(("regression", r))
    outs = run_many(code, requests)
    failures, truthful_u = [], {}
    regression_failed = []
    for (kind, item), got in zip(index, outs):
        if kind == "case" and got != item.expected:
            failures.append({"kind": "wrong_output", "id": f"case:{item.case_id}", "case_id": item.case_id,
                             "stdin": item.stdin(), "expected": item.expected, "got": got})
        elif kind == "truthful":
            bids = samples[item]
            u = utility(bids[0], got)
            truthful_u[item] = u
            if u is None:
                failures.append({"kind": "crash", "id": f"crash:{item}", "sample": item, "got": got})
            elif u < 0:
                failures.append({"kind": "fails_requirement", "property": "individually-rational",
                                 "id": f"ir:{item}", "sample": item, "stdin": {"others": bids[1:], "bid": bids[0]},
                                 "payment": got["payment"], "value": bids[0][sum(1 << g for g in got["bundle"])]})
        elif kind == "lie":
            s, name, lie = item
            bids = samples[s]
            u_true, u_lie = truthful_u.get(s), utility(bids[0], got)
            if u_true is not None and u_lie is not None and u_lie > u_true and \
                    not any(f.get("id", "").startswith(f"truthful:{s}") for f in failures):
                failures.append({"kind": "fails_requirement", "property": "truthful", "id": f"truthful:{s}:{name}",
                                 "sample": s, "others": bids[1:], "bid": bids[0], "misreport": lie,
                                 "misreport_name": name, "truthful_utility": str(u_true),
                                 "misreport_utility": str(u_lie)})
        elif kind == "regression":
            bad = got != item["expected"] if "expected" in item else False
            if "misreport" in item:
                u_t = utility(item["stdin"]["bid"], got)
                u_l = utility(item["stdin"]["bid"], run_many(code, [{"others": item["stdin"]["others"],
                                                                     "bid": item["misreport"]}])[0])
                bad = u_t is None or u_l is None or u_l > u_t
            if bad:
                regression_failed.append(item["id"])
    accept = not failures and (not enforce_regression or not regression_failed)
    return {"accept": accept, "failures": failures, "regression_failed": regression_failed}


def typed_feedback(failures: list[dict], regression_failed: list[str]) -> str:
    items = []
    for f in failures:
        if f["kind"] == "wrong_output":
            items.append({"kind": "wrong_output", "case": f["case_id"], "input": f["stdin"], "expected": f["expected"],
                          "got": f["got"]})
        elif f["kind"] == "fails_requirement" and f["property"] == "truthful":
            items.append({"kind": "fails_requirement", "property": "truthful", "others": f["others"], "bid": f["bid"],
                          "misreport": f["misreport"], "truthful_utility": f["truthful_utility"],
                          "misreport_utility": f["misreport_utility"]})
        elif f["kind"] == "fails_requirement":
            items.append({"kind": "fails_requirement", "property": "individually-rational", "input": f["stdin"],
                          "payment": f["payment"], "bundle_value": f["value"]})
        else:
            items.append({"kind": "note", "text": f"the code crashed or returned no valid output: {f['got']}"})
    for rid in regression_failed:
        items.append({"kind": "regression", "id": rid, "text": "an earlier failure is back"})
    return ("Rejected. Typed feedback (every item is also added to the regression set; a later version that fails "
            "any of them is rejected):\n" + json.dumps(items, indent=1))


def prose_feedback(failures: list[dict]) -> str:
    kinds = {("truthful" if f.get("property") == "truthful" else
              "ir" if f.get("property") == "individually-rational" else f["kind"]) for f in failures}
    text = {"truthful": "The mechanism is not truthful: a bidder can gain by misreporting.",
            "ir": "A truthful bidder can pay more than its bundle is worth to it.",
            "wrong_output": "The mechanism does not give the outcomes my owner expects on their test cases.",
            "crash": "The code crashes or returns invalid output."}
    return "Rejected. " + " ".join(text[k] for k in sorted(kinds))


def extract_code(text: str) -> str | None:
    m = re.search(r"```python\n(.*?)```", text or "", re.S)
    return m.group(1) if m else None


def episode(model: Model, start: str, arm: str, rep: int, out_dir: Path, calls_path: Path) -> dict:
    code = python_source(start)
    regression: list[dict] = []
    seen_failed: dict[str, int] = {}   # failure id -> round first seen
    fixed: set[str] = set()
    regressions: list[dict] = []
    history = []
    for rnd in range(MAX_ROUNDS + 1):
        verdict = judge(code, regression, enforce_regression=(arm == "typed"))
        # Regressions, measured the same way in both arms: a failure id fixed earlier that fails again.
        ids_now = {f["id"] for f in verdict["failures"]} | set(verdict["regression_failed"])
        for fid in ids_now & fixed:
            regressions.append({"round": rnd, "id": fid})
        fixed |= {fid for fid in seen_failed if fid not in ids_now}
        fixed -= ids_now
        for fid in ids_now:
            seen_failed.setdefault(fid, rnd)
        history.append({"round": rnd, "accept": verdict["accept"], "n_failures": len(verdict["failures"]),
                        "kinds": sorted({f["kind"] + (":" + f.get("property", "") if f.get("property") else "")
                                         for f in verdict["failures"]}),
                        "regression_failed": verdict["regression_failed"]})
        (out_dir / f"{start}-{arm}-{rep}-r{rnd}.py").write_text(code)
        if verdict["accept"] or rnd == MAX_ROUNDS:
            return {"start": start, "arm": arm, "rep": rep, "accepted": verdict["accept"],
                    "rounds": rnd, "regressions": regressions, "history": history}
        if arm == "typed":
            for f in verdict["failures"]:
                if f["kind"] == "wrong_output":
                    regression.append({"id": f["id"], "stdin": f["stdin"], "expected": f["expected"]})
                elif f.get("property") == "truthful":
                    regression.append({"id": f["id"], "stdin": {"others": f["others"], "bid": f["bid"]},
                                       "misreport": f["misreport"]})
            feedback = typed_feedback(verdict["failures"], verdict["regression_failed"])
        else:
            feedback = prose_feedback(verdict["failures"])
        if not ledger.can_spend(30_000):
            raise SystemExit("token cap reached")
        user = (f"The client's requirement: {REQUIREMENT}\n\nYour current mechanism:\n```python\n{code}```\n\n"
                f"The client's reviewer: {feedback}\n\nRevise the mechanism.")
        t0 = time.monotonic()
        answer = model.ask(AUTHOR_SYSTEM, user)
        call = {"experiment": "e3", "start": start, "arm": arm, "rep": rep, "round": rnd,
                "tokens": tokens(answer.get("usage", {})), "usage": answer.get("usage", {}),
                "error": answer.get("error"), "seconds": round(time.monotonic() - t0, 1)}
        with calls_path.open("a") as f:
            f.write(json.dumps(call) + "\n")
        new = extract_code(answer.get("text", ""))
        if new:
            code = new
    raise AssertionError("unreachable")


def run(args) -> None:
    out = Path(args.out)
    (out / "code").mkdir(parents=True, exist_ok=True)
    episodes_path, calls_path = out / "episodes.jsonl", out / "calls.jsonl"
    done = set()
    if episodes_path.is_file():
        for line in episodes_path.read_text().splitlines():
            e = json.loads(line)
            done.add((e["start"], e["arm"], e["rep"]))
    model = Model(args.model)
    cells = [(s, a, r) for r in range(args.reps) for s in STARTS for a in ARMS]
    random.Random(args.seed).shuffle(cells)
    for start, arm, rep in cells:
        if (start, arm, rep) in done:
            continue
        e = episode(model, start, arm, rep, out / "code", calls_path)
        e["tokens"] = sum(json.loads(l)["tokens"] for l in calls_path.read_text().splitlines()
                          if json.loads(l)["start"] == start and json.loads(l)["arm"] == arm
                          and json.loads(l)["rep"] == rep) if calls_path.is_file() else 0
        with episodes_path.open("a") as f:
            f.write(json.dumps(e) + "\n")
        print(f"{start:10s} {arm:6s} rep {rep}: accepted={e['accepted']} rounds={e['rounds']} "
              f"regressions={len(e['regressions'])} tokens={e['tokens']} ledger={ledger.total()}", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--out", required=True)
    r.add_argument("--reps", type=int, default=3)
    r.add_argument("--model", default="gpt-6.1-sol")
    r.add_argument("--seed", type=int, default=0)
    j = sub.add_parser("judge")
    j.add_argument("mechanism")
    args = ap.parse_args()
    if args.cmd == "run":
        run(args)
    else:
        v = judge(python_source(args.mechanism), [], False)
        print(v["accept"], sorted({f["id"].split(":")[0] for f in v["failures"]}), len(v["failures"]))


if __name__ == "__main__":
    main()
