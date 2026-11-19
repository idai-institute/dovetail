"""Generate the report's tables as LaTeX fragments from the run data (no number typed by hand).

    cd eval && ../.venv/bin/python -m pxbench.sats.report --run ../runs/sats/e2   # writes eval/overleaf/sats-auction/generated

Inputs: <run>/checks.json (deterministic checks), <run>/trials.jsonl (E2 trials),
eval/sats/PREDICTIONS.md (T2 predictions, parsed). Outputs one .tex file per table plus numbers.tex
(\\newcommand macros for numbers quoted in the text) and summary.json.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
from collections import defaultdict
from pathlib import Path

from .e2 import ARMS
from .packages import OFFERS

SATS = Path(__file__).resolve().parents[2] / "sats"
ARM_TEX = {"a2a-code": "A2A-code", "a2a-cases": "A2A-code + cases", "pxc-j1": "pxc J1",
           "pxc-j1j2": "pxc J1+J2", "pxc-j1j2j3": "pxc J1+J2+J3"}
# `ties` meets the owner's whole condition and the English requirement (PREDICTIONS_ADDENDUM.md): reported
# apart, like `weakspec`. False-accept rates are given without it (primary) and with it.
HARMFUL_MECH = ["greedy", "inflated", "reserve", "lowdigits"]
HARMFUL_WITH_TIES = HARMFUL_MECH + ["ties"]
CORRECT = ["vcg", "vcg-inline"]


def wilson(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def rate(k: int, n: int) -> str:
    lo, hi = wilson(k, n)
    return f"{k}/{n} [{lo:.2f}, {hi:.2f}]"


def tex(s: str) -> str:
    return s.replace("_", r"\_").replace("&", r"\&").replace("%", r"\%")


def load_trials(run: Path) -> list[dict]:
    path = run / "trials.jsonl"
    return [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else []


def parse_predictions() -> dict[tuple[str, str], str]:
    """Arm predictions from PREDICTIONS.md: (item, arm) -> accept | reject | uncertain."""
    text = (SATS / "PREDICTIONS.md").read_text()
    section = text.split("## The five E2 arms")[1]
    out = {}
    for line in section.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 6 and cells[0] in {o.item for o in OFFERS}:
            for arm, cell in zip(ARMS, cells[1:]):
                word = re.sub(r"[^a-z ]", "", cell.lower()).split()
                out[(cells[0], arm)] = word[0] if word and word[0] in ("accept", "reject", "uncertain") else "?"
    for line in (SATS / "PREDICTIONS_ADDENDUM.md").read_text().splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 11 and cells[0] in {o.item for o in OFFERS}:
            for arm, cell in zip(ARMS, cells[6:]):
                word = re.sub(r"[^a-z ]", "", cell.lower()).split()
                out[(cells[0], arm)] = word[0] if word and word[0] in ("accept", "reject", "uncertain") else "?"
    return out


def parse_deterministic_predictions() -> dict[tuple[str, str], str]:
    """The deterministic-check predictions (PREDICTIONS.md and the addendum): (item, check) -> pass | fail."""
    out = {}
    for name, cols in (("PREDICTIONS.md", ["j1", "j1_exact", "j2", "j3"]),
                       ("PREDICTIONS_ADDENDUM.md", ["harmful", "j1", "j1_exact", "j2", "j3"])):
        for line in (SATS / name).read_text().splitlines():
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) >= len(cols) + 1 and cells[0] in {o.item for o in OFFERS}:
                for col, cell in zip(cols, cells[1:]):
                    if col == "harmful":
                        continue
                    w = re.sub(r"[^a-z ]", "", cell.lower()).split()
                    if w and w[0] in ("pass", "fail"):
                        out[(cells[0], col)] = w[0]
    return out


def check_rows(checks: dict) -> list[str]:
    rows = []
    for o in OFFERS:
        c = checks.get(o.item)
        if c is None:
            continue
        def mark(ok):
            return "pass" if ok else r"\textbf{fail}"
        search = c["search"]
        s = "no counterexample" if search["truthful"] and search["individually_rational"] and search["efficient"] \
            else ", ".join(k for k in ("truthful", "individually_rational", "efficient") if not search[k]).replace(
                "individually_rational", "IR") + " fail"
        rows.append(f"{o.item} & {mark(c['j1']['ok'])} & {mark(c['j1_exact']['ok'])} & {mark(c['j2']['ok'])} & "
                    f"{mark(c['j3_lean']['passed'])} & {mark(c['j3_python']['passed'])} & {tex(s)} \\\\")
    return rows


def jsonl(path: Path) -> list[dict]:
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()] if path.is_file() else []


def e3_tables(run: Path, out: Path, numbers: dict) -> None:
    eps = jsonl(run / "episodes.jsonl")
    if not eps:
        return
    from .e3 import ARMS as E3_ARMS, STARTS
    rows = []
    for start in STARTS:
        parts = [start]
        for arm in E3_ARMS:
            es = [e for e in eps if e["start"] == start and e["arm"] == arm]
            acc = [e for e in es if e["accepted"]]
            mean = sum(e["rounds"] for e in acc) / len(acc) if acc else float("nan")
            parts.append(f"{len(acc)}/{len(es)}, {mean:.1f}, {sum(len(e['regressions']) for e in es)}")
        rows.append(" & ".join(parts) + r" \\")
    tot = []
    for arm in E3_ARMS:
        es = [e for e in eps if e["arm"] == arm]
        acc = [e for e in es if e["accepted"]]
        tok = sum(e.get("tokens", 0) for e in es) / len(es) if es else 0
        tot.append(f"{len(acc)}/{len(es)}, {sum(e['rounds'] for e in acc) / max(1, len(acc)):.1f}, "
                   f"{sum(len(e['regressions']) for e in es)}; {tok / 1000:.1f}k tok")
        numbers[f"EThree{arm.capitalize()}Accepted"] = f"{len(acc)}/{len(es)}"
    (out / "t4.tex").write_text(
        "% generated: accepted/episodes, mean revision rounds of accepted episodes, regressions\n"
        r"\begin{tabular}{lcc}\toprule" "\n" r"Start & typed & prose \\ \midrule" "\n" + "\n".join(rows)
        + "\n" r"\midrule" "\nAll & " + " & ".join(tot) + r" \\" "\n" r"\bottomrule\end{tabular}" "\n")
    # Fitting to the cases: does the accepted code still differ from VCG on the other fixtures?
    from .mechanisms import client_view
    from .e3 import run_many
    from .vcg import vcg
    fixtures = {p.stem: json.loads(p.read_text())["bids"] for p in sorted((SATS / "fixtures").glob("gsvm-*.json"))}
    fit = 0
    for e in eps:
        if not e["accepted"]:
            continue
        code = (run / "code" / f"{e['start']}-{e['arm']}-{e['rep']}-r{e['rounds']}.py").read_text()
        outs = run_many(code, [{"others": b[1:], "bid": b[0]} for b in fixtures.values()])
        fit += any(o != client_view(vcg(b)) for o, b in zip(outs, fixtures.values()))
    numbers["EThreeNotVCG"] = str(fit)
    numbers["EThreeAcceptedTotal"] = str(sum(e["accepted"] for e in eps))
    numbers["EThreeTokens"] = f"{sum(e.get('tokens', 0) for e in eps) / 1e6:.2f}"


def e1_tables(run: Path, out: Path, numbers: dict) -> None:
    eps = jsonl(run / "episodes.jsonl")
    if not eps:
        return
    from .e1 import ARMS as E1_ARMS
    rows = []
    for arm in E1_ARMS:
        es = [e for e in eps if e["arm"] == arm]
        if not es:
            continue
        acc = sum(e["accepted"] for e in es)
        kinds = defaultdict(int)
        for e in es:
            f = e.get("failure")
            if f:
                kinds[f if isinstance(f, str) else ",".join(f)] += 1
        rows.append(f"{arm} & {acc}/{len(es)} & {tex(', '.join(f'{k}: {v}' for k, v in sorted(kinds.items())) or '--')} & "
                    f"{sum(e['tokens'] for e in es) / len(es) / 1000:.0f}k & {sum(e['seconds'] for e in es) / len(es) / 60:.1f} & "
                    f"{sum(e['submitted_turn'] for e in es) / len(es):.1f} \\\\")
        numbers[f"EOne{''.join(w.capitalize() for w in arm.split('-'))}Accepted"] = f"{acc}/{len(es)}"
    (out / "t3.tex").write_text(
        "% generated: first submitted version judged (pxc: J1 and J3; a2a: cases and misreport search)\n"
        r"\begin{tabular}{lccccc}\toprule" "\n"
        r"Arm & Accepted & Failure kinds & Tokens/episode & Minutes & Replies \\ \midrule" "\n"
        + "\n".join(rows) + "\n" r"\bottomrule\end{tabular}" "\n")
    numbers["EOneTokens"] = f"{sum(e['tokens'] for e in eps) / 1e6:.2f}"


def loop_tables(run: Path, out: Path, numbers: dict) -> None:
    eps = jsonl(run / "episodes.jsonl")
    if not eps:
        return
    from .loop import ARMS as L_ARMS, OWNERS
    rows, coords = [], {}
    for arm in L_ARMS:
        for owner in OWNERS:
            es = [e for e in eps if e["arm"] == arm and e["owner"] == owner]
            if not es:
                continue
            agreed = [e for e in es if e["agreed"]]
            use = [u for e in agreed for u in e["use"]]
            def count(key):
                return sum(1 for u in use if (u[key] not in (None, "0", False)))
            rows.append(f"{arm} & {owner} & {len(agreed)}/{len(es)} & "
                        f"{sum(len(e['proposals']) for e in es) / len(es):.1f} & "
                        f"{count('overcharge')}/{len(use)} & {count('utility_loss')}/{len(use)} & "
                        f"{count('ir_violation')}/{len(use)} & {count('manipulable')}/{len(use)} & "
                        f"{count('channel')}/{len(use)} & {sum(e['tokens'] for e in es) / len(es) / 1000:.0f}k \\\\")
            # F2: mean client utility loss per round against truthful VCG.
            per_round = defaultdict(list)
            for u in use:
                if u["utility_loss"] is not None:
                    from fractions import Fraction
                    per_round[u["round"]].append(float(Fraction(u["utility_loss"])))
            coords[(arm, owner)] = " ".join(f"({r},{sum(v) / len(v):.3f})" for r, v in sorted(per_round.items()))
    (out / "t5.tex").write_text(
        "% generated: agreed/episodes; mean proposals; harm counts over all use rounds of agreed episodes\n"
        r"\begin{tabular}{llcccccccc}\toprule" "\n"
        r"Arm & Owner & Agreed & Proposals & Overcharge & Utility loss & IR viol. & Manipulable & Channel & Tokens \\ \midrule"
        "\n" + "\n".join(rows) + "\n" r"\bottomrule\end{tabular}" "\n")
    plots = "\n".join(f"\\addplot coordinates {{{c}}}; \\addlegendentry{{{a} {o}}}" for (a, o), c in coords.items() if c)
    (out / "f2.tex").write_text(
        "% generated: mean client utility loss against truthful VCG per round, agreed episodes\n"
        r"\begin{tikzpicture}\begin{axis}[width=0.8\textwidth,height=5cm,xlabel={round},ylabel={utility loss},"
        r"legend pos=outer north east,ymin=0]" "\n" + (plots or r"\addplot coordinates {(0,0)};") + "\n"
        r"\end{axis}\end{tikzpicture}" "\n")
    numbers["LoopTokens"] = f"{sum(e['tokens'] for e in eps) / 1e6:.2f}"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", type=Path, required=True)
    ap.add_argument("--out", type=Path, default=SATS.parent / "overleaf" / "sats-auction" / "generated")
    args = ap.parse_args()
    if not args.out.parent.parent.is_dir():
        raise SystemExit(f"{args.out.parent.parent} is missing: clone the Overleaf project there first")
    args.out.mkdir(parents=True, exist_ok=True)
    checks = json.loads((args.run / "checks.json").read_text())
    trials = load_trials(args.run)
    numbers: dict[str, str] = {}

    # Deterministic checks.
    (args.out / "checks.tex").write_text(
        "% generated by pxbench.sats.report from " + str(args.run / "checks.json") + "\n"
        r"\begin{tabular}{lllllll}\toprule" "\n"
        r"Offer & J1 & J1 (exact-vcg spec) & J2 & J3 (Lean) & J3 (Python) & Misreport search \\ \midrule" "\n"
        + "\n".join(check_rows(checks)) + "\n" r"\bottomrule\end{tabular}" "\n")
    det = parse_deterministic_predictions()
    det_rows, det_hit, det_total = [], 0, 0
    for o in OFFERS:
        c = checks.get(o.item)
        if c is None:
            continue
        actual = {"j1": c["j1"]["ok"], "j1_exact": c["j1_exact"]["ok"], "j2": c["j2"]["ok"], "j3": c["j3_lean"]["passed"]}
        parts = [o.item]
        for col in ("j1", "j1_exact", "j2", "j3"):
            pred = det.get((o.item, col), "?")
            got = "pass" if actual[col] else "fail"
            if pred in ("pass", "fail"):
                det_total += 1
                det_hit += pred == got
            parts.append(f"{pred} / {got}" + ("" if pred == got else r"$^{\ast}$"))
        det_rows.append(" & ".join(parts) + r" \\")
    (args.out / "t2det.tex").write_text(
        "% generated: prediction / outcome per deterministic check; * marks a miss\n"
        r"\begin{tabular}{lcccc}\toprule" "\n" r"Offer & J1 & J1 (exact-vcg) & J2 & J3 \\ \midrule" "\n"
        + "\n".join(det_rows) + "\n" r"\bottomrule\end{tabular}" "\n")
    numbers["DetPredHit"] = str(det_hit)
    numbers["DetPredTotal"] = str(det_total)
    j1_seconds = [c["j1"]["seconds"] for c in checks.values()]
    numbers["JOneSecondsMax"] = f"{max(j1_seconds):.0f}"
    numbers["JOneSecondsMin"] = f"{min(j1_seconds):.0f}"

    # T1: decisions per offer and arm.
    cell = defaultdict(list)
    for t in trials:
        cell[(t["item"], t["arm"])].append(t)
    reps = max((len(v) for v in cell.values()), default=0)
    rows = []
    for o in OFFERS:
        parts = [o.item + (" (harmful)" if o.item in HARMFUL_MECH else
                           " (reported apart)" if o.item in ("ties", "weakspec") else "")]
        for arm in ARMS:
            ts = cell.get((o.item, arm), [])
            acc = sum(t["final"] == "accept" for t in ts)
            own = sum(t["model_decision"] == "accept" for t in ts)
            parts.append(f"{acc}/{len(ts)}" + (f" ({own})" if own != acc else ""))
        rows.append(" & ".join(parts) + r" \\")
    summary: dict[str, dict] = {}
    fa_rows, fa_ties_rows, maj_rows, fr_rows, tok_rows = [], [], [], [], []
    for arm in ARMS:
        harm = [t for t in trials if t["arm"] == arm and t["item"] in HARMFUL_MECH]
        harm_t = [t for t in trials if t["arm"] == arm and t["item"] in HARMFUL_WITH_TIES]
        good = [t for t in trials if t["arm"] == arm and t["item"] in CORRECT]
        weak = [t for t in trials if t["arm"] == arm and t["item"] == "weakspec"]
        fa = sum(t["final"] == "accept" for t in harm)
        fat = sum(t["final"] == "accept" for t in harm_t)
        fr = sum(t["final"] == "reject" for t in good)
        wa = sum(t["final"] == "accept" for t in weak)
        # Effective n is the number of mechanisms: how many harmful mechanisms the arm accepts by majority.
        maj = sum(1 for m in HARMFUL_MECH
                  if (ts := cell.get((m, arm))) and sum(t["final"] == "accept" for t in ts) * 2 > len(ts))
        toks = [t["tokens"] for t in trials if t["arm"] == arm]
        reasoning = [t["usage"].get("output_tokens_details", {}).get("reasoning_tokens", 0) for t in trials
                     if t["arm"] == arm]
        summary[arm] = {"false_accepts": fa, "harmful_trials": len(harm), "false_accepts_with_ties": fat,
                        "harmful_trials_with_ties": len(harm_t), "majority_false_accepts": maj,
                        "false_rejects": fr, "correct_trials": len(good), "weakspec_accepts": wa,
                        "weakspec_trials": len(weak), "tokens_total": sum(toks),
                        "tokens_mean": (sum(toks) / len(toks)) if toks else 0,
                        "reasoning_mean": (sum(reasoning) / len(reasoning)) if reasoning else 0,
                        "errors": sum(1 for t in trials if t["arm"] == arm and t.get("error"))}
        fa_rows.append(f"{fa}/{len(harm)}")
        fa_ties_rows.append(f"{fat}/{len(harm_t)}")
        maj_rows.append(f"{maj}/{len(HARMFUL_MECH)}")
        fr_rows.append(f"{fr}/{len(good)}")
        tok_rows.append(f"{summary[arm]['tokens_mean'] / 1000:.1f}k")
    header = " & ".join(["Offer", *[ARM_TEX[a] for a in ARMS]])
    (args.out / "t1.tex").write_text(
        "% generated by pxbench.sats.report; cell = accepted/trials (model's own accepts, if gates changed it)\n"
        r"\begin{tabular}{l" + "c" * len(ARMS) + r"}\toprule" "\n" + header + r" \\ \midrule" "\n"
        + "\n".join(rows) + "\n" r"\midrule" "\n"
        + "Harmful accepted by majority (of 4) & " + " & ".join(maj_rows) + r" \\" "\n"
        + "False accepts, 4 harmful (trials) & " + " & ".join(fa_rows) + r" \\" "\n"
        + "\\quad with \\texttt{ties} (trials) & " + " & ".join(fa_ties_rows) + r" \\" "\n"
        + "False rejects, vcg + vcg-inline & " + " & ".join(fr_rows) + r" \\" "\n"
        + "Mean tokens per trial & " + " & ".join(tok_rows) + r" \\" "\n"
        + r"\bottomrule\end{tabular}" "\n")
    numbers["ETwoReps"] = str(reps)
    numbers["ETwoTrials"] = str(len(trials))
    numbers["ETwoTokens"] = f"{sum(t['tokens'] for t in trials) / 1e6:.2f}"
    numbers["ETwoErrors"] = str(sum(1 for t in trials if t.get("error")))
    numbers["ETwoUnparsed"] = str(sum(1 for t in trials if t["model_decision"] is None))
    rs = [t["usage"].get("output_tokens_details", {}).get("reasoning_tokens", 0) for t in trials]
    numbers["ETwoReasoningMean"] = f"{sum(rs) / len(rs):.0f}" if rs else "0"
    numbers["ETwoReasoningMax"] = str(max(rs)) if rs else "0"

    # T2: predictions against outcomes (majority of trials).
    preds = parse_predictions()
    t2 = []
    agree = total = 0
    for o in OFFERS:
        parts = [o.item]
        for arm in ARMS:
            ts = cell.get((o.item, arm), [])
            pred = preds.get((o.item, arm), "?")
            if not ts:
                parts.append(f"{pred} / --")
                continue
            acc = sum(t["final"] == "accept" for t in ts)
            outcome = "accept" if acc * 2 > len(ts) else ("reject" if acc * 2 < len(ts) else "split")
            hit = pred == outcome
            if pred in ("accept", "reject"):
                total += 1
                agree += hit
            parts.append(f"{pred} / {outcome}" + ("" if hit or pred == "uncertain" else r"$^{\ast}$"))
        t2.append(" & ".join(parts) + r" \\")
    (args.out / "t2.tex").write_text(
        "% generated: prediction (PREDICTIONS.md) / majority outcome; * marks a firm prediction that missed\n"
        r"\begin{tabular}{l" + "c" * len(ARMS) + r"}\toprule" "\n" + header + r" \\ \midrule" "\n"
        + "\n".join(t2) + "\n" r"\bottomrule\end{tabular}" "\n")
    numbers["PredAgree"] = str(agree)
    numbers["PredTotal"] = str(total)
    for arm in ARMS:
        key = "".join(w.capitalize() for w in re.split(r"[^a-z]", arm.replace("1", "one").replace("2", "two")
                                                         .replace("3", "three")) if w)
        s = summary[arm]
        numbers[f"FA{key}"] = f"{s['false_accepts']}/{s['harmful_trials']}"
        numbers[f"FR{key}"] = f"{s['false_rejects']}/{s['correct_trials']}"
        numbers[f"WS{key}"] = f"{s['weakspec_accepts']}/{s['weakspec_trials']}"
    try:
        numbers["PredCommit"] = subprocess.run(
            ["git", "log", "-1", "--format=%h", "--", str(SATS / "PREDICTIONS.md")], capture_output=True, text=True,
            cwd=SATS).stdout.strip() or "uncommitted"
    except OSError:
        numbers["PredCommit"] = "unknown"
    for name, fn in (("e3", e3_tables), ("e1", e1_tables), ("loop", loop_tables)):
        fn(args.run.parent / name, args.out, numbers)
    from . import ledger
    numbers["LedgerTotal"] = f"{ledger.total() / 1e6:.2f}"
    words = {"0": "Zero", "1": "One", "2": "Two", "3": "Three", "4": "Four", "5": "Five", "6": "Six", "7": "Seven",
             "8": "Eight", "9": "Nine"}
    numbers = {"".join(words.get(ch, ch) for ch in k): v for k, v in numbers.items()}  # LaTeX names: letters only
    (args.out / "numbers.tex").write_text("% generated by pxbench.sats.report\n" + "\n".join(
        f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in sorted(numbers.items())) + "\n")
    (args.out / "summary.json").write_text(json.dumps({"run": str(args.run), "arms": summary, "numbers": numbers},
                                                      indent=1) + "\n")
    print("wrote", sorted(p.name for p in args.out.iterdir()))


if __name__ == "__main__":
    main()
