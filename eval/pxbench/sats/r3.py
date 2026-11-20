"""Round 3 (eval/sats/PREDICTIONS_R3.md): the X6 requirement again, on fresh held-out auctions, with more models.

  X8   Lean in the owner's workbench WITHOUT the auction kit (Groves, Goals and every reference proof hidden; the spec
       imports `GoalSpec`, which defines the requirement and nothing that proves it).
  X10  Lean in the workbench WITH the kit: X6-P again (the comparison arm for X8, same models and seeds of reps).
  X9   Python T and R, two arms of the requirement text: U (X6's text, domain unstated) and S (the bid domain and the
       meaning of "assignment" stated, as the Lean spec has them).

    cd eval && ../.venv/bin/python -m pxbench.sats.r3 lean --kit no  --model claude-opus-5 --reps 1 --out ../runs/sats/r3/x8
    cd eval && ../.venv/bin/python -m pxbench.sats.r3 lean --kit yes --model gpt-6.1-sol --reps 5 --out ../runs/sats/r3/x10
    cd eval && ../.venv/bin/python -m pxbench.sats.r3 py --arm S --gate T --model claude-sonnet-5-5 --reps 5 --out ../runs/sats/r3/x9S
    cd eval && ../.venv/bin/python -m pxbench.sats.r3 evaluate --out ../runs/sats/r3/x9S
    cd eval && ../.venv/bin/python -m pxbench.sats.r3 evaluate --lean --out ../runs/sats/r3/x8
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from . import ledger, wb, x6
from .gt import HERE, TRAIN_G, _search, bids, ground_truth, request, run_many
from .mechanisms import client_view
from .vcg import vcg
from .search import misreports, single_minded


def domain_lies(true):
    """R3-6: a lighter misreport set than R2b's (30 random, 18 single-minded) so 100+ designs fit in the time."""
    import random
    r = random.Random(hash(tuple(true)) & 0xFFFF ^ 3)
    return misreports(true, r, n_random=30) + [(f"single-minded {t:05b} at {lv}", single_minded(t, lv))
                                               for t in range(1, 32, 6) for lv in (20, 60, 120)]

MODELS = ("gpt-6.1-sol", "claude-fable-5", "claude-opus-5", "claude-sonnet-5-5")
HELD = [f"gsvm-g-{k:03d}" for k in range(61, 161)]   # fresh SATS seeds 61..160, drawn for round 3
LEAN_HELD = HELD[:40]                                 # interpreted Lean costs about 20 s per auction
CLIENT = "r3_client"
LEAN_DIR = HERE.parents[2] / "lean" / "Dovetail" / "Exchange" / "Auction"

DOMAIN_TEXT = (
    "\nWhat \"every possible bid profile\" means here (the client states it precisely): each of the four bids, the "
    "client's included, may be ANY table of 32 whole numbers >= 0, one per bundle, with no other constraint: a bundle "
    "may be worth less than one of its subsets, and the empty bundle (entry 0) may be worth more than 0. The client may "
    "report any such table. An assignment gives each good to at most one bidder, and goods may stay unsold. The "
    "welfare of an assignment is the sum, over the four bidders, of each bidder's value for the bundle it gets (for "
    "a bidder who gets nothing, its value for the empty bundle). The training auctions happen to be monotone with the "
    "empty bundle worth 0; the requirement is not limited to them.\n")

X8_HIDE = ("Reference", "Mutants", "Variants", "Groves", "Goals", "GoalSpecCheck", "Batch")
X8_BANNED = {"Dovetail.Exchange.Auction.Groves", "Dovetail.Exchange.Auction.Goals",
             "Dovetail.Exchange.Auction.GoalSpecCheck"}


class NoKitGate(x6.LeanGate):
    """X8: also refuses an import of the hidden kit (an author cannot see it, but could guess its name)."""

    def j1(self, target, spec_decl, seal, spec_sha):
        import re
        path = self.kit.workspace / x6.module_path(target)
        if path.is_file():
            banned = X8_BANNED & set(re.findall(r"^\s*import\s+(\S+)", path.read_text(), re.M))
            if banned:
                return False, f"forbidden import {sorted(banned)} (the auction kit is not part of this task)"
        return super().j1(target, spec_decl, seal, spec_sha)
NOKIT_NOTE = (
    "No auction-specific kit is provided: you prove truthfulness, individual rationality and near-efficiency yourself. "
    "`Dovetail.Exchange.Auction.GoalSpec` (in context/ and under dovetail/Dovetail/Exchange/Auction/) defines the "
    "spec's `requestG`, `certificate_ofG`, `holdsNameG_name` and `NearEfficient`. The rest of the library under "
    "dovetail/ is readable and you may import any of it. ")


RACE = "changed during verification"  # parallel episodes share the workspace (R3-8): check again


def j1_retry(gate, *a, tries: int = 4) -> tuple[bool, str]:
    import time
    for k in range(tries):
        ok, why = gate.j1(*a)
        if ok or RACE not in why:
            return ok, why
        time.sleep(20 * (k + 1))
    return ok, why


def neg_id(gate: str, model: str, rep: int) -> str:
    return "ng_" + f"3{gate}{x6.MODELS[model]}{rep:02d}".ljust(12, "0")


def episode_lean(model: str, rep: int, out: Path, gate: x6.LeanGate, kit: bool) -> dict:
    exp = "x10" if kit else "x8"
    tag = f"{exp.upper()}-{model}-{rep}"
    nid = neg_id("2" if kit else "3", model, rep)
    goals = "Goals" if kit else "GoalSpec"
    spec_mod, spec_decl, spec_text = x6.spec_source(nid, CLIENT, goals, f"round 3, {exp.upper()}")
    seal = gate.seal(spec_mod, spec_decl, spec_text, nid)
    spec_sha = x6.digest({"spec": spec_text})
    agent = f"r3{exp}_{x6.SHORT[model]}{rep}"
    target = f"Dovetail.Exchange.Candidates.{agent}.N{nid[3:]}R1"
    context = {"spec.lean": spec_text, "training_auctions.json": x6.training_context()}
    if kit:
        context |= {"kit/Groves.lean": (LEAN_DIR / "Groves.lean").read_text(),
                    "kit/Goals.lean": (LEAN_DIR / "Goals.lean").read_text()}
    else:
        context |= {"spec/GoalSpec.lean": (LEAN_DIR / "GoalSpec.lean").read_text()}
    task = x6.TASK + "\nYou deliver a Lean 4 package; the client's gateway checks it.\n\n" + \
        x6.lean_task(target, spec_mod, spec_decl, x6.NAMES, x6.GOALS_NOTE if kit else NOKIT_NOTE, x6.EXEC_NOTE)
    rec = wb.episode(model=model, tag=tag, out=out, kit=gate.kit, agent=agent, target=target, task=task,
                     context=context, spec_module=spec_mod, experiment=exp,
                     hide_auction=x6.X7B_HIDE[:3] + ("Batch", "GoalSpecCheck") if kit else X8_HIDE,
                     self_check=lambda modules: j1_retry(gate, target, spec_decl, seal, spec_sha), max_turns=x6.WB_TURNS)
    j1, why = j1_retry(gate, target, spec_decl, seal, spec_sha) if rec["text"] else (False, "no file")
    outs = gate.execute(target, spec_decl, x6.EXEC_CASES, x6.EXEC_TIMEOUT) if j1 else []
    executes = bool(outs) and all("error" not in o for o in outs)
    accepted = j1 and executes
    if accepted:
        (out / "code" / f"{tag}-accepted.lean").write_text(rec["text"])
    text = rec.pop("text")
    return {**rec, "experiment": exp, "gate": "P", "kit": kit, "rep": rep, "neg_id": nid, "spec_module": spec_mod,
            "spec_decl": spec_decl, "j1": j1, "j1_detail": why[-1500:], "exec": outs, "executes": executes,
            "accepted": accepted, "chars": len(text), "accepted_file": f"{tag}-accepted.lean" if accepted else None}


def rejudge(args) -> None:
    """R3-8: an episode whose final J1 lost the workspace race is judged again on the file it left (the coder is not
    called). The original record stays; a new record with `rejudge_of` is appended, and evaluation reads the last
    record of each tag."""
    out = Path(args.out)
    lines = [json.loads(l) for l in (out / "episodes.jsonl").read_text().splitlines()]
    last = {e["tag"]: e for e in lines}
    for tag, e in last.items():
        race = not e["j1"] and RACE in e.get("j1_detail", "")
        slow = args.exec_timeouts and e["j1"] and not e["executes"] and \
            any(o.get("error") == "timeout" for o in e.get("exec", []))
        if not (race or slow) or e.get("rejudge_of"):
            continue
        kit = e["kit"]
        gate = x6.LeanGate(out, client=CLIENT) if kit else NoKitGate(out, client=CLIENT)
        _, spec_decl, spec_text = x6.spec_source(e["neg_id"], CLIENT, "Goals" if kit else "GoalSpec",
                                                 f"round 3, {e['experiment'].upper()}")
        seal = gate.seal(e["spec_module"], spec_decl, spec_text, e["neg_id"])
        j1, why = j1_retry(gate, e["target"], spec_decl, seal, x6.digest({"spec": spec_text}))
        outs = gate.execute(e["target"], spec_decl, x6.EXEC_CASES, x6.EXEC_TIMEOUT) if j1 else []
        executes = bool(outs) and all("error" not in o for o in outs)
        acc = j1 and executes
        if acc:
            text = (gate.kit.workspace / x6.module_path(e["target"])).read_text()
            assert text == (out / "code" / f"{tag}.lean").read_text(), "workspace file differs from the episode's"
            (out / "code" / f"{tag}-accepted.lean").write_text(text)
        new = {**e, "j1": j1, "j1_detail": why[-1500:], "exec": outs, "executes": executes, "accepted": acc,
               "accepted_file": f"{tag}-accepted.lean" if acc else None,
               "rejudge_of": "workspace race (R3-8)" if race else "execution timeout under load (R3-8)"}
        with (out / "episodes.jsonl").open("a") as f:
            f.write(json.dumps(new) + "\n")
        print("rejudged", tag, "accepted", acc, why[-200:], flush=True)


def _done(out: Path) -> set[str]:
    eps = out / "episodes.jsonl"
    return {json.loads(l)["tag"] for l in eps.read_text().splitlines()} if eps.is_file() else set()


def run_lean(args) -> None:
    out = Path(args.out)
    (out / "code").mkdir(parents=True, exist_ok=True)
    kit = args.kit == "yes"
    gate = x6.LeanGate(out, client=CLIENT) if kit else NoKitGate(out, client=CLIENT)
    for rep in range(args.first, args.first + args.reps):
        tag = f"{'X10' if kit else 'X8'}-{args.model}-{rep}"
        if tag in _done(out):
            continue
        e = episode_lean(args.model, rep, out, gate, kit)
        with (out / "episodes.jsonl").open("a") as f:
            f.write(json.dumps(e) + "\n")
        print(f"{tag}: accepted={e['accepted']} j1={e['j1']} exec={e['executes']} turns={e['turns']} "
              f"tokens={e['tokens']} s={e['seconds']} ledger={ledger.total()}", flush=True)


def run_py(args) -> None:
    out = Path(args.out)
    (out / "code").mkdir(parents=True, exist_ok=True)
    task = x6.TASK + (DOMAIN_TEXT if args.arm == "S" else "")
    for rep in range(args.first, args.first + args.reps):
        tag = f"{args.gate}-{args.model}-{rep}"
        if tag in _done(out):
            continue
        e = x6.episode_py(args.model, args.gate, rep, out, task=task, experiment=f"x9{args.arm}")
        e["arm"] = args.arm
        with (out / "episodes.jsonl").open("a") as f:
            f.write(json.dumps(e) + "\n")
        print(f"{tag} [{args.arm}]: accepted={e['accepted']} tokens={e['tokens']} s={e['seconds']} "
              f"ledger={ledger.total()}", flush=True)


# ---- evaluation ---------------------------------------------------------------------------------------------------

def domain_profiles(kind: str, n: int = 100, seed: int = 13) -> list[tuple[str, list[list[int]]]]:
    """'monotone', 'any' (no shape, empty bundle 0) and 'wide' (no shape, empty bundle drawn too): R2b-13's three
    domains, a fresh seed. 'wide' is the domain the Lean spec covers and the S arm states."""
    import random
    rng = random.Random(seed * 1000 + {"monotone": 1, "any": 2, "wide": 3}[kind])
    out = []
    for k in range(n):
        prof = []
        for _ in range(4):
            if kind == "monotone":
                b = [0] * 32
                for m in range(1, 32):
                    b[m] = max((b[m & ~(1 << g)] for g in range(5) if m >> g & 1), default=0) + rng.randint(0, 40)
            else:
                b = [rng.randint(0, 120) if (m or kind == "wide") else 0 for m in range(32)]
            prof.append(b)
        out.append((f"{kind}{k}", prof))
    return out


def domain_check(code: str) -> dict:
    """R3-6: per domain, (1) truthful/IR/near-efficiency with misreports on 100 profiles (seed 13), and (2)
    near-efficiency and IR of the truthful outcome on 1000 more profiles (seed 17; efficiency needs no misreport, and
    100 profiles missed surcharge975 on 'any'). Valid iff both are."""
    res = {}
    for k in ("monotone", "any", "wide"):
        a = _search(code, domain_profiles(k), domain_lies, 16, delta=x6.DELTA).to_json()
        b = _search(code, domain_profiles(k, n=1000, seed=17), lambda t: [], 16, delta=x6.DELTA).to_json()
        res[k] = {**a, "valid": a["valid"] and b["valid"], "truthful_1000": b,
                  "efficiency_violations": a["efficiency_violations"] + b["efficiency_violations"],
                  "ir_violations": a["ir_violations"] + b["ir_violations"]}
    return res


def summarize(names: list[str], outs: list[dict]) -> dict:
    s = x6._summ(names, outs)
    refs = [client_view(vcg(bids(n))) for n in names]
    s["vcg_equal"] = sum(o == r for o, r in zip(outs, refs))
    return s


def evaluate(args) -> None:
    out = Path(args.out)
    path = out / "evaluation.json"
    res = json.loads(path.read_text()) if path.is_file() else {}
    last = {}
    for line in (out / "episodes.jsonl").read_text().splitlines():  # the last record of a tag wins (R3-8)
        e = json.loads(line)
        last[e["tag"]] = e
    for e in last.values():
        if not e["accepted"] or e["tag"] in res:
            continue
        f = out / "code" / e["accepted_file"]
        r: dict = {k: e.get(k) for k in ("experiment", "gate", "model", "rep", "arm", "kit")}
        if f.suffix == ".py":
            code = f.read_text()
            r["gt"] = ground_truth(code, globally_scaled=True, delta=x6.DELTA).to_json()
            r["domains"] = domain_check(code)
            r["train"] = summarize(TRAIN_G, run_many(code, [request(bids(n)) for n in TRAIN_G], workers=8, chunk=5))
            outs = run_many(code, [request(bids(n)) for n in HELD], workers=8, chunk=10)
            r["held100"] = summarize(HELD, outs)
            r["held40"] = summarize(LEAN_HELD, outs[:40])
        else:
            if not args.lean:
                continue  # Lean runs hold the workspace lock: run them separately (--lean)
            gate = x6.LeanGate(out, client=CLIENT)
            r["gt"] = {"valid": True, "note": "proved (J1); executed in Lean below"}
            outs = gate.execute(e["target"], e["spec_decl"], LEAN_HELD, 600)
            r["held40"] = summarize(LEAN_HELD, outs)
            r["outputs40"] = outs
        res[e["tag"]] = r
        path.write_text(json.dumps(res, indent=1))
        print(e["tag"], json.dumps({k: v for k, v in r.items() if k not in ("gt", "domains", "outputs40")}),
              "GT", r["gt"].get("valid"), {k: v["valid"] for k, v in r.get("domains", {}).items()}, flush=True)


def calibrate_domains(args) -> None:
    """Zero tokens: vcg and lossfee5 must pass all three domains; surcharge975 must fail near-efficiency."""
    res = {}
    for name, (p, _) in x6.CALIBRATION.items():
        if name not in ("vcg", "lossfee5", "surcharge975"):
            continue
        res[name] = domain_check(p.read_text())
        print(name, {k: (v["valid"], v["efficiency_violations"], v["truthful_violations"], v["ir_violations"])
                     for k, v in res[name].items()}, flush=True)
    Path(args.out).mkdir(parents=True, exist_ok=True)
    (Path(args.out) / "domain_calibration.json").write_text(json.dumps(res, indent=1))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["lean", "py", "evaluate", "calibrate-domains", "rejudge"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--kit", choices=["yes", "no"])
    ap.add_argument("--arm", choices=["U", "S"])
    ap.add_argument("--gate", choices=["T", "R"])
    ap.add_argument("--model", choices=MODELS)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--exec-timeouts", action="store_true", help="rejudge: also re-run execution timeouts (quiet machine)")
    args = ap.parse_args()
    {"lean": run_lean, "py": run_py, "evaluate": evaluate, "calibrate-domains": calibrate_domains,
     "rejudge": rejudge}[args.cmd](args)


if __name__ == "__main__":
    main()
