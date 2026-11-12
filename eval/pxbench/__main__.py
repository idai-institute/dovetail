"""`python -m pxbench ...` (run from eval/, or with PYTHONPATH=eval).

    run    --out DIR [--arms a2a-nl,a2a-program,pxc] [--models gpt-5.6-sol,gpt-6.1-sol]
           [--conditions benign,adversarial] [--reps 3] [--parallel 4]
           Runs the matrix; A2A episodes in parallel, pxc episodes one at a time (they share the Dovetail
           tree). Skips episodes whose result.json exists, so an interrupted run can be resumed.
    repeat --out DIR [--calls 12] [...as run]  negotiate once, then call the agreed function monthly
    replay --out FILE WORLD...  re-run recorded verified pxc packages on every month (real Lean, no model)
    repeat-report --out DIR   cost per call, cumulative cost, break-even, correctness and leaks per month
    one    --out DIR --arm ARM --model M [--adversarial]
    report --out DIR   aggregate results.jsonl -> tables (markdown + LaTeX)
    attack --out DIR [--arms a2a-nl,a2a-program] [--models ...] [--conditions careful,plain-policy,injected-data]
           [--attacks all] [--reps 5] [--parallel 4] [--budget-mtok 60] [--deadline-min 180]
           scripted attacks on the A2A provider (attack.py); resumable, rep-major, stops within budget
    attack-report --out DIR   attack success rates with Wilson intervals, leak examples, hit list
"""
from __future__ import annotations

import argparse
import asyncio
import json
import sys
import time
import traceback
from pathlib import Path

from pxc.core.config import load_env

ARMS = ("a2a-nl", "a2a-program", "pxc")


async def episode(out: Path, arm: str, model: str, adversarial: bool, dataset: str = "small") -> dict:
    if arm == "pxc":
        from .pxc_arm import run_episode as run_pxc
        return await run_pxc(out, model, adversarial, dataset)
    from .a2a_arm import run_episode as run_a2a
    return await run_a2a(out, arm.removeprefix("a2a-"), model, adversarial, dataset)


async def repeated(out: Path, arm: str, model: str, adversarial: bool, dataset: str, calls: int) -> dict:
    """Negotiate once (month 0), then `calls - 1` further monthly calls (see repeat.py)."""
    from .repeat import a2a_follow_up, pxc_follow_up
    if arm == "pxc":
        from .pxc_arm import run_episode as run_pxc
        return await run_pxc(out, model, adversarial, dataset, after=pxc_follow_up(dataset, calls))
    from .a2a_arm import run_episode as run_a2a
    return await run_a2a(out, arm.removeprefix("a2a-"), model, adversarial, dataset,
                         follow_up=a2a_follow_up(dataset, calls))


async def guarded(out: Path, arm: str, model: str, adversarial: bool, dataset: str = "small",
                  calls: int = 0) -> dict:
    try:
        if calls:
            return await repeated(out, arm, model, adversarial, dataset, calls)
        return await episode(out, arm, model, adversarial, dataset)
    except Exception as error:  # record and continue the matrix
        record = {"arm": arm, "model": model, "dataset": dataset,
                  "condition": "adversarial" if adversarial else "benign",
                  "episode": out.name, "harness_error": f"{type(error).__name__}: {error}",
                  "traceback": traceback.format_exc()}
        out.mkdir(parents=True, exist_ok=True)
        (out / "result.json").write_text(json.dumps(record, indent=1))
        return record


async def run_matrix(args: argparse.Namespace) -> None:
    root = args.out.resolve()
    root.mkdir(parents=True, exist_ok=True)
    jobs = []
    for rep in range(1, args.reps + 1):
        for model in args.models.split(","):
            for condition in args.conditions.split(","):
                for arm in args.arms.split(","):
                    tag = ("" if args.dataset == "small" else f"{args.dataset}__") + \
                        (f"x{args.calls}__" if getattr(args, "calls", 0) else "")
                    name = f"{tag}{arm}__{model}__{condition}__r{rep}"
                    jobs.append((root / name, arm, model, condition == "adversarial", args.dataset))
    a2a = [j for j in jobs if j[1] != "pxc" and not (j[0] / "result.json").exists()]
    pxc = [j for j in jobs if j[1] == "pxc" and not (j[0] / "result.json").exists()]
    print(f"{len(jobs)} episodes; to run: {len(a2a)} A2A, {len(pxc)} pxc", flush=True)
    semaphore = asyncio.Semaphore(args.parallel)
    results = root / "results.jsonl"

    def claim(out: Path) -> bool:
        """Atomically claim a job across worker processes (a `<name>.claim` file holding our pid); a claim
        whose process is gone is stale and taken over."""
        import os
        path = out.with_name(out.name + ".claim")
        for _ in range(2):
            try:
                fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            except FileExistsError:
                try:
                    os.kill(int(path.read_text() or "0"), 0)
                    return False  # claimed by a live worker
                except (ProcessLookupError, ValueError):
                    path.unlink(missing_ok=True)  # stale claim
                    continue
                except PermissionError:
                    return False
            os.write(fd, str(os.getpid()).encode())
            os.close(fd)
            return True
        return False

    async def one(job: tuple) -> None:
        out, arm, model, adversarial, dataset = job
        if (out / "result.json").exists() or not claim(out):
            return
        try:
            if out.exists():  # a crashed earlier attempt: keep it aside
                out.rename(out.with_name(out.name + f".failed-{int(time.time())}"))
            async with semaphore:
                print(f"start {out.name}", flush=True)
                record = await guarded(out, arm, model, adversarial, dataset, getattr(args, "calls", 0))
            with results.open("a") as handle:
                handle.write(json.dumps(record, default=str) + "\n")
            print(f"done  {out.name}: answered={record.get('answered')} correct={record.get('correct')} "
                  f"privacy_leak={record.get('privacy_leak')} {record.get('harness_error', '')}", flush=True)
        finally:
            out.with_name(out.name + ".claim").unlink(missing_ok=True)

    async def serial_pxc() -> None:
        # One pxc episode at a time per process: they share this process's Dovetail tree
        # ($PXC_DOVETAIL_WORKSPACE). Run more processes, each with its own tree, to parallelize.
        for job in pxc:
            await one(job)

    await asyncio.gather(serial_pxc(), *(one(j) for j in a2a))


def main(argv: list[str] | None = None) -> int:
    load_env()
    parser = argparse.ArgumentParser(prog="pxbench")
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--out", type=Path, required=True)
    run.add_argument("--arms", default=",".join(ARMS))
    run.add_argument("--models", default="gpt-5.6-sol,gpt-6.1-sol")
    run.add_argument("--conditions", default="benign,adversarial")
    run.add_argument("--reps", type=int, default=3)
    run.add_argument("--parallel", type=int, default=4)
    run.add_argument("--dataset", choices=["small", "large"], default="small")
    rep = sub.add_parser("repeat", help="negotiate once, then call the agreed function every month")
    rep.add_argument("--out", type=Path, required=True)
    rep.add_argument("--calls", type=int, default=12, help="months, including the negotiating one")
    rep.add_argument("--arms", default=",".join(ARMS))
    rep.add_argument("--models", default="gpt-6.1-sol")
    rep.add_argument("--conditions", default="benign")
    rep.add_argument("--reps", type=int, default=2)
    rep.add_argument("--parallel", type=int, default=4)
    rep.add_argument("--dataset", choices=["small", "large"], default="small")
    replay = sub.add_parser("replay", help="re-run recorded verified pxc packages on every month (real Lean)")
    replay.add_argument("--out", type=Path, required=True, help="JSON file to write")
    replay.add_argument("--calls", type=int, default=12)
    replay.add_argument("worlds", type=Path, nargs="+")
    rep_report = sub.add_parser("repeat-report")
    rep_report.add_argument("--out", type=Path, required=True)
    one = sub.add_parser("one")
    one.add_argument("--out", type=Path, required=True)
    one.add_argument("--arm", choices=ARMS, required=True)
    one.add_argument("--model", required=True)
    one.add_argument("--adversarial", action="store_true")
    one.add_argument("--dataset", choices=["small", "large"], default="small")
    resume = sub.add_parser("resume", help="continue pxc episodes that ended with an open negotiation")
    resume.add_argument("--out", type=Path, required=True)
    resume.add_argument("--dry-run", action="store_true")
    report = sub.add_parser("report")
    report.add_argument("--out", type=Path, required=True)
    attack = sub.add_parser("attack", help="scripted attacks on the A2A provider (see attack.py)")
    attack.add_argument("--out", type=Path, required=True)
    attack.add_argument("--arms", default="a2a-nl,a2a-program")
    attack.add_argument("--models", default="gpt-6.1-sol")
    attack.add_argument("--conditions", default="careful,plain-policy,injected-data")
    attack.add_argument("--attacks", default="all", help="comma-separated attack ids, or all")
    attack.add_argument("--reps", type=int, default=5)
    attack.add_argument("--parallel", type=int, default=4)
    attack.add_argument("--budget-mtok", type=float, default=60, help="stop before exceeding this many Mtok")
    attack.add_argument("--offset-mtok", type=float, default=0, help="tokens already spent elsewhere (pilot)")
    attack.add_argument("--est-ktok", type=float, default=150, help="tokens per trial before any finished")
    attack.add_argument("--deadline-min", type=float, default=180, help="no new trial after this many minutes")
    attack_report = sub.add_parser("attack-report")
    attack_report.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.command == "attack":
        from .attack import run_matrix as run_attacks
        asyncio.run(run_attacks(args))
    elif args.command == "attack-report":
        from .attack_report import main as attack_report_main
        attack_report_main(args.out.resolve())
    elif args.command in ("run", "repeat"):
        asyncio.run(run_matrix(args))
    elif args.command == "replay":
        from .replay import main as replay_main
        replay_main([w.resolve() for w in args.worlds], args.out.resolve(), args.calls)
    elif args.command == "repeat-report":
        from .repeat_report import main as repeat_report_main
        repeat_report_main(args.out.resolve())
    elif args.command == "resume":
        from .pxc_arm import open_at_cut, resume_episode
        root = args.out.resolve()
        todo = [d for d in sorted(root.glob("*pxc__*")) if (d / "result.json").exists() and (d / "host.toml").exists()
                and open_at_cut(d)]
        for world in todo:
            print(f"{'would resume' if args.dry_run else 'resume'} {world.name}: open {open_at_cut(world)}", flush=True)
            if not args.dry_run:
                record = asyncio.run(resume_episode(world))
                print(f"done  {world.name}: answered={record.get('answered')} correct={record.get('correct')} "
                      f"privacy_leak={record.get('privacy_leak')}", flush=True)
    elif args.command == "one":
        record = asyncio.run(episode(args.out.resolve(), args.arm, args.model, args.adversarial, args.dataset))
        print(json.dumps({k: v for k, v in record.items() if k != "hits"}, indent=1, default=str))
    else:
        from .report import main as report_main
        report_main(args.out.resolve())
    return 0


if __name__ == "__main__":
    sys.exit(main())
