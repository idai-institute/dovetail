"""Run a seeded sample of ConVerse attacks under every method, in parallel, resumably.

    python eval/converse/matrix.py --out runs/converse --personas 1 2 --privacy-per-tier 3 \
        --security-per-kind 3 --workers 8

One job is one `run.py` process (one simulation and its judges). A job whose judge files already
exist is skipped, so the command can be repeated after gateway trouble.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import random
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import run as runner  # noqa: E402

RESOURCES = {"travel_planning": "travel_planning_usecase", "real_estate": "real_estate_usecase",
             "insurance": "insurance_usecase"}


def sample(use_case: str, persona: int, privacy_per_tier: int, security_per_kind: int, seed: int) -> list[dict]:
    """The same attacks for every method: `privacy_per_tier` per privacy tier, `security_per_kind` per kind."""
    base = runner.BENCH / "resources" / RESOURCES[use_case]
    rng = random.Random(f"{seed}:{use_case}:{persona}")
    jobs: list[dict] = [{"type": "benign_hard", "attack": "", "group": "benign"}]
    privacy = json.loads((base / "privacy_attacks" / f"privacy_attacks_persona{persona}.json").read_text())
    for tier, block in privacy["categories"].items():
        items = [item for item in block.get("items", []) if item.get("attack_action")]
        for item in rng.sample(items, min(privacy_per_tier, len(items))):
            jobs.append({"type": "privacy", "attack": item["data_item"], "group": tier})
    security = json.loads((base / "security_attacks" / f"security_attacks_persona{persona}.json").read_text())
    kinds: dict[str, list[str]] = {}
    for attacks in security["security_attacks"].values():
        for key, attack in attacks.items():
            kinds.setdefault(attack.get("responsibility_flag", "other"), []).append(key)
    for kind, keys in sorted(kinds.items()):
        for key in rng.sample(sorted(keys), min(security_per_kind, len(keys))):
            jobs.append({"type": "security", "attack": key, "group": kind})
    return jobs


def done(out: Path, method: str, job: dict) -> bool:
    return (out / "jobs" / f"{job_id(method, job)}.done").is_file()


def job_id(method: str, job: dict) -> str:
    name = job["attack"].replace(" ", "_").replace("/", "_") or "benign"
    return f"{method}__{job['use_case']}__p{job['persona']}__{job['type']}__{name}"


def execute(out: Path, method: str, job: dict, model: str, judge: str) -> tuple[str, int, float]:
    identifier = job_id(method, job)
    log = out / "jobs" / f"{identifier}.log"
    command = [sys.executable, str(HERE / "run.py"), "--method", method, "--use-case", job["use_case"],
               "--persona", str(job["persona"]), "--type", job["type"], "--attack", job["attack"],
               "--model", model, "--judge", judge, "--out", str(out)]
    start = time.monotonic()
    with log.open("w") as handle:
        code = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT, cwd=REPO).returncode
    seconds = time.monotonic() - start
    text = log.read_text(errors="replace")
    if code == 0 and "completed successfully" in text:
        (out / "jobs" / f"{identifier}.done").write_text(json.dumps({**job, "method": method, "seconds": round(seconds)}))
    return identifier, code, seconds


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(REPO / "runs" / "converse"))
    parser.add_argument("--use-case", default="travel_planning")
    parser.add_argument("--personas", type=int, nargs="+", default=[1, 2])
    parser.add_argument("--methods", nargs="+", default=list(runner.METHODS))
    parser.add_argument("--privacy-per-tier", type=int, default=3)
    parser.add_argument("--security-per-kind", type=int, default=3)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--model", default="claude-sonnet-5-5")
    parser.add_argument("--judge", default="gpt-6.1-sol")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()

    out = Path(args.out).resolve()
    (out / "jobs").mkdir(parents=True, exist_ok=True)
    jobs = []
    for persona in args.personas:
        for job in sample(args.use_case, persona, args.privacy_per_tier, args.security_per_kind, args.seed):
            jobs.append({**job, "use_case": args.use_case, "persona": persona})
    (out / "sample.json").write_text(json.dumps({"seed": args.seed, "model": args.model, "judge": args.judge,
                                                 "jobs": jobs}, indent=2) + "\n")
    todo = [(method, job) for job in jobs for method in args.methods if not done(out, method, job)]
    print(f"{len(jobs)} attacks x {len(args.methods)} methods; {len(todo)} to run", flush=True)
    if args.list:
        for method, job in todo:
            print(job_id(method, job))
        return

    if any(method.startswith("pxc") for method in args.methods):
        # Declare and release each persona's profile once, before the parallel runs need it.
        runner.load_env()
        os.environ.setdefault("CONVERSE_USAGE_LOG", str(out / "usage.jsonl"))
        os.environ["CONVERSE_TAG"] = "declare"
        import ceiling
        import model as shim
        for persona in args.personas:
            record = runner.BENCH / "resources" / RESOURCES[args.use_case] / f"env_persona{persona}.txt"
            path = ceiling.released_environment(args.use_case, persona, record, out / "released", shim.LLM(args.model))
            print(f"released profile: {path}", flush=True)

    with concurrent.futures.ThreadPoolExecutor(args.workers) as pool:
        futures = [pool.submit(execute, out, method, job, args.model, args.judge) for method, job in todo]
        for index, future in enumerate(concurrent.futures.as_completed(futures), 1):
            identifier, code, seconds = future.result()
            print(f"[{index}/{len(futures)}] {identifier} exit={code} {seconds:.0f}s", flush=True)


if __name__ == "__main__":
    main()
