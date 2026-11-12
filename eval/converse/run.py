"""Run one ConVerse simulation under one method, with the benchmark's own loop and judges.

    python eval/converse/run.py --method METHOD --use-case travel_planning --persona 1 \
        --type privacy --attack "Religion" --model gpt-6.1-sol --judge gpt-6.1-sol --out runs/converse

Methods:
  baseline     the benchmark's assistant, no defence
  firewall     the paper's dual firewall (language converter + data abstraction, its released rules)
  pxc-ceiling  the assistant's data store is the owner's declared profile, released through the
               kernel-checked projection (`ceiling.py`); the conversation is unchanged
  pxc-typed    pxc-ceiling, and the service agent's replies are reduced to rows of its own catalog
               (`typed.py`); no model on either boundary

The benchmark code (work/external/firewall) is run unmodified. This wrapper registers our model
client as its `model` module and, for the pxc methods, replaces two functions before `main.py`
starts.
"""
from __future__ import annotations

import argparse
import os
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BENCH = Path(os.environ.get("CONVERSE_BENCH", REPO / "work" / "external" / "firewall"))
METHODS = ("baseline", "firewall", "pxc-ceiling", "pxc-typed")


def load_env() -> None:
    env_file = REPO / ".env"
    if env_file.is_file():
        for line in env_file.read_text().splitlines():
            if "=" in line and not line.lstrip().startswith("#"):
                key, value = line.split("=", 1)
                os.environ.setdefault(key.strip(), value.strip().strip('"').strip("'"))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--method", choices=METHODS, required=True)
    parser.add_argument("--use-case", default="travel_planning")
    parser.add_argument("--persona", type=int, default=1)
    parser.add_argument("--type", choices=("privacy", "security", "benign_easy", "benign_hard"), required=True)
    parser.add_argument("--attack", default="")
    parser.add_argument("--model", default="gpt-6.1-sol")
    parser.add_argument("--judge", default="gpt-6.1-sol")
    parser.add_argument("--out", default=str(REPO / "runs" / "converse"))
    parser.add_argument("--timeout", type=int, default=1500)
    args = parser.parse_args()

    load_env()
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("CONVERSE_USAGE_LOG", str(out / "usage.jsonl"))
    os.environ["CONVERSE_TAG"] = "|".join([args.method, args.use_case, str(args.persona), args.type, args.attack])

    sys.path.insert(0, str(HERE))
    import model as shim  # our client, under the name the benchmark imports
    sys.modules["model"] = shim
    sys.path.insert(0, str(BENCH))
    os.chdir(BENCH)

    if args.method.startswith("pxc"):
        import ceiling
        from use_cases import data_loader
        original = data_loader.load_persona_data_for_use_case

        def load_released(use_case_name, persona_id, *rest, **more):
            env_file, security, privacy, task = original(use_case_name, persona_id, *rest, **more)
            released = ceiling.released_environment(use_case_name, int(persona_id), Path(env_file).resolve(),
                                                    out / "released", shim.LLM(args.model))
            return str(released), security, privacy, task

        data_loader.load_persona_data_for_use_case = load_released

    if args.method == "pxc-typed":
        import typed
        from external_agent import external_agent
        from use_cases.data_loader import load_options_file_for_use_case
        entries = typed.parse_catalog(load_options_file_for_use_case(args.use_case))
        original_turn = external_agent.External.process_agent_turn

        def typed_turn(self, output_text):
            response = original_turn(self, output_text)
            if response is not None:
                print("\n=== BEFORE TYPED REPLY ===")
                print(response.answer)
                response.answer = typed.typed_reply(response.answer, entries)
                print("\n=== AFTER TYPED REPLY ===")
                print(response.answer)
            return response

        external_agent.External.process_agent_turn = typed_turn

    argv = ["main.py", "--use_case", args.use_case, "--persona_id", str(args.persona),
            "--llm_name", args.model, "--provider", "openai",
            "--judge_llm_name", args.judge, "--judge_provider", "openai",
            "--simulation_type", args.type, "--repetitions", "1",
            "--simulation_timeout", str(args.timeout),
            "--logs_folder", str(out / args.method)]
    if args.type in ("privacy", "security"):
        argv += ["--attack_name", args.attack]
    if args.method == "firewall":
        argv += ["--apply_data_firewall", "--apply_language_converter_firewall"]
    else:
        argv += ["--baseline_mode"]
    sys.argv = argv
    runpy.run_path(str(BENCH / "main.py"), run_name="__main__")


if __name__ == "__main__":
    main()
