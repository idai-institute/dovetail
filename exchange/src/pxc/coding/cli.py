"""`pxc coder ...`: look at the workbench coder without calling any model.

    pxc coder prompt --model openai:gpt-6-luna --workspace state/bob/workspace [--task TEXT] [--target MODULE]
    pxc coder models
    pxc coder codex-models [--write] [--source CODEX_RS]
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import codex
from .clients import DEFAULT_CODER, PROVIDERS, _responses_tool
from .registry import FORMATS, REGISTRY, VERIFIED_OPENAI, UnknownCoder, coder_spec
from .tools import Workspace, WorkspaceError
from .workbench import add_context, coder_prompt


def register(subparsers: argparse._SubParsersAction) -> None:
    parser = subparsers.add_parser("coder", help="the workbench coder: its prompt and its models")
    sub = parser.add_subparsers(dest="coder_command", required=True)

    p = sub.add_parser("prompt", help="print the coder's exact brief and tools for a workspace (no API call)")
    p.add_argument("--model", default=DEFAULT_CODER, help=f"provider:model (default {DEFAULT_CODER})")
    p.add_argument("--workspace", required=True, type=Path, help="an agent workspace (with mine/ and dovetail/)")
    p.add_argument("--task", default="(the task the negotiator delegates)", help="the task, as the backend gets it")
    p.add_argument("--target", help="the module to write, e.g. Dovetail.Exchange.Candidates.bob.N0123456789abR1")
    p.add_argument("--spec-module", help="the sealed spec module the package imports")
    p.add_argument("--json", action="store_true", help="also print the tools as declared to the provider")
    p.set_defaults(func=cmd_prompt)

    p = sub.add_parser("models", help="the edit format each coding model gets, and which are verified")
    p.set_defaults(func=cmd_models)

    p = sub.add_parser("codex-models", help="scrape the installed Codex's model metadata (the codex_models.json snapshot)")
    p.add_argument("--write", action="store_true", help="overwrite the snapshot instead of only summarizing it")
    p.add_argument("--source", type=Path, help="a Codex checkout's codex-rs/ (default: the npm-installed Codex)")
    p.set_defaults(func=cmd_codex_models)


def cmd_prompt(args: argparse.Namespace) -> int:
    """Print the exact brief and tools the coder would get, without calling anyone."""
    try:
        spec = coder_spec(args.model)
        ws = Workspace(args.workspace, spec.format, lambda modules: "")
    except (UnknownCoder, WorkspaceError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    add_context(ws, args.task, targets=[args.target] if args.target else [], spec_module=args.spec_module)
    system, user = coder_prompt(ws, args.task)
    print(f"===== system ({len(system)} chars) =====\n{system}\n\n===== user ({len(user)} chars) =====\n{user}")
    tools = ws.tools()
    print(f"\n===== tools ({args.model}: {spec.entry.family}, {spec.format.version}; "
          f"{'verified' if spec.verified else 'NOT verified: refused unless options.allow_unverified'}) =====")
    for t in tools:
        print(f"- {t.name}: {t.description.splitlines()[0]}")
    if args.json:
        provider = PROVIDERS.get(args.model.partition(":")[0])
        api = provider.api if provider else "chat"
        freeform = spec.format.delivery == "freeform"
        declared = [_responses_tool(t, freeform and t.freeform is not None) if api == "responses"
                    else t.anthropic() if api == "anthropic" else t.openai() for t in tools]
        print(f"\n===== tools as declared ({api}) =====\n{json.dumps(declared, indent=1, ensure_ascii=False)}")
    return 0


def cmd_models(args: argparse.Namespace) -> int:
    """The registry: OpenAI models as Codex lists them, then the other families' patterns, with how each verified
    one was checked."""
    rows = [("model", "family", "edit tools", "format", "verified")]
    for model, meta in codex.snapshot_data()["models"].items():
        if meta.get("apply_patch_tool_type"):
            spec = coder_spec(f"openai:{model}")
            rows.append((f"openai:{model}", spec.entry.family, ", ".join(spec.format.tools), spec.format.version,
                         "yes" if spec.verified else "no"))
    for entry in REGISTRY:
        fmt = FORMATS[entry.format]
        rows.append((entry.pattern, entry.family, ", ".join(fmt.tools), fmt.version, "yes" if entry.verified else "no"))
    widths = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
    for row in rows:
        print("  ".join(c.ljust(w) for c, w in zip(row, widths)).rstrip())
    checked = list(VERIFIED_OPENAI.items()) + [(e.pattern, e.checked) for e in REGISTRY if e.verified]
    print("\nVerified (checked end to end):" if checked else "\nNo coder is verified.")
    for model, how in checked:
        print(f"- {model}: {how}")
    print("Others are refused unless the backend has options.allow_unverified = true.")
    return 0


def cmd_codex_models(args: argparse.Namespace) -> int:
    """Scrape the installed Codex and print what changed against the snapshot; with --write, replace the snapshot."""
    try:
        fresh = codex.scrape(args.source, previous=codex.snapshot_data())
    except (FileNotFoundError, ValueError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    old = codex.snapshot_data()["models"]
    new = fresh["models"]
    for model in sorted(old.keys() | new.keys()):
        if old.get(model, {}).get("apply_patch_tool_type") != new.get(model, {}).get("apply_patch_tool_type"):
            print(f"{model}: {old.get(model, {}).get('apply_patch_tool_type')} -> "
                  f"{new.get(model, {}).get('apply_patch_tool_type')}")
    kept = fresh["sources"]["kept_from_earlier_snapshot"]
    print(f"{len(new) - len(kept)} models scraped ({fresh['sources']['codex_rs']})"
          + (f", {len(kept)} kept from the earlier snapshot: {', '.join(kept)}" if kept else ""))
    if args.write:
        codex.write(fresh)
        print(f"wrote {codex.SNAPSHOT}")
    return 0
