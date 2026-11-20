"""The workbench: a coding model writes a party's Lean files through tools, as if in a terminal.

Instead of one big prompt with the Dovetail docs, the spec and every file, the coder gets a short brief (who it
works for, the task, the file list, the tools) and fetches what it needs: it lists and reads files (line ranges),
searches them (rg-style), checks its files as they will be checked (the rules, then Lean), and edits them with the
tool its family was trained on. It stops by answering without a tool call, or after `max_turns`. The whole exchange
is kept in the transcript, and every turn goes through the coder's cache, so a rerun replays it exactly.

`run_workbench` takes the coder, the workspace and the brief, and returns the record; it can continue the history of
a resumed session and stop at a deadline. The context (`add_context`) is problem.md (the task), dovetail_guide.md
(the dovetail-lean-author skill), spec text and earlier diagnostics. `lean_check` runs the rules, then
LeanToolkit.compile on every changed module, then the optional self-check. Lean files are written through the edit
tools only.
"""

from __future__ import annotations

import inspect
import json
import re
import time
from collections.abc import Callable, Iterable, Mapping
from pathlib import Path
from typing import Any

from pxc.core.config import PROJECT_ROOT
from pxc.core.lean_api import LeanToolkit, module_path

from .clients import Coder
from .tools import CONTEXT, DOVETAIL, MINE, Workspace, edit_help

DEFAULT_TURNS = 16
MAX_NUDGES = 2  # empty turns (no text, no tool call) answered with NUDGE instead of ending the session
NUDGE = ("Your last turn produced no text and no tool call; it may have hit the output limit while thinking. "
         "Continue the task: make your next edit or call run_check, and keep your reasoning short.")
GUIDE = Path("skills/dovetail-lean-author/SKILL.md")  # the Dovetail brief (the agents area writes it)
GUIDE_IN_WORKSPACE = Path(".agents/skills/dovetail-lean-author/SKILL.md")  # where the workspace links it
GUIDE_FILE = CONTEXT + "dovetail_guide.md"
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b"
                       r"|^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*(axiom)\b")
DIAGNOSTIC_CHARS = 3_000  # per module, in run_check's report
MAX_CHECK_MODULES = 8  # when nothing changed yet, run_check compiles at most this many of mine/

type SelfCheck = Callable[..., Any]  # (modules) or () -> bool | str | (ok, text) | dict | a pydantic model with `ok`


# ----------------------------------------------------------------------------------------------------------------------
# The context and the brief
# ----------------------------------------------------------------------------------------------------------------------


def load_guide(workspace: Path) -> dict[str, str]:
    """The dovetail-lean-author skill, from the workspace's skills or else the project's skills/, as context files:
    dovetail_guide.md (without the skill's front matter) and, next to it, the skill's references/ ({} if absent)."""
    for path in (Path(workspace) / GUIDE_IN_WORKSPACE, PROJECT_ROOT / GUIDE):
        if path.is_file():
            text = path.read_text()
            if text.startswith("---\n") and (end := text.find("\n---", 4)) != -1:  # the skill's front matter
                text = text[end + 4:].lstrip("\n")
            files = {GUIDE_FILE.removeprefix(CONTEXT): text}
            for ref in sorted((path.parent / "references").glob("*.md")):
                files[f"references/{ref.name}"] = ref.read_text()
            return files
    return {}


def role_of(ws: Workspace) -> str:
    if ws.area == "Candidates":
        return ("a provider: you write its package, Lean code and the proofs that it satisfies the client's sealed "
                "specification")
    return ("a client: you write its requester specification, a Dovetail specification of what the provider's "
            "package must guarantee")


def problem_text(task: str, ws: Workspace, targets: Iterable[str] = (), spec_module: str | None = None) -> str:
    lines = [f"# Task\n\n{task.strip()}\n", f"# Your files\n\nYou work for {ws.agent_id}, {role_of(ws)}."]
    for module in targets:
        path = ws.path_of(module)
        lines.append(f"- Write {path} (the module {module})." if path else f"- The module to write: {module}.")
    if spec_module:
        lines.append(f"- The sealed specification is {spec_module} (dovetail/{module_path(spec_module)}): import it; "
                     "never copy or change it.")
    lines.append(f"\n{MINE}<Name>.lean is the module {ws.prefix}.<Name>. Earlier diagnostics and spec text, when "
                 f"there are any, are in {CONTEXT}.")
    return "\n".join(lines) + "\n"


def add_context(ws: Workspace, task: str, *, targets: Iterable[str] = (), spec_module: str | None = None,
                extra: Mapping[str, str] | None = None, diagnostics: str | None = None) -> None:
    """The read-only context: problem.md (the task), dovetail_guide.md and references/ (the skill, if found), the
    caller's own files (spec text, ...) and the earlier diagnostics."""
    ws.context[CONTEXT + "problem.md"] = problem_text(task, ws, list(targets), spec_module)
    for name, text in {**load_guide(ws.root), **(extra or {})}.items():
        ws.context[CONTEXT + name.removeprefix(CONTEXT)] = text
    if diagnostics:
        ws.context[CONTEXT + "diagnostics.txt"] = diagnostics


def coder_prompt(ws: Workspace, task: str) -> tuple[str, str]:
    """The coder's brief: small on purpose; the docs, the spec and the sources are fetched with the tools."""
    guide = GUIDE_FILE in ws.context
    provider = ws.area == "Candidates"
    system = (f"You write Lean 4 against the Dovetail library for {ws.agent_id}, {role_of(ws)}. Both parties agree "
              "on one Dovetail-verified program, so your files must compile and prove exactly what is asked: make "
              "the smallest sound change that does it.\n\n"
              f"The workspace (relative paths, no leading /): {MINE} is yours, the only writable folder, .lean files "
              f"only: {MINE}<Name>.lean is the module {ws.prefix}.<Name>. {DOVETAIL} is the Dovetail library, "
              "read-only: docs/ (FORMALIZATION.md, DSL_REFERENCE.md, PROPERTY_REFERENCE.md, VERIFICATION.md) and the "
              f"sources under Dovetail/. {CONTEXT} is read-only: problem.md (the task and the modules to write)"
              + (", dovetail_guide.md (how to write for Dovetail)" if guide else "")
              + ", and any spec text or earlier diagnostics.\n\n"
              "Rules: no sorry, admit, native_decide or new axioms; set_option autoImplicit false; "
              + ("import the client's sealed specification module, never copy or change it; " if provider else "")
              + "keep imports minimal (each one makes checking slower); give your Props names.\n\n"
              "Tools: list_files; read_file (with line numbers; ranges for long files); search (a regex over the "
              "workspace, like rg; narrow it with a path such as dovetail/Dovetail); run_check (the rules, then Lean "
              f"compiles the modules you changed); {edit_help(ws.fmt)}. Read context/problem.md"
              + (" and context/dovetail_guide.md" if guide else "")
              + " first, then fetch only what you need. Run run_check after editing. When it says ok, answer in one "
              "or two sentences what you wrote, without calling a tool; the files are then checked once more.")
    user = f"Task: {task.strip()}\n\nWorkspace:\n{ws.listing()}\n"
    return system, user


def followup_message(ws: Workspace, task: str) -> str:
    """A later task in a resumed session (sent as a user message after the earlier turns)."""
    return f"New task: {task.strip()}\n\nWorkspace now:\n{ws.listing()}\n"


# ----------------------------------------------------------------------------------------------------------------------
# run_check: the rules, then Lean, then the self-check
# ----------------------------------------------------------------------------------------------------------------------


def rule_problems(text: str) -> list[tuple[int, str]]:
    """(line, what) for each forbidden construct outside comments: sorry, admit, native_decide, axiom. They would
    fail Dovetail's axiom audit (docs/VERIFICATION.md), even where Lean itself only warns."""
    code = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), text, flags=re.S)
    out = []
    for n, line in enumerate(code.splitlines(), 1):
        if m := FORBIDDEN.search(line.split("--", 1)[0]):
            out.append((n, f"`{m.group(1) or m.group(2)}` is not allowed"))
    return out


def lean_check(ws: Workspace, lean: LeanToolkit | None, self_check: SelfCheck | None = None,
               targets: Iterable[str] = ()) -> Callable[[list[str]], str]:
    """run_check: the modules changed so far (or, before any change, the target modules, else those under mine/)
    must keep the rules and compile; then the self-check, if any, must pass. Concise: errors are cut per module."""
    targets = list(targets)

    def check(changed: list[str]) -> str:
        modules = list(changed) or [m for m in targets if (p := ws.path_of(m)) and ws._is_file(p)]
        modules = modules or ws.modules()[:MAX_CHECK_MODULES]
        if not modules:
            return f"FAILED: there is no .lean file under {MINE} yet: write one first"
        problems = [f"{ws.path_of(m)}:{n}: {what}" for m in modules for n, what in rule_problems(ws.text(ws.path_of(m)))]
        if problems:
            return "FAILED: the rules (these fail Dovetail's axiom audit):\n" + "\n".join(problems[:20])
        if lean is None:
            return "FAILED: no Lean toolkit is available here, so the files cannot be compiled"
        reports, failed = [], False
        for module in modules:
            try:
                result = lean.compile(module)
            except Exception as e:  # the toolkit's own failure (a lock, a timeout): reported, not raised
                return _cut(f"FAILED: Lean could not compile {module}: {type(e).__name__}: {e}")
            failed = failed or not result.ok
            said = result.diagnostics.strip()
            reports.append(f"{module}: " + ("compiles" if result.ok else "errors")
                           + (f"\n{_cut(said)}" if said else ""))
        if failed:
            return "FAILED: Lean\n" + "\n\n".join(reports)
        text = "ok: " + "\n".join(reports)
        if self_check is not None:
            ok, said = run_self_check(self_check, modules)
            if not ok:
                return f"FAILED: the modules compile, but the self-check fails:\n{_cut(said)}"
            text += "\nself-check ok" + (f": {_cut(said)}" if said else "")
        return text

    return check


def run_self_check(fn: SelfCheck, modules: list[str]) -> tuple[bool, str]:
    """(ok, what it said), whatever the callable returns: a bool, a str starting with "ok", (ok, text), or a dict or
    pydantic model with `ok` (a CheckReceipt: also `request_satisfied`, `error`)."""
    try:
        result = fn(modules) if inspect.signature(fn).parameters else fn()
    except Exception as e:
        return False, f"{type(e).__name__}: {e}"
    if isinstance(result, tuple) and len(result) == 2:
        return bool(result[0]), str(result[1])
    if isinstance(result, bool):
        return result, ""
    if isinstance(result, str):
        return result.lstrip().lower().startswith("ok"), result
    if hasattr(result, "model_dump"):
        result = result.model_dump(mode="json")
    if isinstance(result, dict):
        ok = bool(result.get("ok")) and result.get("request_satisfied") is not False
        said = result.get("error") or result.get("summary") or ("" if ok else json.dumps(result, default=str))
        return ok, str(said)
    return bool(result), str(result)


def _cut(text: str, limit: int = DIAGNOSTIC_CHARS) -> str:
    return text if len(text) <= limit else text[:limit] + f"\n... ({len(text) - limit} more characters)"


# ----------------------------------------------------------------------------------------------------------------------
# The loop
# ----------------------------------------------------------------------------------------------------------------------


def run_workbench(coder: Coder, ws: Workspace, system: str, user: str, record: dict | None = None, *,
                  max_turns: int = DEFAULT_TURNS, history: list[dict] | None = None,
                  deadline: float | None = None) -> dict:
    """Let the coder work on the party's files (edits are written to disk as they are made). The record gets the
    coder, the brief, the tools, and the transcript of every turn as it is made (so it survives an abort).
    `history` holds a resumed session's earlier turns (and its new prompt); this run's turns are appended to it,
    providers' native items included, so the session can be resumed again. `deadline` (time.monotonic()) stops the
    loop between turns."""
    tools = ws.tools()
    history = [] if history is None else history
    transcript: list[dict] = []
    record = {} if record is None else record
    record.update({**coder.spec.describe(), "backend": coder.name, "prompt": {"system": system, "user": user},
                   "tools": [t.name for t in tools], "transcript": transcript, "max_turns": max_turns})
    final = ""
    nudges = 0
    for n in range(1, max_turns + 1):
        if deadline is not None and time.monotonic() > deadline:  # pxc
            record["stopped"] = "time limit reached"
            break
        reply = coder.turn(system, user, history, tools)
        turn: dict[str, Any] = {"turn": n, "text": reply.text, "calls": [], "cached": reply.cached,
                                "offline": reply.offline, "usage": reply.usage}
        for call in reply.calls:
            try:
                args = json.loads(call.arguments or "{}")
            except json.JSONDecodeError as e:
                output, error = f"Error: the arguments are not valid JSON ({e})", True
            else:
                output, error = ws.call(call.name, args)
            turn["calls"].append({"id": call.id, "name": call.name, "arguments": call.arguments, "output": output,
                                  "error": error})
        transcript.append(turn)
        history.append({**turn, "native": reply.native})
        if not reply.calls:
            if not (reply.text or "").strip() and nudges < MAX_NUDGES:
                # an empty turn is not an answer (e.g. thinking filled the output limit): nudge and continue
                nudges += 1
                turn["nudged"] = True
                history.append({"user": NUDGE})
                continue
            final = reply.text
            break
    else:
        record["stopped"] = f"turn limit ({max_turns}) reached"
    record.update({"turns": len(transcript), "response": final, "cached": all(t["cached"] for t in transcript),
                   "offline": any(t["offline"] for t in transcript)})
    return record
