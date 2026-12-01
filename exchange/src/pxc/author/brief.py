"""What the coding model is told: one brief to agree a statement with the requester, one to prove it."""
from __future__ import annotations

from pxc.coding.tools import CONTEXT, MINE, Workspace, edit_help

from .session import Session

FILE = MINE + "Main.lean"

RULES = ("Module rules (the library refuses anything else): everything inside `namespace {ns}` ... `end {ns}`; "
         "imports only Dovetail.* (never Dovetail.Exchange.*) or Mathlib.*, as few as possible; never sorry, admit, "
         "native_decide, axiom, set_option, #eval, run_cmd, macro, syntax, elab, initialize, unsafe, "
         "implemented_by, extern or `import Lean`.")


def _tools(ws: Workspace) -> str:
    return ("Tools: list_files; read_file (with line numbers; ranges for long files); search (a regex over the "
            "workspace, like rg; narrow it with a path such as dovetail/Dovetail); run_check (the library's rules, "
            f"then Lean against the current library); {edit_help(ws.fmt)}. The Dovetail library is read-only under "
            f"dovetail/ (docs/ and Dovetail/); {CONTEXT} holds the request, the conversation and, if present, "
            "dovetail_guide.md.")


def draft_prompt(session: Session, ws: Workspace) -> tuple[str, str]:
    system = (
        "You author entries for a shared, machine-checked Lean 4 library built on Dovetail. A requester describes "
        "in English something they want stated and proved. This stage only agrees WHAT will be proved: you write "
        "the statement, never its proof.\n\n"
        f"Write {FILE}: the definitions the statement needs (structures, functions, small models) and "
        f"`def {session.statement} : Prop := ...`, the exact claim. Model the request faithfully and simply; make "
        "every assumption explicit in the Lean, not hidden in names. Do not prove anything and do not write "
        "`theorem holds`.\n\n"
        + RULES.format(ns=session.namespace) + "\n\n" + _tools(ws) + "\n\n"
        "First decide whether the request pins down the claim. If it leaves open a choice that changes what would "
        "be proved (what is modelled, which quantities, bounds, who may act, what happens on failure or over "
        "time), do not write the file yet: ask the requester the few specific questions that settle it, each "
        "with the options you see and the one you would pick, and stop there, without calling a tool. They "
        "answer, and you continue. Otherwise write the statement, run run_check after editing and, when it says "
        "ok, answer in plain English without calling a tool: what the statement says, every modelling choice or "
        "assumption they should confirm, and any question still open. Keep it short; never guess silently.")
    user = (f"Library entry `{session.entry_id}`: {session.title}\n\nRequest from {session.requester}:\n"
            f"{session.english.strip()}\n\nWorkspace:\n{ws.listing()}\n")
    return system, user


def reply_prompt(text: str, ws: Workspace) -> str:
    return (f"The requester answers:\n{text.strip()}\n\nWrite or revise {FILE} as far as the answers settle the claim, "
            "run run_check, then answer them. If something that changes the claim is still unclear, ask about it "
            f"instead of guessing. Workspace now:\n{ws.listing()}\n")


def implement_prompt(session: Session, ws: Workspace) -> tuple[str, str]:
    system = (
        "You prove entries for a shared, machine-checked Lean 4 library built on Dovetail. The requester has "
        f"agreed to the statement in {FILE}. Keep every line of it exactly as it is. Add, just before the final "
        f"`end {session.namespace}`, whatever definitions and lemmas you need and then\n\n"
        f"  theorem holds : {session.statement} := ...\n\n"
        "The library re-checks the module and accepts only the standard axioms (propext, Classical.choice, "
        "Quot.sound).\n\n" + RULES.format(ns=session.namespace) + "\n\n" + _tools(ws) + "\n\n"
        "Run run_check after editing. When it says ok, answer in one or two sentences how the proof goes, without "
        "calling a tool.")
    user = (f"Prove `{session.namespace}.{session.statement}` for library entry `{session.entry_id}` "
            f"({session.title}).\n\nWorkspace:\n{ws.listing()}\n")
    return system, user


def conversation(session: Session) -> str:
    lines = [f"# {session.title}\n", session.english.strip(), ""]
    lines += [f"## {m.role} ({m.at.isoformat(timespec='seconds')})\n\n{m.text.strip()}\n" for m in session.messages]
    return "\n".join(lines)
