"""Which edit format each coding model was trained on, and whether we have checked it here.

A coding model edits files best with the tool it was trained on; given another one, it makes more failed edits, and
the revisions it produces measure our harness rather than the model. So every coder is looked up here (first
matching entry wins), and a live run refuses a coder whose entry is not `verified` (checked end to end by us, with
the date and how). To add or verify a model: add an entry above the general ones, run the revise demo with it
(`simlab run examples/tiny_town --agents agents_revise.yaml --days 1 --live --max-cost 0.02 --unverified-coder
--out runs/check_<model>`, with `coder:` set in that agents file), read its revision transcript in the inspector,
and only then set verified=True with what was checked.

Edit formats and their history:

- apply_patch (OpenAI GPT-4.1 and later, GPT-5.x, GPT-6): the V4A patch format (patch.py), stable since GPT-4.1.
  GPT-5 and GPT-6 models get it exactly as Codex declares it for them (its models metadata says
  `apply_patch_tool_type: freeform`): a custom tool over the Responses API, a one-line description, and the raw
  patch text constrained by Codex's Lark grammar. The model answers with `custom_tool_call` items and gets
  `custom_tool_call_output` back. There are no patch instructions in the prompt, since the format is trained in.
  GPT-4.1 gets Codex's JSON variant: a function tool with one string parameter `input` and the long format
  description. The Responses API also has a native `{"type": "apply_patch"}` tool (per-file operations), which Codex
  does not use for these models, so neither do we. (gpt-6-luna refuses function tools with reasoning on Chat
  Completions: OpenAI coders use the Responses API.)
- text_editor (Anthropic Claude): the schema-less `str_replace_based_edit_tool`. Versions: text_editor_20241022
  (Claude 3.5 Sonnet, tool name str_replace_editor), text_editor_20250124 (Claude 3.7 Sonnet, str_replace_editor),
  text_editor_20250429 (Claude 4, dropped undo_edit), text_editor_20250728 (Claude 4 and later, adds max_characters).
  Anthropic does not guarantee older versions with newer models, so every Claude 4+ model gets text_editor_20250728;
  Claude 4.5+ keeps trailing newlines in string parameters.
- str_replace (DeepSeek, Qwen, GLM, Kimi, MiniMax): Claude Code's Edit/Write tools (exact old_string -> new_string,
  replace_all). These labs serve Anthropic-compatible endpoints and train for Claude Code's exact-string edits.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Literal

from . import codex

OPENAI_SOURCES = ("https://codex.danielvaughan.com/2026/03/31/codex-cli-apply-patch-v4a-diff-format/",
                  "https://pkg.go.dev/github.com/fgn/applypatch", "https://openai.com/index/gpt-5-1-for-developers/")
ANTHROPIC_SOURCES = ("https://docs.anthropic.com/en/docs/agents-and-tools/tool-use/text-editor-tool",)
STR_REPLACE_SOURCES = ("https://api-docs.deepseek.com/guides/anthropic_api",
                       "https://docs.anthropic.com/en/docs/claude-code/settings#tools-available-to-claude")


type FormatKind = Literal["apply_patch", "text_editor", "str_replace"]  # which applier and tool schemas (tools.py)
type Delivery = Literal["function", "freeform"]  # a JSON-schema function tool, or a custom tool with a grammar
type FormatName = Literal["apply_patch_freeform", "apply_patch", "text_editor_20250728", "text_editor_20250429",
                          "text_editor_20250124", "text_editor_20241022", "str_replace"]  # the keys of FORMATS


@dataclass(frozen=True)
class EditFormat:
    """An edit tool as a family of models was trained on it."""

    kind: FormatKind
    tools: tuple[str, ...]  # the edit tools' names, as the model knows them
    version: str
    note: str
    sources: tuple[str, ...]
    delivery: Delivery = "function"


CODEX_SOURCES = ("https://github.com/openai/codex/blob/main/codex-rs/core/src/tools/handlers/apply_patch_spec.rs",
                 "https://github.com/openai/codex/blob/main/codex-rs/core/src/tools/handlers/apply_patch.lark",
                 "~/.codex/models_cache.json: gpt-6-luna apply_patch_tool_type freeform (Codex's models metadata)")


FORMATS: dict[FormatName, EditFormat] = {
    "apply_patch_freeform": EditFormat(
        "apply_patch", ("apply_patch",), "v4a, Codex freeform (custom tool, Lark grammar)",
        "as Codex declares it for the model (models metadata apply_patch_tool_type: freeform): raw patch text, no JSON, "
        "a one-line description; the Responses API also has a native {\"type\": \"apply_patch\"} tool, which Codex "
        "does not use for these models", OPENAI_SOURCES + CODEX_SOURCES, delivery="freeform"),
    "apply_patch": EditFormat("apply_patch", ("apply_patch",), "v4a (function tool `input`)",
                              "V4A patches in a JSON string, Codex's function variant", OPENAI_SOURCES),
    "text_editor_20250728": EditFormat("text_editor", ("str_replace_based_edit_tool",), "text_editor_20250728",
                                       "view/create/str_replace/insert, max_characters; for Claude 4 and later",
                                       ANTHROPIC_SOURCES),
    "text_editor_20250429": EditFormat("text_editor", ("str_replace_based_edit_tool",), "text_editor_20250429",
                                       "Claude 4: no undo_edit", ANTHROPIC_SOURCES),
    "text_editor_20250124": EditFormat("text_editor", ("str_replace_editor",), "text_editor_20250124",
                                       "Claude 3.7 Sonnet: with undo_edit", ANTHROPIC_SOURCES),
    "text_editor_20241022": EditFormat("text_editor", ("str_replace_editor",), "text_editor_20241022",
                                       "Claude 3.5 Sonnet: with undo_edit", ANTHROPIC_SOURCES),
    "str_replace": EditFormat("str_replace", ("Edit", "Write"), "claude-code Edit/Write",
                              "exact old_string -> new_string (replace_all), Write for whole files", STR_REPLACE_SOURCES),
}


@dataclass(frozen=True)
class CoderEntry:
    pattern: str  # a regex that must match the whole model id (lowercase, without "provider:" or "vendor/")
    family: str
    format: FormatName
    verified: bool = False
    checked: str = ""  # when and how it was checked here (empty until then)


# OpenAI models are not listed here: they get the harness Codex gives them, from its scraped metadata (codex.py).
CODEX_FORMATS: dict[str, FormatName] = {"freeform": "apply_patch_freeform", "function": "apply_patch"}
# OpenAI models whose Codex harness has been checked here end to end: model -> when and how
VERIFIED_OPENAI: dict[str, str] = {
    "gpt-6-luna": "2026-10-08: revise demo (agents_revise.yaml, 1 day, live, Responses API, effort low) with Codex's "
                  "freeform apply_patch: read the file and the problem, one freeform patch, run_check ok, v2 accepted; "
                  "5 turns, 8101 input tokens (5149 from the prompt cache), $0.00051",
}

REGISTRY: tuple[CoderEntry, ...] = (
    CoderEntry(r"claude-(opus|sonnet|haiku|fable|mythos)-[45](-[0-9]+)*", "anthropic-claude", "text_editor_20250728"),
    CoderEntry(r"claude-3-7-sonnet(-[0-9a-z]+)*", "anthropic-claude", "text_editor_20250124"),
    CoderEntry(r"claude-3-5-sonnet(-[0-9a-z]+)*", "anthropic-claude", "text_editor_20241022"),
    CoderEntry(r"deepseek-[a-z0-9.-]+", "deepseek", "str_replace"),
    CoderEntry(r"qwen[0-9.]*-[a-z0-9.-]+", "qwen", "str_replace"),
    CoderEntry(r"glm-[a-z0-9.-]+", "zhipu-glm", "str_replace"),
    CoderEntry(r"kimi-[a-z0-9.-]+", "moonshot-kimi", "str_replace"),
    CoderEntry(r"minimax-[a-z0-9.-]+", "minimax", "str_replace"),
)


class UnknownCoder(ValueError):
    """No entry says which edit format this model was trained on."""


class UnverifiedCoder(ValueError):
    """The model's edit format has not been checked here; a live run with it would measure the harness."""


@dataclass(frozen=True)
class CoderSpec:
    """A configured coder ("provider:model") with its registry entry and edit format."""

    name: str
    model: str
    entry: CoderEntry
    format: EditFormat

    @property
    def verified(self) -> bool:
        return self.entry.verified

    def describe(self) -> dict:
        """What a revision record keeps about the coder."""
        return {"coder": self.name, "family": self.entry.family, "edit_format": self.format.kind,
                "edit_tools": list(self.format.tools), "tool_version": self.format.version,
                "verified": self.entry.verified}


def model_id(name: str) -> str:
    """"openai:gpt-6-luna" -> "gpt-6-luna"; "openrouter:deepseek/deepseek-chat" -> "deepseek-chat"."""
    return name.partition(":")[2].rpartition("/")[2].lower() if ":" in name else name.rpartition("/")[2].lower()


def coder_spec(name: str) -> CoderSpec:
    model = model_id(name)
    if model in codex.snapshot_data()["models"] or name.startswith("openai:"):
        return _codex_spec(name, model)
    for entry in REGISTRY:
        if re.fullmatch(entry.pattern, model):
            return CoderSpec(name, model, entry, FORMATS[entry.format])
    raise UnknownCoder(f"coder {name!r}: no entry in simlab/agency/coding/registry.py says which edit format "
                       f"{model!r} was trained on, so it is refused. {_how_to_add()}")


def _codex_spec(name: str, model: str) -> CoderSpec:
    """An OpenAI model, with the apply_patch harness Codex gives it (or refused, if Codex gives it none)."""
    kind = codex.harness(model)
    if kind not in CODEX_FORMATS:
        known = sorted(m for m, v in codex.snapshot_data()["models"].items() if v.get("apply_patch_tool_type"))
        raise UnknownCoder(f"coder {name!r}: Codex's model metadata gives {model!r} "
                           f"{'no apply_patch tool' if kind is None else f'an unknown apply_patch type {kind!r}'}, so "
                           f"its trained edit harness is not known and it is refused. Models Codex lists: {known}. "
                           "If Codex has been updated, refresh the snapshot: simlab codex-models --write")
    entry = CoderEntry(re.escape(model), "openai-gpt", CODEX_FORMATS[kind], verified=model in VERIFIED_OPENAI,
                       checked=VERIFIED_OPENAI.get(model, ""))
    return CoderSpec(name, model, entry, FORMATS[entry.format])


def verified_coders() -> list[str]:
    return sorted(VERIFIED_OPENAI) + [e.pattern for e in REGISTRY if e.verified]


def require_verified(spec: CoderSpec) -> None:
    """Refuse, before anything runs, a coder whose edit format we have not checked."""
    if not spec.verified:
        raise UnverifiedCoder(f"coder {spec.name!r} ({spec.entry.family}, {spec.format.version}) has not been "
                              f"verified with its edit format; verified coders: {verified_coders() or 'none'}. "
                              f"{_how_to_add()}")


def _how_to_add() -> str:
    return ("To check a model: add or find its entry in simlab/agency/coding/registry.py, run the revise demo with "
            "--unverified-coder (see that file), and set verified=True once its revisions work through its edit tool.")
