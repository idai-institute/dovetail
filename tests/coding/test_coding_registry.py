"""Each coding model gets the edit format its family was trained on, and an unverified or unknown coder is refused
before anything runs (ported from the thesis's lab/tests/test_coding_workbench.py, registry section; the refusal is
now the workbench backend's)."""

import pytest

from pxc.coding import registry
from pxc.coding.backend import WorkbenchBackend
from pxc.coding.clients import check_coder, make_coder
from pxc.coding.registry import UnknownCoder, UnverifiedCoder, coder_spec
from pxc.coding.support import CostTracker
from pxc.coding.tools import edit_tools
from pxc.core.backend import make_backend, registered_backends
from pxc.core.config import BackendConfig


@pytest.mark.parametrize("name, family, tools, version", [  # one row per distinct edit format
    ("openai:gpt-6-luna", "openai-gpt", ("apply_patch",), "v4a, Codex freeform (custom tool, Lark grammar)"),
    ("anthropic:claude-opus-5-5", "anthropic-claude", ("str_replace_based_edit_tool",), "text_editor_20250728"),
    ("anthropic:claude-3-7-sonnet-20250219", "anthropic-claude", ("str_replace_editor",), "text_editor_20250124"),
    ("anthropic:claude-3-5-sonnet-20241022", "anthropic-claude", ("str_replace_editor",), "text_editor_20241022"),
    ("deepseek:deepseek-chat", "deepseek", ("Edit", "Write"), "claude-code Edit/Write"),
])
def test_each_model_gets_the_edit_format_it_was_trained_on(name, family, tools, version):
    spec = coder_spec(name)
    assert (spec.entry.family, spec.format.tools, spec.format.version) == (family, tools, version)
    assert [t.name for t in edit_tools(spec.format)] == list(tools)


def test_unknown_models_are_refused():
    with pytest.raises(UnknownCoder, match="llama-4"):
        coder_spec("openai:llama-4")
    for model in ("gpt-5-mini", "gpt-4.1"):  # OpenAI models Codex's metadata does not list: their harness is unknown
        with pytest.raises(UnknownCoder, match=f"Codex's model metadata gives '{model}' no apply_patch tool"):
            coder_spec(f"openai:{model}")
    with pytest.raises(UnknownCoder):
        WorkbenchBackend(BackendConfig(kind="workbench", model="mistral:codestral-latest"))


def test_freeform_apply_patch_needs_the_responses_api():
    with pytest.raises(ValueError, match="freeform apply_patch.*Responses API"):  # not over Chat Completions
        check_coder("openrouter:openai/gpt-6-luna", allow_unverified=True)
    with pytest.raises(ValueError, match="freeform apply_patch.*Responses API"):
        make_coder("openrouter:openai/gpt-6-luna", CostTracker(1.0), allow_unverified=True)


def test_an_unverified_coder_is_refused_before_anything_runs(monkeypatch):
    monkeypatch.delenv("DEEPSEEK_API_KEY", raising=False)
    monkeypatch.setattr("pxc.coding.clients.load_env_keys", lambda: None)
    assert "workbench" in registered_backends()
    with pytest.raises(UnverifiedCoder, match=r"'deepseek:deepseek-chat'.*verified coders.*allow_unverified = true"):
        make_backend(BackendConfig(kind="workbench", model="deepseek:deepseek-chat"))  # before any key is looked up
    with pytest.raises(UnverifiedCoder, match="gpt-5.4-mini"):
        make_backend(BackendConfig(kind="workbench", model="openai:gpt-5.4-mini"))
    backend = make_backend(BackendConfig(kind="workbench", model="deepseek:deepseek-chat",
                                         options={"allow_unverified": True}))  # a run made to check it
    assert backend.spec.format.tools == ("Edit", "Write") and not backend.spec.verified
    assert make_backend(BackendConfig(kind="workbench")).model == "openai:gpt-6-luna"  # the default coder
    entries = tuple(registry.CoderEntry(e.pattern, e.family, e.format, verified=e.pattern == "deepseek-[a-z0-9.-]+")
                    for e in registry.REGISTRY)
    monkeypatch.setattr(registry, "REGISTRY", entries)
    assert make_backend(BackendConfig(kind="workbench", model="deepseek:deepseek-chat")).spec.verified
