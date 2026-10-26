"""The workbench backend end to end, offline: each family writes the provider's package with its own edit tool, the
files land under mine/ in the Dovetail tree, run_check compiles them (FakeLeanToolkit), and the transcript is kept
and resumable. Live clients run over fake HTTP (ported from the thesis's test_coding_workbench.py)."""

import json
import os
from pathlib import Path

import pytest

from pxc.coding import backend as backend_module
from pxc.coding.backend import WorkbenchBackend
from pxc.coding.clients import PROVIDERS, AnthropicCoder, ChatCoder, FakeCoder, ResponsesCoder
from pxc.coding.support import Cache, CostTracker
from pxc.coding.workbench import rule_problems
from pxc.core.backend import TurnRequest
from pxc.core.clock import FakeClock
from pxc.core.config import BackendConfig
from pxc.core.fakes import FakeLeanToolkit

from .conftest import PACKAGE, SPEC_MODULE, TARGET, TARGET_PATH

SPEC_PATH = "dovetail/Dovetail/Exchange/Requests/alice/N0123456789abV1.lean"
ADD = "*** Begin Patch\n*** Add File: mine/N0123456789abR1.lean\n" + "".join(
    f"+{line}\n" for line in PACKAGE.splitlines()) + "*** End Patch"
EDITOR = "str_replace_based_edit_tool"

# one script per family: look at the spec, write the package with the family's own tool, check, finish
SCRIPTS = {
    "gpt-6-luna": [[("read_file", {"path": "context/problem.md"})], [("apply_patch", {"input": ADD})],
                   [("run_check", {})], "Wrote the package; it compiles."],
    "deepseek-chat": [[("search", {"pattern": "def specification", "path": "dovetail/Dovetail/Exchange"})],
                      [("Write", {"file_path": TARGET_PATH, "content": PACKAGE})], [("run_check", {})],
                      "Wrote the package; it compiles."],
    "claude-opus-5-5": [[(EDITOR, {"command": "view", "path": SPEC_PATH, "view_range": [8, 8]})],
                        [(EDITOR, {"command": "create", "path": TARGET_PATH, "file_text": PACKAGE})],
                        [("run_check", {})], "Wrote the package; it compiles."],
}


def request(layout, prompt="Write the package for alice's projection spec.", **extra) -> TurnRequest:
    return TurnRequest(role="lean_author", session_key="bob/ng_0123456789ab/lean_author", prompt=prompt,
                       workspace=layout.workspace,
                       extra={"target_module": TARGET, "spec_module": SPEC_MODULE, **extra})


def backend(coder, **options) -> WorkbenchBackend:
    return WorkbenchBackend(BackendConfig(kind="workbench", options=options), coder=coder, clock=FakeClock())


def package(layout) -> Path:
    return layout.mine / "N0123456789abR1.lean"


@pytest.mark.parametrize("model", sorted(SCRIPTS))
async def test_each_family_writes_the_package_with_its_own_tool(layout, model):
    lean, coder = FakeLeanToolkit(layout.tree), FakeCoder(SCRIPTS[model], model=model)
    result = await backend(coder).run_turn(request(layout, lean=lean))
    assert result.ok and result.error is None
    assert result.final_text.startswith("Wrote the package; it compiles.")
    assert f"changed {TARGET_PATH}; check: ok" in result.final_text
    assert package(layout).read_text() == PACKAGE  # the real file, in the Dovetail tree
    assert lean.calls == [("compile", TARGET)]
    assert coder.requests[0]["tools"] == ["list_files", "read_file", "search", "run_check", *coder.spec.format.tools]
    path = Path(result.transcript_path)
    assert path == layout.state / "transcripts" / f"{result.session_id}.json"
    session = json.loads(path.read_text())
    [run] = session["runs"]
    assert run["turns"] == 4 and run["changed"] == [TARGET_PATH] and run["coder"] == f"fake:{model}"
    look, edit, check = (t["calls"][0] for t in run["transcript"][:3])
    assert not look["error"] and ("specification" in look["output"] or "Task" in look["output"])
    assert edit["name"] in coder.spec.format.tools and not edit["error"]
    assert check["output"] == f"ok: {TARGET}: compiles" and run["check"] == check["output"]
    assert "final_check" not in run and session["model"] == f"fake:{model}"
    assert result.usage["changed"] == [TARGET_PATH] and result.usage["check_ok"] is True


async def test_the_brief_is_short_and_points_at_the_task_and_the_guide(layout, monkeypatch, tmp_path):
    monkeypatch.setattr("pxc.coding.workbench.PROJECT_ROOT", tmp_path / "nowhere")  # no skills/ in the project
    coder = FakeCoder([[("read_file", {"path": "context/problem.md"})], "Nothing to do."])
    result = await backend(coder).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    system, user = coder.requests[0]["system"], coder.requests[0]["user"]
    assert len(system) + len(user) < 2_500 and "dovetail_guide" not in system  # the guide is absent: tolerated
    assert "mine/<Name>.lean is the module Dovetail.Exchange.Candidates.bob.<Name>" in system
    assert "no sorry, admit, native_decide or new axioms" in system and "apply_patch" in system
    assert user.startswith("Task: Write the package for alice's projection spec.")
    problem = coder.requests[1]["history"][0]["calls"][0]["output"]
    assert f"Write {TARGET_PATH} (the module {TARGET})" in problem and SPEC_MODULE in problem
    assert result.ok and "no file changed" in result.final_text

    skill = layout.workspace / ".agents" / "skills" / "dovetail-lean-author"
    skill.mkdir(parents=True)
    (skill / "SKILL.md").write_text("---\nname: dovetail-lean-author\n---\n# Dovetail authoring\n\nUse certify_cons.\n")
    (skill / "references").mkdir()
    (skill / "references" / "patterns.md").write_text("# Patterns\n")
    coder = FakeCoder([[("read_file", {"path": "context/dovetail_guide.md"}),
                        ("read_file", {"path": "context/references/patterns.md"})], "Read it."])
    await backend(coder).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert "context/dovetail_guide.md" in coder.requests[0]["system"]
    guide, patterns = (c["output"] for c in coder.requests[1]["history"][0]["calls"])
    assert guide == "     1\t# Dovetail authoring\n     2\t\n     3\tUse certify_cons."  # without the front matter
    assert patterns == "     1\t# Patterns"  # the skill's references/, next to the guide as in the skill


async def test_compile_errors_come_back_and_can_be_fixed(layout):
    lean = FakeLeanToolkit(layout.tree)
    broken = PACKAGE.replace("rfl", "rfl -- FAKE_COMPILE_ERROR")
    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": broken})], [("run_check", {})],
                       [("Edit", {"file_path": TARGET_PATH, "old_string": " -- FAKE_COMPILE_ERROR", "new_string": ""})],
                       [("run_check", {})], "Fixed the proof."], model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout, lean=lean))
    run = json.loads(Path(result.transcript_path).read_text())["runs"][0]
    first, second = run["transcript"][1]["calls"][0]["output"], run["transcript"][3]["calls"][0]["output"]
    assert first == f"FAILED: Lean\n{TARGET}: errors\nerror: fake compile failure" and second.startswith("ok")
    assert result.ok and lean.calls == [("compile", TARGET)] * 2


async def test_the_rules_are_checked_before_lean_and_a_failing_answer_is_not_ok(layout):
    lean = FakeLeanToolkit(layout.tree)
    cheat = PACKAGE.replace("  intro n\n  rfl", "  sorry")
    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": cheat})], [("run_check", {})], "Done."],
                      model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout, lean=lean))
    run = json.loads(Path(result.transcript_path).read_text())["runs"][0]
    assert run["check"] == f"FAILED: the rules (these fail Dovetail's axiom audit):\n{TARGET_PATH}:10: `sorry` is not allowed"
    assert lean.calls == [] and not result.ok and result.error == "the files do not pass the check"
    assert rule_problems("-- no sorry here\n/- nor\n admit -/\ntheorem t : True := by\n  native_decide\n"
                         "private axiom cheat : False\n") == [(5, "`native_decide` is not allowed"),
                                                              (6, "`axiom` is not allowed")]


async def test_files_changed_after_the_last_check_are_checked_once_more(layout):
    lean = FakeLeanToolkit(layout.tree)
    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": PACKAGE})], "Wrote it."], model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout, lean=lean))
    run = json.loads(Path(result.transcript_path).read_text())["runs"][0]
    assert run["final_check"] == f"ok: {TARGET}: compiles" and result.ok and lean.calls == [("compile", TARGET)]


async def test_the_self_check_runs_after_the_modules_compile(layout):
    seen = []

    def self_check(modules):
        seen.append(modules)
        return {"ok": False, "request_satisfied": False, "error": "fake: requirement mismatch"}

    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": PACKAGE})], [("run_check", {})], "Done."],
                      model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree), self_check=self_check))
    assert seen == [[TARGET]] and not result.ok
    assert "self-check fails:\nfake: requirement mismatch" in json.loads(Path(result.transcript_path).read_text())[
        "runs"][0]["check"]
    coder = FakeCoder([[("run_check", {})], "Checked."], model="deepseek-chat")  # before any change: the target
    result = await WorkbenchBackend(BackendConfig(kind="workbench"), coder=coder, self_check=lambda: (True, "ok"),
                                    lean=FakeLeanToolkit(layout.tree)).run_turn(request(layout))
    assert coder.requests[1]["history"][0]["calls"][0]["output"] == f"ok: {TARGET}: compiles\nself-check ok: ok"


async def test_max_turns_and_bad_arguments(layout):
    coder = FakeCoder([[("list_files", {})]] * 5, model="deepseek-chat")
    result = await backend(coder, max_turns=2).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert not result.ok and result.error == "stopped: turn limit (2) reached" and result.usage["turns"] == 2
    coder = FakeCoder([[("run_check", "{not json")], "Giving up."], model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    call = json.loads(Path(result.transcript_path).read_text())["runs"][0]["transcript"][0]["calls"][0]
    assert call["error"] and "not valid JSON" in call["output"]


async def test_no_lean_toolkit_is_reported_by_run_check(layout, monkeypatch):
    monkeypatch.setattr("pxc.coding.backend.default_toolkit", lambda tree, kind=None: None)
    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": PACKAGE})], [("run_check", {})], "Done."],
                      model="deepseek-chat")
    result = await backend(coder).run_turn(request(layout))
    assert not result.ok and "no Lean toolkit" in result.final_text
    monkeypatch.undo()
    coder = FakeCoder([[("run_check", {})], "Done."], model="deepseek-chat")  # options.lean = "fake"
    result = await backend(coder, lean="fake").run_turn(request(layout))
    assert result.ok and "compiles" in coder.requests[1]["history"][0]["calls"][0]["output"]


async def test_a_bad_workspace_is_an_error_not_a_crash(layout, tmp_path):
    bare = tmp_path / "elsewhere" / "workspace"
    bare.mkdir(parents=True)
    result = await backend(FakeCoder(["x"])).run_turn(
        TurnRequest(role="lean_author", session_key="k", prompt="p", workspace=bare))
    assert not result.ok and "mine/ -> " in result.error and result.session_id is None


async def test_a_session_resumes_with_its_history(layout):
    lean = FakeLeanToolkit(layout.tree)
    coder = FakeCoder([[("Write", {"file_path": TARGET_PATH, "content": PACKAGE})], [("run_check", {})], "Wrote it.",
                       [("Edit", {"file_path": TARGET_PATH, "old_string": "n + 0", "new_string": "n"})],
                       [("run_check", {})], "Simplified it."], model="deepseek-chat")
    wb = backend(coder)
    first = await wb.run_turn(request(layout, lean=lean))
    second = await wb.run_turn(request(layout, prompt="The client countered: drop the + 0.", lean=lean)
                               .model_copy(update={"resume_session_id": first.session_id}))
    assert second.ok and second.session_id == first.session_id and second.transcript_path == first.transcript_path
    history = coder.requests[3]["history"]  # the first run's three turns, then the new task as a user message
    assert [h.get("turn") for h in history] == [1, 2, 3, None]
    assert history[3]["user"].startswith("New task: The client countered: drop the + 0.\n\nWorkspace now:")
    assert TARGET_PATH in history[3]["user"]
    assert coder.requests[3]["system"] == coder.requests[0]["system"]
    session = json.loads(Path(second.transcript_path).read_text())
    assert [r["task"] for r in session["runs"]] == ["Write the package for alice's projection spec.",
                                                    "The client countered: drop the + 0."]
    assert len(session["history"]) == 7 and "n + 0" not in package(layout).read_text()
    assert session["runs"][0]["started_at"] == "2026-01-01T00:00:00+00:00"  # the injected clock

    third = await wb.run_turn(request(layout, lean=lean).model_copy(update={"resume_session_id": "wb-000000000000"}))
    assert third.session_id != first.session_id  # nothing to resume: a new session, with a note
    assert "no workbench session" in json.loads(Path(third.transcript_path).read_text())["runs"][0]["note"]
    for bad in ("../../etc/passwd", "wb-../../x"):
        assert WorkbenchBackend._resumed(layout.state / "transcripts", bad, "x")[0] is None


# ----------------------------------------------------------------------------------------------------------------------
# Live clients over fake HTTP: the exact request bodies, the cache and exact replay, the budget, resuming
# ----------------------------------------------------------------------------------------------------------------------


def responses_answer(*calls, text=None):
    output = [{"type": "reasoning", "id": "rs_1", "summary": [], "encrypted_content": "gAAA..."}]
    if text:
        output.append({"type": "message", "id": "msg_1", "role": "assistant", "status": "completed",
                       "content": [{"type": "output_text", "text": text, "annotations": []}]})
    output += [{"type": "custom_tool_call", "id": f"ctc_{i}", "call_id": f"call_{name}_{i}", "name": name,
                "input": args["input"], "status": "completed"} if name == "apply_patch" else  # freeform: raw patch
               {"type": "function_call", "id": f"fc_{i}", "call_id": f"call_{name}_{i}", "name": name,
                "arguments": json.dumps(args), "status": "completed"} for i, (name, args) in enumerate(calls)]
    return {"output": output, "usage": {"input_tokens": 1000, "output_tokens": 100}}


def chat_answer(*calls, text=None):
    tool_calls = [{"id": f"call_{name}_{i}", "type": "function", "function": {"name": name, "arguments": json.dumps(args)}}
                  for i, (name, args) in enumerate(calls)]
    return {"choices": [{"message": {"role": "assistant", "content": text, "tool_calls": tool_calls or None,
                                     "reasoning_content": "(not sent back)"}}],
            "usage": {"prompt_tokens": 1000, "completion_tokens": 100}}


def anthropic_answer(*blocks):
    return {"content": list(blocks), "usage": {"input_tokens": 500, "output_tokens": 50}, "stop_reason": "tool_use"}


class FakeHTTP:
    def __init__(self, answers):
        self.answers, self.bodies = list(answers), []

    def __call__(self, url, body, key, timeout, who, headers=None):
        self.bodies.append(json.loads(json.dumps(body)))
        return self.answers.pop(0)


def _no_network(*args, **kwargs):
    raise AssertionError("no request may be sent")


async def test_a_cached_tool_loop_replays_exactly(layout, tmp_path):
    http = FakeHTTP([responses_answer(("read_file", {"path": SPEC_PATH})), responses_answer(("apply_patch", {"input": ADD})),
                     responses_answer(("run_check", {})), responses_answer(text="Wrote the package.")])
    tracker = CostTracker(1.0)
    coder = ResponsesCoder("openai:gpt-6-luna", tracker, PROVIDERS["openai"], cache=Cache("coder", tmp_path), post=http)
    lean = FakeLeanToolkit(layout.tree)
    result = await backend(coder).run_turn(request(layout, lean=lean))
    assert result.ok and package(layout).read_text() == PACKAGE and len(http.bodies) == 4
    body = http.bodies[-1]
    assert body["model"] == "gpt-6-luna" and body["reasoning"] == {"effort": "low"} and body["store"] is False
    patch_tool = body["tools"][-1]  # declared exactly as Codex declares it for this model
    assert patch_tool["type"] == "custom" and patch_tool["name"] == "apply_patch" and "FREEFORM" in patch_tool["description"]
    assert patch_tool["format"]["type"] == "grammar" and patch_tool["format"]["syntax"] == "lark"
    kinds = [i.get("type", i.get("role")) for i in body["input"]]
    assert kinds == ["user", "reasoning", "function_call", "function_call_output", "reasoning", "custom_tool_call",
                     "custom_tool_call_output", "reasoning", "function_call", "function_call_output"]
    assert body["input"][5]["input"] == ADD  # the raw patch, sent back as the model wrote it
    run = json.loads(Path(result.transcript_path).read_text())["runs"][0]
    assert body["input"][3] == {"type": "function_call_output", "call_id": "call_read_file_0",
                                "output": run["transcript"][0]["calls"][0]["output"]}
    assert tracker.calls == {"gpt-6-luna": 4} and result.usage["cost"]["calls"] == {"gpt-6-luna": 4}

    package(layout).unlink()  # the same workspace again: every request is the same body, so all come from the cache
    replay_tracker = CostTracker(0.0)  # no budget at all
    again = ResponsesCoder("openai:gpt-6-luna", replay_tracker, PROVIDERS["openai"], cache=Cache("coder", tmp_path),
                           post=_no_network)
    replay = await backend(again).run_turn(request(layout, lean=lean))
    assert replay.ok and replay_tracker.cached == 4 and package(layout).read_text() == PACKAGE
    run2 = json.loads(Path(replay.transcript_path).read_text())["runs"][0]
    assert run2["cached"] and [{**t, "cached": None} for t in run2["transcript"]] == [
        {**t, "cached": None} for t in run["transcript"]]


async def test_an_openai_compatible_endpoint_edits_with_str_replace_and_resumes(layout, tmp_path):
    package(layout).write_text(PACKAGE)
    http = FakeHTTP([chat_answer(("Edit", {"file_path": TARGET_PATH, "old_string": "n + 0", "new_string": "n"})),
                     chat_answer(text="Simplified."), chat_answer(text="Nothing more to do.")])
    coder = ChatCoder("deepseek:deepseek-chat", CostTracker(1.0), PROVIDERS["deepseek"], cache=Cache("coder", tmp_path),
                      post=http)
    wb = backend(coder)
    first = await wb.run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert first.ok and "n + 0" not in package(layout).read_text()
    body = http.bodies[1]
    assert body["model"] == "deepseek-chat" and [t["function"]["name"] for t in body["tools"]][-2:] == ["Edit", "Write"]
    assert [m["role"] for m in body["messages"]] == ["system", "user", "assistant", "tool"]
    assert "reasoning_content" not in body["messages"][2] and body["messages"][3]["tool_call_id"] == "call_Edit_0"
    await wb.run_turn(request(layout, prompt="Anything else?", lean=FakeLeanToolkit(layout.tree))
                      .model_copy(update={"resume_session_id": first.session_id}))
    roles = [m["role"] for m in http.bodies[2]["messages"]]
    assert roles == ["system", "user", "assistant", "tool", "assistant", "user"]
    assert http.bodies[2]["messages"][-1]["content"].startswith("New task: Anything else?")


async def test_the_budget_is_checked_before_each_uncached_request(layout, tmp_path):
    http = FakeHTTP([responses_answer(("list_files", {}))] * 3)
    tracker = CostTracker(0.0002)  # one turn costs 1000 x 0.1 + 100 x 0.5 = $0.00015
    coder = ResponsesCoder("openai:gpt-6-luna", tracker, PROVIDERS["openai"], cache=Cache("coder", tmp_path), post=http)
    result = await backend(coder).run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert not result.ok and result.error.startswith("SpendLimit") and len(http.bodies) == 2
    run = json.loads(Path(result.transcript_path).read_text())["runs"][0]
    assert len(run["transcript"]) == 2  # the turns made before the budget ran out are kept


async def test_the_anthropic_coder_declares_the_text_editor_natively_and_resumes(layout, tmp_path):
    view = {"type": "tool_use", "id": "tu_1", "name": EDITOR, "input": {"command": "view", "path": SPEC_PATH,
                                                                     "view_range": [8, 8]}}
    create = {"type": "tool_use", "id": "tu_2", "name": EDITOR,
              "input": {"command": "create", "path": TARGET_PATH, "file_text": PACKAGE}}
    http = FakeHTTP([anthropic_answer({"type": "text", "text": "Let me look."}, view), anthropic_answer(create),
                     anthropic_answer({"type": "text", "text": "Wrote the package."}),
                     anthropic_answer({"type": "text", "text": "Nothing else."})])
    coder = AnthropicCoder("anthropic:claude-opus-5-5", CostTracker(1.0), PROVIDERS["anthropic"],
                           cache=Cache("coder", tmp_path), post=http)
    wb = backend(coder)
    result = await wb.run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert result.ok and package(layout).read_text() == PACKAGE
    body = http.bodies[2]
    assert {"type": "text_editor_20250728", "name": EDITOR, "max_characters": 10000} in body["tools"]
    assert body["messages"][1]["content"][1] == view  # the assistant's blocks are sent back as they came
    tool_result = body["messages"][2]["content"][0]
    assert tool_result["type"] == "tool_result" and tool_result["tool_use_id"] == "tu_1"
    assert "def specification" in tool_result["content"]
    await wb.run_turn(request(layout, prompt="Anything else?", lean=FakeLeanToolkit(layout.tree))
                      .model_copy(update={"resume_session_id": result.session_id}))
    messages = http.bodies[3]["messages"]  # the final answer, then the new task: roles alternate
    assert [m["role"] for m in messages] == ["user", "assistant", "user", "assistant", "user", "assistant", "user"]
    assert messages[-1]["content"][0]["text"].startswith("New task: Anything else?")


async def test_a_configured_live_coder_caches_under_state_and_reports_errors(layout, monkeypatch):
    monkeypatch.setattr("pxc.coding.clients.load_env_keys", lambda: None)  # never the project's .env in tests
    monkeypatch.setenv("OPENAI_API_KEY", "sk-test")
    http, made = FakeHTTP([responses_answer(text="Nothing to do.")] * 2), []
    real = backend_module.make_coder

    def make_coder(*args, **kwargs):
        made.append(coder := real(*args, **kwargs))
        coder.post = http
        return coder

    monkeypatch.setattr(backend_module, "make_coder", make_coder)
    wb = WorkbenchBackend(BackendConfig(kind="workbench", model="openai:gpt-6-luna", options={"effort": "high"}))
    first = await wb.run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert first.ok and http.bodies[0]["reasoning"] == {"effort": "high"} and made[0].key == "sk-test"
    assert (layout.state / "coder-cache" / "coder-openai.jsonl").is_file()
    again = await wb.run_turn(request(layout, lean=FakeLeanToolkit(layout.tree)))
    assert again.ok and len(http.bodies) == 1 and again.usage["cost"]["cached"] == 1  # the same body: replayed
    refused = await wb.run_turn(request(layout).model_copy(update={"model": "openai:gpt-5.4"}))
    assert not refused.ok and "allow_unverified = true" in refused.error and len(made) == 2
    monkeypatch.delenv("OPENAI_API_KEY")
    missing = await wb.run_turn(request(layout))
    assert not missing.ok and "OPENAI_API_KEY is not set" in missing.error


@pytest.mark.live
@pytest.mark.skipif(os.environ.get("PXC_LIVE") != "1", reason="calls a real model API (set PXC_LIVE=1)")
async def test_live_gpt_6_luna_writes_a_tiny_module(layout):
    wb = WorkbenchBackend(BackendConfig(kind="workbench", model="openai:gpt-6-luna",
                                        options={"max_usd": 0.05, "cache": False, "max_turns": 8}))
    lean = FakeLeanToolkit(layout.tree)
    result = await wb.run_turn(request(layout, prompt=f"Create {TARGET_PATH} containing exactly one line: "
                                                      "`def answer (n : Nat) : Nat := n`. Then run run_check.",
                                       lean=lean))
    assert result.ok, result.final_text
    assert "def answer (n : Nat) : Nat := n" in package(layout).read_text()
