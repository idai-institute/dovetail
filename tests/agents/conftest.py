"""Shared fixtures for the agents tests: configs in tmp dirs, a fake Dovetail tree, fake skills,
an in-process fake exchange and a recording fake backend. No network, no model APIs, no Lean."""
from __future__ import annotations

import itertools
from collections.abc import Callable
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import Any

import pytest
from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

from pxc.core.backend import TurnRequest, TurnResult
from pxc.core.clock import FakeClock
from pxc.core.config import AgentConfig, load_agent_config

T0 = datetime(2026, 3, 2, 9, 0, tzinfo=UTC)

AGENT_TOML = """\
agent_id = "{agent}"
role = "{role}"
state_dir = "state/{agent}"
poll_timeout_s = 1

[policy]
agent_id = "{agent}"
trusted_libraries = ["pxc-library"]
trusted_executors = ["exec-1"]
preferred_exchanges = ["exchange-x"]
banned_clients = ["mallory"]

[[exchanges]]
exchange_id = "exchange-x"
url = "http://127.0.0.1:1/exchange/mcp"
token_env = "PXC_TEST_TOKEN_{upper}"

[[executors]]
executor_id = "exec-1"
url = "http://127.0.0.1:1/executor/mcp"

[backends.negotiator]
kind = "{kind}"
timeout_s = 30
{options}
"""


@pytest.fixture
def dovetail_tree(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    tree = tmp_path / "work" / "dovetail"
    (tree / "Dovetail").mkdir(parents=True)
    (tree / "lakefile.lean").write_text("-- fake\n")
    monkeypatch.setenv("PXC_DOVETAIL_WORKSPACE", str(tree))
    return tree


@pytest.fixture
def skills_root(tmp_path: Path) -> Path:
    root = tmp_path / "skills"
    for name in ("cooperation-protocol", "dovetail-lean-author"):
        (root / name / "references").mkdir(parents=True)
        (root / name / "SKILL.md").write_text(f"---\nname: {name}\ndescription: test\n---\n# {name}\n")
        (root / name / "references" / "notes.md").write_text("notes\n")
    (root / "not-a-skill").mkdir()
    return root


@pytest.fixture
def make_config(tmp_path: Path, dovetail_tree: Path) -> Callable[..., tuple[AgentConfig, Path]]:
    def make(agent: str = "bob", role: str = "provider", kind: str = "fake",
             options: str = "") -> tuple[AgentConfig, Path]:
        path = tmp_path / "agents" / f"{agent}.toml"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(AGENT_TOML.format(agent=agent, role=role, kind=kind, upper=agent.upper(),
                                          options=options))
        return load_agent_config(path), path
    return make


@pytest.fixture
def clock() -> FakeClock:
    return FakeClock(T0)


# --- fake exchange -----------------------------------------------------------------------------

class FakeExchange:
    """In-process stand-in for the exchange's read side (wait_events / get_negotiation /
    list_negotiations), driven directly by tests."""

    def __init__(self, clock: FakeClock, exchange_id: str = "exchange-x"):
        self.clock, self.exchange_id = clock, exchange_id
        self.events: list[dict[str, Any]] = []
        self.negotiations: dict[str, dict[str, Any]] = {}
        self.wait_calls: list[int] = []
        self._ids = itertools.count(1)
        self.server = self._build()

    def negotiation(self, neg_id: str, *, client: str = "alice", provider: str = "bob",
                    state: str = "posed", deadline_days: float | None = 3, **extra: Any) -> dict[str, Any]:
        now = self.clock.now()
        neg = {"neg_id": neg_id, "exchange_id": self.exchange_id, "client": client, "provider": provider,
               "title": f"Task {neg_id}", "state": state,
               "deadline_at": (now + timedelta(days=deadline_days)).isoformat() if deadline_days else None,
               "spec_version": 1, "round": 0, "specs": [], "proposals": [], "messages": [], "reviews": [],
               "agreement": None, "decline": None, "created_at": now.isoformat(), "updated_at": now.isoformat()}
        neg.update(extra)
        self.negotiations[neg_id] = neg
        return neg

    def emit(self, neg_id: str, kind: str, actor: str, **data: Any) -> dict[str, Any]:
        event = {"event_id": next(self._ids), "exchange_id": self.exchange_id, "neg_id": neg_id,
                 "kind": kind, "actor": actor, "data": data, "at": self.clock.now().isoformat()}
        self.events.append(event)
        return event

    def _build(self) -> MCPServer:
        server = MCPServer("fake-exchange")
        fake = self

        @server.tool()
        async def wait_events(after: int = 0, timeout_s: float = 30, limit: int = 100) -> dict:
            fake.wait_calls.append(after)
            out = [e for e in fake.events if e["event_id"] > after][:limit]
            last = out[-1]["event_id"] if out else after
            return {"events": out, "last_event_id": last}

        @server.tool()
        async def get_negotiation(neg_id: str) -> dict:
            if neg_id not in fake.negotiations:
                raise ToolError(f"no negotiation {neg_id}")
            return fake.negotiations[neg_id]

        @server.tool()
        async def list_negotiations(state: str = "", role: str = "") -> dict:
            rows = [{k: n[k] for k in ("neg_id", "title", "state", "client", "provider", "deadline_at",
                                       "round", "spec_version")} for n in fake.negotiations.values()]
            return {"negotiations": rows}

        return server


@pytest.fixture
def exchange(clock: FakeClock) -> FakeExchange:
    return FakeExchange(clock)


# --- fake backend ------------------------------------------------------------------------------

class FakeBackend:
    name = "fake"

    def __init__(self, config: Any = None):
        self.config = config
        self.requests: list[TurnRequest] = []
        self.fail_next = 0
        self.fail_error = "transient: tool crashed"
        self.on_turn: Callable[[TurnRequest], None] | None = None
        self._n = itertools.count(1)

    async def run_turn(self, request: TurnRequest) -> TurnResult:
        self.requests.append(request)
        if self.on_turn:
            self.on_turn(request)
        if self.fail_next:
            self.fail_next -= 1
            return TurnResult(ok=False, session_id=request.resume_session_id, final_text="",
                              error=self.fail_error)
        session = request.resume_session_id or f"sess-{next(self._n)}"
        return TurnResult(ok=True, session_id=session, final_text=f"handled {request.extra.get('event_kind')}")


@pytest.fixture
def fake_backend() -> FakeBackend:
    return FakeBackend()
