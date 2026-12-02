"""The party gateway: a per-party stdio MCP server that is the LLM's only MCP connection.

It holds the party's exchange tokens (via the connector) and its human-authored `Policy`, proxies the
exchange and library tools, exposes local Lean tools, and enforces the deterministic gates in
`gates.py`. Every backend (Codex, Claude, workbench, scripted) gets the same behaviour because the
enforcement lives here, not in SDK hooks.

Trust boundaries:
- Exchange data is never trusted for digests: packages and specs are re-hashed locally, and the
  client's accept gate compares against the client's OWN seal stored in `gateway.db`.
- The configured library is trusted (CONTRACTS trust rule); its digests are recomputed locally.
- Foreign Lean files are placed only after their digest is confirmed (see `placement.py`).
"""
from __future__ import annotations

import asyncio
import functools
import json
import os
from collections.abc import Awaitable, Callable
from contextlib import AbstractAsyncContextManager
from datetime import datetime
from pathlib import Path
from typing import Any, Protocol

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

from ..core.backend import TurnRequest, TurnResult, make_backend, registered_backends
from ..core.clock import Clock, SystemClock
from ..core.config import PROJECT_ROOT, AgentConfig, ExchangeEndpoint, executor_token_env, library_token_env
from ..core.digest import digest, new_neg_id
from ..core.exec_format import (DATA_ACCESS, FAMILIES, SPEC_FORMAT_HELP, canonical_entrypoint,
                                entrypoint_path, family_of_io)
from ..core.lean_api import (Area, LeanError, LeanToolkit, candidate_module, module_path, module_prefix,
                             neg_token, relative_dir, spec_module)
from ..core.mcp_client import McpClient, ToolCallError
from ..core.models import (NEG_ID, TERMINAL, AgentCard, CheckReceipt, DeclineCode, ExchangeRef, ExecutorRef,
                           LibraryRef, Negotiation, OwnerCase, Package, PackageIO, SealResult, Spec, SpecSource, State,
                           check_agent_id)
from ..core.release_ceiling import ceiling_digest, ceiling_help, proof_name, side_module
from . import execution, gates
from .placement import PlacementError, assert_unchanged, check_paths, collect_own, normalize_own_path, place_verified
from .store import GatewayStore, StoredSeal


class ToolSession(Protocol):
    async def call(self, tool: str, **arguments: Any) -> Any: ...


ExchangeConnector = Callable[[ExchangeEndpoint], AbstractAsyncContextManager[ToolSession]]
LibraryTarget = str | MCPServer | Callable[[], AbstractAsyncContextManager[ToolSession]] | None

CLIP = 12_000


def default_connector(endpoint: ExchangeEndpoint) -> McpClient:
    """Per-call Streamable HTTP client carrying this party's bearer token for that exchange."""
    token = os.environ.get(endpoint.token_env)
    if not token:
        raise ToolError(f"exchange {endpoint.exchange_id}: environment variable {endpoint.token_env} "
                        "(this party's bearer token) is not set")
    return McpClient(endpoint.url, token=token)


def _clip(text: str, limit: int = CLIP) -> str:
    return text if len(text) <= limit else text[:limit] + f"\n... [{len(text) - limit} more characters]"


def _inner(tool: str, error: ToolCallError) -> str:
    return error.message.removeprefix(f"Error executing tool {tool}: ")


def default_library_catalog() -> Path | None:
    """The party's own copy of the trusted catalog: $PXC_LIBRARY_CATALOG or the repo's library/catalog."""
    path = Path(os.environ.get("PXC_LIBRARY_CATALOG", PROJECT_ROOT / "library" / "catalog"))
    return path if path.is_dir() else None


def receipt_view(receipt: CheckReceipt) -> dict[str, Any]:
    return {"kind": receipt.kind, "ok": receipt.ok, "request_satisfied": receipt.request_satisfied,
            "package_sha256": receipt.package_sha256, "spec_source_sha256": receipt.spec_source_sha256,
            "spec_seal_sha256": receipt.spec_seal_sha256, "status": receipt.report.get("status"),
            "specification_status": receipt.report.get("specification_status"),
            "error": receipt.error, "log_path": receipt.log_path}


def guard[**P, R](fn: Callable[P, Awaitable[R]]) -> Callable[P, Awaitable[R]]:
    """Turn anticipated failures into ToolErrors the model can read."""
    @functools.wraps(fn)
    async def wrapper(*args: P.args, **kwargs: P.kwargs) -> R:
        try:
            return await fn(*args, **kwargs)
        except ToolError:
            raise
        except (LeanError, PlacementError, ValueError, KeyError) as error:
            raise ToolError(f"{type(error).__name__}: {error}") from error
    return wrapper


class Gateway:
    def __init__(self, config: AgentConfig, lean: LeanToolkit, exchange_connector: ExchangeConnector | None = None,
                 library_target: LibraryTarget = None, clock: Clock | None = None,
                 store: GatewayStore | None = None, library_catalog: Path | None = None):
        """`library_catalog`: the party's own copy of the trusted catalog. When set, library-trust
        digests are recomputed from it with `pxc.library` and the network is not consulted; otherwise
        the configured library's instantiation is re-hashed locally."""
        if config.policy.agent_id != config.agent_id:
            raise ValueError(f"policy.agent_id {config.policy.agent_id!r} != agent_id {config.agent_id!r}")
        self.config, self.lean = config, lean
        self.me, self.role, self.policy = config.agent_id, config.role, config.policy
        self.area: Area = "Requests" if config.role == "client" else "Candidates"
        self.connect = exchange_connector or default_connector
        self.library_target = library_target if library_target is not None else config.library_url
        self.clock = clock or SystemClock()
        self.store = store or GatewayStore(config.state_dir / "gateway.db", self.clock)
        self.seals_dir = config.state_dir / "seals"
        self.workspace = config.state_dir / "workspace"
        self.library_catalog = library_catalog
        self._catalog: dict[str, Any] | None = None
        self.mcp = build_server(self)

    def endpoint(self, exchange_id: str) -> ExchangeEndpoint:
        for endpoint in self.config.exchanges:
            if endpoint.exchange_id == exchange_id:
                return endpoint
        raise ToolError(f"exchange {exchange_id!r} is not configured for {self.me}; configured: "
                        f"{[e.exchange_id for e in self.config.exchanges]}")

    async def xcall(self, endpoint: ExchangeEndpoint, tool: str, **arguments: Any) -> Any:
        arguments = {k: v for k, v in arguments.items() if v is not None}
        try:
            async with self.connect(endpoint) as session:
                return await session.call(tool, **arguments)
        except ToolCallError as error:
            raise ToolError(f"exchange {endpoint.exchange_id} refused {tool}: {_inner(tool, error)}") from error
        except ToolError:
            raise
        except Exception as error:
            raise ToolError(f"exchange {endpoint.exchange_id} unreachable for {tool}: {error!r}") from error

    async def exchange_for(self, neg_id: str) -> ExchangeEndpoint:
        if not NEG_ID.match(neg_id):
            raise ToolError(f"neg_id must match {NEG_ID.pattern}: {neg_id!r}")
        known = self.store.exchange_of(neg_id)
        if known:
            return self.endpoint(known)
        for endpoint in self.config.exchanges:
            try:
                data = await self.xcall(endpoint, "get_negotiation", neg_id=neg_id)
            except ToolError:
                continue
            neg = Negotiation.model_validate(data)
            self.store.remember(neg_id, endpoint.exchange_id, self.role_in(neg))
            return endpoint
        raise ToolError(f"negotiation {neg_id} was not found on any configured exchange")

    async def ncall(self, neg_id: str, tool: str, **arguments: Any) -> Any:
        return await self.xcall(await self.exchange_for(neg_id), tool, neg_id=neg_id, **arguments)

    def role_in(self, neg: Negotiation) -> str:
        return "client" if neg.client == self.me else "provider" if neg.provider == self.me else "none"

    async def negotiation(self, neg_id: str, role: str | None = None) -> Negotiation:
        neg = Negotiation.model_validate(await self.ncall(neg_id, "get_negotiation"))
        mine = self.role_in(neg)
        if mine == "none":
            raise ToolError(f"{self.me} is not a party to {neg_id}")
        if role and mine != role:
            raise ToolError(f"you are the {mine} in {neg_id}; this tool is for the {role}")
        self.store.cache_reviews(neg_id, neg.reviews)
        return neg

    def _library(self, auth: bool = False) -> AbstractAsyncContextManager[ToolSession]:
        target = self.library_target
        if target is None:
            raise ToolError("no library is configured for this party (library_url)")
        if isinstance(target, str) and auth:
            return McpClient(target, token=os.environ.get(library_token_env(self.me)) or None)
        if isinstance(target, (str, MCPServer)):
            return McpClient(target)
        return target()

    async def lcall(self, tool: str, *, auth: bool = False, **arguments: Any) -> Any:
        """Call a library tool. `auth=True` sends this party's library bearer token
        (`library_token_env`, e.g. PXC_LIBRARY_TOKEN_ALICE) when the library is reached over HTTP."""
        arguments = {k: v for k, v in arguments.items() if v is not None}
        try:
            async with self._library(auth) as session:
                return await session.call(tool, **arguments)
        except ToolCallError as error:
            hint = ""
            name = library_token_env(self.me)
            if auth and "unauthenticated" in str(error) and not os.environ.get(name):
                hint = (f"; environment variable {name} (this party's library token) is not set: "
                        "ask your owner to run `pxc library add-agent` for you")
            raise ToolError(f"library refused {tool}: {_inner(tool, error)}{hint}") from error
        except ToolError:
            raise
        except Exception as error:
            raise ToolError(f"library unreachable for {tool}: {error!r}") from error

    async def library_trusted_sha(self, ref: LibraryRef, client: str, neg_id: str, spec_version: int,
                                  provider: str, round_: int) -> tuple[str | None, str]:
        """The package digest the trusted library vouches for at this placement, recomputed locally.
        Never uses a digest supplied by the exchange or the other party."""
        if ref.library_id not in self.policy.trusted_libraries:
            return None, f"library {ref.library_id!r} is not in policy.trusted_libraries"
        if self.library_catalog is not None:
            return self._local_trusted_sha(ref, client, neg_id, spec_version, provider, round_)
        try:
            info = await self.lcall("library_info")
        except ToolError as error:
            return None, str(error)
        if info.get("library_id") != ref.library_id:
            return None, f"the configured library is {info.get('library_id')!r}, not {ref.library_id!r}"
        try:
            result = await self.lcall("library_instantiate", entry_id=ref.entry_id, params=ref.params,
                                      client=client, neg_id=neg_id, spec_version=spec_version,
                                      provider=provider, round=round_)
        except ToolError as error:
            return None, str(error)
        if not result.get("package"):
            return None, f"library entry {ref.entry_id} has no reference package"
        sha = digest(Package.model_validate(result["package"]))
        if result.get("package_sha256") not in (None, sha):
            return None, "the library returned a digest that does not match its own package"
        return sha, "recomputed locally from the library's instantiation"

    def _local_trusted_sha(self, ref: LibraryRef, client: str, neg_id: str, spec_version: int, provider: str,
                           round_: int) -> tuple[str | None, str]:
        try:
            from ..library.catalog import load_catalog
            from ..library.server import trusted_package_sha256
        except ImportError as error:
            return None, f"pxc.library is needed to recompute library digests locally ({error})"
        if self._catalog is None:
            self._catalog = load_catalog(self.library_catalog)  # type: ignore[arg-type]
        entry = self._catalog.get(ref.entry_id)
        if entry is None:
            return None, f"entry {ref.entry_id!r} is not in your local catalog copy {self.library_catalog}"
        try:
            sha = trusted_package_sha256(entry, ref.params, client, neg_id, spec_version, provider, round_,
                                         library_id=ref.library_id)
        except ValueError as error:
            return None, f"local recomputation failed: {error}"
        return sha, "recomputed from your own catalog copy"

    def _seal_path(self, neg_id: str, version: int, owner: str) -> Path:
        n = 1
        while (path := self.seals_dir / f"{neg_id}-v{version}-{owner}-{n}.json").exists():
            n += 1
        return path

    def _hours_left(self, deadline: datetime | str | None) -> float | None:
        if deadline is None:
            return None
        if isinstance(deadline, str):
            deadline = datetime.fromisoformat(deadline)
        return round((deadline - self.clock.now()).total_seconds() / 3600, 1)

    def _family(self, neg: Negotiation) -> str | None:
        for spec in reversed(neg.specs):
            if spec.source.library:
                return gates.family_of(spec.source.library.entry_id)
        return None

    def _executor(self, executor_id: str | None) -> ExecutorRef | None:
        if executor_id:
            for ref in self.config.executors:
                if ref.executor_id == executor_id:
                    return ref
            raise ToolError(f"executor {executor_id!r} is not configured; configured: "
                            f"{[e.executor_id for e in self.config.executors]}")
        trusted = [e for e in self.config.executors if e.executor_id in self.policy.trusted_executors]
        return (trusted or self.config.executors or [None])[0]

    def summary(self, neg: Negotiation) -> dict[str, Any]:
        return {
            "neg_id": neg.neg_id, "exchange_id": neg.exchange_id, "title": neg.title, "state": neg.state,
            "my_role": self.role_in(neg), "client": neg.client, "provider": neg.provider,
            "deadline_at": neg.deadline_at, "hours_left": self._hours_left(neg.deadline_at),
            "spec_version": neg.spec_version, "round": neg.round,
            "specs": [{"version": s.version, "english": s.english, "source_sha256": s.source_sha256,
                       "module": s.source.module, "declaration": s.source.declaration,
                       "library": s.source.library.model_dump() if s.source.library else None,
                       "files": sorted(s.source.files)} for s in neg.specs],
            "proposals": [p.model_dump(mode="json") for p in neg.proposals],
            "messages": [m.model_dump(mode="json") for m in neg.messages[-20:]],
            "reviews": [r.model_dump(mode="json") for r in neg.reviews],
            "agreement": neg.agreement.model_dump(mode="json") if neg.agreement else None,
            "decline": neg.decline,
        }

    def next_step(self, role: str, state: str) -> str:
        if state in TERMINAL:
            return "closed; nothing to do"
        table = {
            ("client", State.POSED): "waiting for the provider to propose or decline",
            ("client", State.COUNTERED): "waiting for the provider to answer your counter",
            ("client", State.PROPOSED): "verify_proposal, then accept, counter or decline",
            ("client", State.REVIEWING): "waiting for the human review; then accept, counter or decline",
            ("provider", State.POSED): "fetch_spec, author a candidate (lean_write / delegate_authoring), "
                                       "build_package, self_check, propose; or propose_library; or decline",
            ("provider", State.COUNTERED): "read the counter (get_negotiation), revise, self_check, propose; "
                                           "or decline",
            ("provider", State.PROPOSED): "waiting for the client",
            ("provider", State.REVIEWING): "waiting for the client's human review",
            ("client", State.ACCEPTED): "agreement active: start_run(neg_id) whenever you need a result (as "
                                        "often as its terms allow), get_output(neg_id, run); "
                                        "close_agreement(neg_id) when you are done",
            ("provider", State.ACCEPTED): "agreement active: your gateway serves the client's runs "
                                          "automatically (policy serve_runs); close_agreement(neg_id) to end it",
        }
        return table.get((role, State(state)), "waiting")

    async def list_all(self, state: str = "", role: str = "") -> tuple[list[dict[str, Any]], list[str]]:
        rows: list[dict[str, Any]] = []
        errors: list[str] = []
        for endpoint in self.config.exchanges:
            try:
                result = await self.xcall(endpoint, "list_negotiations", state=state, role=role)
            except ToolError as error:
                errors.append(str(error))
                continue
            for row in result.get("negotiations", []):
                row = {**row, "exchange_id": endpoint.exchange_id}
                row["my_role"] = ("client" if row.get("client") == self.me
                                  else "provider" if row.get("provider") == self.me else "other")
                if row["my_role"] == "other":
                    continue
                self.store.remember(row["neg_id"], endpoint.exchange_id, row["my_role"])
                rows.append(row)
        return rows, errors

    async def enforce_client_policy(self, rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        """Provider: deterministically decline open requests from clients the policy does not accept."""
        declined = []
        if self.role != "provider":
            return declined
        for row in rows:
            if row.get("provider") != self.me or row.get("state") not in (State.POSED, State.COUNTERED):
                continue
            decision = gates.client_allowed(self.policy, row["client"])
            if decision:
                continue
            reason = "the provider's policy does not accept requests from this client"
            await self.ncall(row["neg_id"], "decline", code=DeclineCode.UNTRUSTED_CLIENT.value, reason=reason)
            self.store.audit("auto_decline", row["neg_id"], False, decision.reasons, client=row["client"])
            row["state"] = State.DECLINED.value
            declined.append({"neg_id": row["neg_id"], "client": row["client"], "code": decision.code,
                             "why": list(decision.reasons)})
        return declined

    @guard
    async def status(self) -> dict[str, Any]:
        rows, errors = await self.list_all()
        declined = await self.enforce_client_policy(rows)
        items = []
        for row in rows:
            state = row.get("state", "")
            hint = self.next_step(row["my_role"], state)
            items.append({**row, "hours_left": self._hours_left(row.get("deadline_at")), "next": hint,
                          "needs_action": not hint.startswith(("waiting", "closed", "agreement"))})
        items.sort(key=lambda r: (not r["needs_action"], r["hours_left"] if r["hours_left"] is not None else 1e9))
        result: dict[str, Any] = {"agent_id": self.me, "role": self.role, "now": self.clock.now().isoformat(),
                                  "negotiations": items, "exchange_errors": errors}
        if self.role == "client":
            result["unposed_drafts"] = [
                {"neg_id": d["neg_id"], "provider": d["provider"], "title": d["title"],
                 "sealed": self.store.seal(d["neg_id"], 1) is not None} for d in self.store.drafts("draft")]
        else:
            result["auto_declined"] = declined
        return result

    def my_policy(self) -> dict[str, Any]:
        result = {"agent_id": self.me, "role": self.role, "policy": self.policy.model_dump(mode="json"),
                  "exchanges": [e.exchange_id for e in self.config.exchanges],
                  "executors": [e.model_dump() for e in self.config.executors],
                  "library_configured": self.library_target is not None,
                  "lean_author_configured": "lean_author" in self.config.backends,
                  "my_lean_dir": relative_dir(self.me, self.area)}
        if self.policy.release_ceiling is not None:
            result["release_ceiling_help"] = ceiling_help("<candidate module>", self.policy.release_ceiling)
        return result

    def ceiling_view(self, neg_id: str, round_: int) -> dict[str, Any] | None:
        """Provider: the owner's release ceiling and where this round's proof must live."""
        ceiling = self.policy.release_ceiling
        if ceiling is None:
            return None
        module = candidate_module(self.me, neg_id, round_)
        return {"english": ceiling.english, "declaration": ceiling.declaration, "module": ceiling.module,
                "proof": proof_name(module), "side_module": side_module(module),
                "side_module_path": module_path(side_module(module)), "how": ceiling_help(module, ceiling)}

    async def cards(self, query: str = "", family: str = "", exchange: str = "") -> dict[str, AgentCard]:
        endpoints = [self.endpoint(exchange)] if exchange else self.config.exchanges
        merged: dict[str, AgentCard] = {}
        for endpoint in endpoints:
            try:
                result = await self.xcall(endpoint, "list_providers", query=query, family=family)
            except ToolError:
                continue
            for data in result.get("providers", []):
                card = AgentCard.model_validate(data)
                refs = card.exchanges or [ExchangeRef(exchange_id=endpoint.exchange_id, url=endpoint.url)]
                if card.agent_id in merged:
                    known = {r.exchange_id for r in merged[card.agent_id].exchanges}
                    refs = merged[card.agent_id].exchanges + [r for r in refs if r.exchange_id not in known]
                merged[card.agent_id] = card.model_copy(update={"exchanges": refs})
        return merged

    async def card(self, provider: str) -> AgentCard:
        merged: AgentCard | None = None
        for endpoint in self.config.exchanges:
            try:
                card = AgentCard.model_validate(await self.xcall(endpoint, "get_card", agent_id=provider))
            except ToolError:
                continue
            refs = card.exchanges or [ExchangeRef(exchange_id=endpoint.exchange_id, url=endpoint.url)]
            if merged is not None:
                known = {r.exchange_id for r in merged.exchanges}
                refs = merged.exchanges + [r for r in refs if r.exchange_id not in known]
            merged = card.model_copy(update={"exchanges": refs})
        if merged is None:
            raise ToolError(f"provider {provider!r} has no card on any configured exchange "
                            f"{[e.exchange_id for e in self.config.exchanges]}")
        return merged

    @guard
    async def find_providers(self, query: str, family: str, exchange: str) -> dict[str, Any]:
        out = []
        for card in (await self.cards(query, family, exchange)).values():
            choice = gates.choose_exchange(card, self.policy, self.config.exchanges)
            out.append({**card.model_dump(mode="json"),
                        "usable_exchange": choice.exchange_id if choice else None,
                        "trusted_executors": [e.executor_id for e in card.executors
                                              if e.executor_id in self.policy.trusted_executors]})
        return {"providers": out}

    @guard
    async def get_negotiation(self, neg_id: str) -> dict[str, Any]:
        neg = await self.negotiation(neg_id)
        result = self.summary(neg)
        result["next"] = self.next_step(self.role_in(neg), neg.state)
        purpose = "verify" if self.role_in(neg) == "client" else "self_check"
        result["local_receipts"] = [
            {"round": r["round"], "kind": r["kind"], "passed": bool(r["ok"]), "package_sha256": r["package_sha256"],
             "spec_source_sha256": r["spec_source_sha256"], "at": r["created_at"]}
            for r in self.store.receipts_for(neg_id, purpose)]
        if self.role_in(neg) == "client" and neg.state in (State.PROPOSED, State.REVIEWING):
            try:
                decision, _, _ = await self.accept_decision(neg)
                result["accept_gate"] = {"allowed": decision.allowed, "unmet": list(decision.reasons)}
            except ToolError as error:
                result["accept_gate"] = {"allowed": False, "unmet": [str(error)]}
            module = spec_module(self.me, neg_id, neg.spec_version + 1)
            result["counter_spec"] = {"version": neg.spec_version + 1, "module": module,
                                      "declaration": f"{module}.specification", "path": module_path(module)}
        if self.role_in(neg) == "provider" and (view := self.ceiling_view(neg_id, neg.round + 1)) is not None:
            result["release_ceiling"] = view
            result["local_receipts"] += [
                {"round": r["round"], "kind": r["kind"], "passed": bool(r["ok"]), "package_sha256": r["package_sha256"],
                 "ceiling_sha256": r["spec_source_sha256"], "at": r["created_at"]}
                for r in self.store.receipts_for(neg_id, "ceiling")]
        return result

    @guard
    async def fetch_spec(self, neg_id: str, version: int | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id)
        spec = Spec.model_validate(await self.ncall(neg_id, "fetch_spec", version=version))
        result = spec.model_dump(mode="json")
        result["digest_ok"] = digest(spec.source) == spec.source_sha256
        if self.role_in(neg) == "client":
            own = self.store.seal(neg_id, spec.version)
            result["matches_your_seal"] = bool(own and own.source_sha256 == spec.source_sha256)
        return result

    @guard
    async def fetch_package(self, neg_id: str, round_: int | None) -> dict[str, Any]:
        await self.negotiation(neg_id)
        fetched = await self.ncall(neg_id, "fetch_package", round=round_)
        package = Package.model_validate(fetched["package"])
        return {**fetched, "digest_ok": digest(package) == fetched.get("package_sha256")}

    @guard
    async def send_message(self, neg_id: str, text: str) -> dict[str, Any]:
        return await self.ncall(neg_id, "send_message", text=text)

    @guard
    async def withdraw(self, neg_id: str, reason: str) -> dict[str, Any]:
        result = await self.ncall(neg_id, "withdraw", reason=reason)
        self.store.audit("withdraw", neg_id, True, (), reason=reason)
        return result

    @guard
    async def close_agreement(self, neg_id: str, reason: str) -> dict[str, Any]:
        result = await self.ncall(neg_id, "close_agreement", reason=reason)
        self.store.audit("close_agreement", neg_id, True, (), reason=reason)
        return result

    @guard
    async def request_human_review(self, neg_id: str, summary: str, extend_days: float) -> dict[str, Any]:
        if self.policy.require_human_review == "never":
            self.store.audit("request_human_review", neg_id, False, ("policy.require_human_review is never",))
            raise ToolError("your owner's policy is require_human_review = never: no human reviews "
                            "negotiations, so a review would never be decided. Decide yourself, within your "
                            "policy and the gateway's checks.")
        result = await self.ncall(neg_id, "request_human_review", summary=summary, extend_days=extend_days)
        self.store.audit("request_human_review", neg_id, True, (), summary=summary)
        return {"review": result, "next": "a human decides with `pxc review approve|reject`; "
                                          "call wait_for_update to be woken by the decision"}

    @guard
    async def wait_for_update(self, timeout_s: float | None) -> dict[str, Any]:
        timeout = min(max(self.config.poll_timeout_s if timeout_s is None else timeout_s, 0), 50)

        async def poll(endpoint: ExchangeEndpoint) -> tuple[ExchangeEndpoint, Any]:
            return endpoint, await self.xcall(endpoint, "wait_events", after=self.store.cursor(endpoint.exchange_id),
                                              timeout_s=timeout, limit=100)

        tasks = [asyncio.create_task(poll(e)) for e in self.config.exchanges]
        pending = set(tasks)
        try:
            while pending:
                done, pending = await asyncio.wait(pending, return_when=asyncio.FIRST_COMPLETED)
                if any(not task.cancelled() and (task.exception() or task.result()[1].get("events")) for task in done):
                    break
        finally:
            for task in pending:
                task.cancel()
            results = await asyncio.gather(*tasks, return_exceptions=True)
        events, errors = [], []
        for item in results:
            if isinstance(item, asyncio.CancelledError):
                continue
            if isinstance(item, BaseException):
                errors.append(str(item))
                continue
            endpoint, result = item
            for event in result.get("events", []):
                events.append({"exchange_id": endpoint.exchange_id, **{k: event.get(k) for k in
                               ("event_id", "neg_id", "kind", "actor", "data", "at")}})
            if result.get("last_event_id") is not None:
                self.store.set_cursor(endpoint.exchange_id, int(result["last_event_id"]))
        return {"events": events, "errors": errors,
                "next": "call status or get_negotiation for the negotiations named above" if events
                else "nothing new; call wait_for_update again or check status"}

    @guard
    async def library_search(self, query: str, family: str, kind: str = "") -> dict[str, Any]:
        return await self.lcall("library_search", query=query, family=family, kind=kind or None)

    @guard
    async def library_get(self, entry_id: str) -> dict[str, Any]:
        return await self.lcall("library_get", entry_id=entry_id)

    @guard
    async def library_properties(self, family: str) -> dict[str, Any]:
        return await self.lcall("library_properties", family=family)

    @guard
    async def library_submit(self, entry: dict[str, Any], lean_text: str | None) -> dict[str, Any]:
        return await self.lcall("library_submit", auth=True, entry=entry, lean_text=lean_text)

    @guard
    async def library_submission(self, submission_id: str) -> dict[str, Any]:
        return await self.lcall("library_submission", submission_id=submission_id)

    @guard
    async def lean_write(self, path: str, text: str) -> dict[str, Any]:
        rel = normalize_own_path(self.me, self.area, path)
        await asyncio.to_thread(self.lean.materialize, self.me, self.area, {rel: text})
        return {"path": rel, "module": rel.removesuffix(".lean").replace("/", "."), "chars": len(text)}

    @guard
    async def lean_compile(self, module: str) -> dict[str, Any]:
        if module.endswith(".lean"):
            module = normalize_own_path(self.me, self.area, module).removesuffix(".lean").replace("/", ".")
        prefix = module_prefix(self.me, self.area) + "."
        if not module.startswith(prefix):
            raise ToolError(f"lean_compile only compiles your own modules ({prefix}*)")
        result = await asyncio.to_thread(self.lean.compile, module)
        return {"ok": result.ok, "module": result.module, "diagnostics": _clip(result.diagnostics),
                "duration_s": result.duration_s}

    @guard
    async def delegate_authoring(self, neg_id: str, brief: str) -> dict[str, Any]:
        backend_config = self.config.backends.get("lean_author")
        if backend_config is None:
            raise ToolError("no lean_author backend is configured; author the Lean yourself with lean_write")
        if backend_config.kind not in registered_backends():
            _import_backends()
        context = await self._authoring_context(neg_id)
        key = f"{self.me}:{neg_id}:lean_author"
        self.workspace.mkdir(parents=True, exist_ok=True)
        request = TurnRequest(role="lean_author", session_key=key, prompt=f"{brief.strip()}\n\n{context['text']}",
                              workspace=self.workspace, resume_session_id=self.store.session(key),
                              model=backend_config.model, timeout_s=backend_config.timeout_s,
                              extra={"agent_id": self.me, "neg_id": neg_id, "area": self.area,
                                     "target_module": context["module"], "lean": self.lean,
                                     "secret_env": sorted({e.token_env for e in self.config.exchanges}
                                                          | {executor_token_env(self.me, x.executor_id)
                                                             for x in self.config.executors}
                                                          | {library_token_env(self.me)})})
        try:
            result = await make_backend(backend_config).run_turn(request)
        except KeyError as error:
            raise ToolError(f"lean_author backend {backend_config.kind!r} is not available: {error}") from error
        except Exception as error:
            result = TurnResult(ok=False, session_id=None, final_text="", error=f"{type(error).__name__}: {error}")
        if result.session_id:
            self.store.set_session(key, result.session_id)
        self.store.audit("delegate_authoring", neg_id, result.ok, [result.error] if result.error else [],
                         backend=backend_config.kind)
        follow = "seal_requirements" if self.role == "client" else "build_package, then self_check"
        return {"ok": result.ok, "final_text": _clip(result.final_text), "error": result.error,
                "target_module": context["module"], "next": f"lean_compile the target module, then {follow}"}

    async def _authoring_context(self, neg_id: str) -> dict[str, str]:
        if self.role == "client":
            draft = self.store.draft(neg_id)
            if draft and draft["status"] == "draft":
                version, english = 1, draft["english"]
            else:
                neg = await self.negotiation(neg_id, "client")
                version, english = neg.spec_version + 1, neg.specs[-1].english
            module = spec_module(self.me, neg_id, version)
            text = (f"Write the requester specification module `{module}` at `{module_path(module)}` "
                    f"(your workspace path `mine/{module_path(module).rsplit('/', 1)[1]}`). It must define "
                    f"`{module}.specification`. Requirements in English:\n{english}\nWrite only below "
                    f"{relative_dir(self.me, 'Requests')}/; no `sorry`.")
            return {"module": module, "text": text}
        neg = await self.negotiation(neg_id, "provider")
        spec = neg.specs[-1]
        module = candidate_module(self.me, neg_id, neg.round + 1)
        text = (f"Write the candidate package module `{module}` at `{module_path(module)}` (workspace path "
                f"`mine/{module_path(module).rsplit('/', 1)[1]}`), with `bundle` and `certificate` "
                f"declarations, so that it satisfies the client's sealed specification "
                f"`{spec.source.declaration}` (file `{module_path(spec.source.module)}`). Client's English:\n"
                f"{spec.english}\nWrite only below {relative_dir(self.me, 'Candidates')}/; no `sorry`, no axioms.")
        if self.policy.release_ceiling is not None:
            text += "\n" + ceiling_help(module, self.policy.release_ceiling)
        return {"module": module, "text": text}

    @guard
    async def decline(self, neg_id: str, code: str, reason: str) -> dict[str, Any]:
        neg = await self.negotiation(neg_id)
        decision = gates.can_decline(self.policy, role=self.role_in(neg), client=neg.client, code=code)
        self.store.audit("decline", neg_id, decision.allowed, decision.reasons, code=code, reason=reason)
        if not decision:
            raise ToolError(decision.explain("decline"))
        return await self.ncall(neg_id, "decline", code=code, reason=reason)

    @guard
    async def draft_spec(self, provider: str, title: str, english: str, library_entry: str | None,
                         params: dict[str, Any] | None, lean_text: str | None) -> dict[str, Any]:
        check_agent_id(provider)
        family = gates.family_of(library_entry)
        if library_entry and not gates.family_allowed(self.policy, family):
            self.store.audit("draft_spec", None, False, [f"family {family!r} not allowed"], entry=library_entry)
            raise ToolError(f"family {family!r} is not in policy.allowed_families {self.policy.allowed_families}")
        neg_id = new_neg_id()
        self.store.create_draft(neg_id, provider, title, english)
        module = spec_module(self.me, neg_id, 1)
        result: dict[str, Any] = {"neg_id": neg_id, "spec_version": 1, "module": module,
                                  "declaration": f"{module}.specification", "path": module_path(module)}
        if library_entry or lean_text is not None:
            try:
                result.update(await self._seal_version(neg_id, 1, english, lean_text, library_entry, params))
            except (ToolError, LeanError, PlacementError, ValueError) as error:
                raise ToolError(f"draft {neg_id} was created but not sealed ({error}). Fix the spec and call "
                                f"seal_requirements(neg_id={neg_id!r}).") from error
            result["next"] = "pose_problem(neg_id)"
        else:
            result["next"] = (f"write {module_path(module)} (in your workspace: mine/"
                              f"{module_path(module).rsplit('/', 1)[1]}) defining `specification`, via your "
                              "editor, lean_write or delegate_authoring; then seal_requirements(neg_id)")
        return result

    @guard
    async def seal_requirements(self, neg_id: str, lean_text: str | None, library_entry: str | None,
                                params: dict[str, Any] | None) -> dict[str, Any]:
        draft = self.store.draft(neg_id)
        if draft and draft["status"] == "draft":
            version, english = 1, draft["english"]
        else:
            neg = await self.negotiation(neg_id, "client")
            version, english = neg.spec_version + 1, ""
        existing = self.store.seal(neg_id, version)
        if existing and existing.posted:
            raise ToolError(f"spec v{version} of {neg_id} is already on the exchange and cannot change")
        result = await self._seal_version(neg_id, version, english, lean_text, library_entry, params)
        result["next"] = "pose_problem(neg_id)" if version == 1 else "counter(neg_id, english, new_spec=true)"
        return result

    async def _seal_version(self, neg_id: str, version: int, english: str, lean_text: str | None,
                            library_entry: str | None, params: dict[str, Any] | None) -> dict[str, Any]:
        module = spec_module(self.me, neg_id, version)
        if params is not None and not library_entry:
            previous = self.store.seal(neg_id, version - 1) if version > 1 else None
            if previous is None or previous.library is None:
                raise ToolError("params need a library_entry (the previous version is not a library spec)")
            library_entry = previous.library.entry_id
        if not library_entry and self.config.lean == "none":
            raise ToolError('this gateway runs without Lean (lean = "none"), so it cannot seal a hand-written '
                            "spec: find a library entry with library_search and pass it as library_entry")
        if library_entry:
            if lean_text is not None:
                raise ToolError("pass either library_entry/params or lean_text, not both")
            if not gates.family_allowed(self.policy, gates.family_of(library_entry)):
                raise ToolError(f"family of {library_entry!r} is not in policy.allowed_families")
            result = await self.lcall("library_instantiate", entry_id=library_entry, params=params or {},
                                      client=self.me, neg_id=neg_id, spec_version=version)
            source = SpecSource.model_validate(result["spec_source"])
            if source.module != module:
                raise ToolError(f"library placed the spec at {source.module}, expected {module}")
            check_paths(self.me, "Requests", list(source.files))
            await asyncio.to_thread(self.lean.materialize, self.me, "Requests", source.files)
        else:
            if lean_text is not None:
                if not lean_text.strip():
                    raise ToolError("lean_text is empty")
                await asyncio.to_thread(self.lean.materialize, self.me, "Requests", {module_path(module): lean_text})
            files = collect_own(self.lean, self.me, "Requests", f"{neg_token(neg_id)}V{version}")
            if module_path(module) not in files:
                raise ToolError(f"{module_path(module)} does not exist yet: write it (or pass lean_text, or "
                                "a library_entry) before sealing")
            source = SpecSource(module=module, declaration=f"{module}.specification", files=files)
        source_sha = digest(source)
        seal: SealResult | None = None
        no_lean = self.config.lean == "none"
        compiled = None if no_lean else await asyncio.to_thread(self.lean.compile, source.module)
        problem = "" if compiled is None or compiled.ok else _clip(compiled.diagnostics, 4000)
        if compiled is not None and compiled.ok:
            try:
                seal = await asyncio.to_thread(self.lean.seal_spec, source.module, source.declaration,
                                               self._seal_path(neg_id, version, "self"))
            except LeanError as error:
                problem = str(error)
        if seal is None and source.library is None:
            self.store.audit("seal", neg_id, False, [problem], spec_version=version)
            raise ToolError(f"spec v{version} did not compile or seal; fix it and call seal_requirements again:\n"
                            f"{problem}")
        if source.library is None:
            # keep: A hand-written spec must be about the data the executor actually runs on (decided at compile time).
            fmt = await asyncio.to_thread(self.lean.check_spec_format, source.module, source.declaration)
            if not fmt.ok:
                self.store.audit("seal", neg_id, False, ["not on the executor's data format"], spec_version=version)
                raise ToolError(f"spec v{version} is not stated over the executor's data format, so no package "
                                f"for it could be run: {SPEC_FORMAT_HELP}\n{_clip(fmt.diagnostics, 2000)}")
        self.store.put_seal(neg_id, version, "self", source, source_sha, seal, english)
        self.store.audit("seal", neg_id, True, (), spec_version=version, source_sha256=source_sha,
                         seal_sha256=seal.sha256 if seal else None)
        out: dict[str, Any] = {"neg_id": neg_id, "spec_version": version, "module": source.module,
                               "declaration": source.declaration, "files": sorted(source.files),
                               "source_sha256": source_sha, "seal_sha256": seal.sha256 if seal else None,
                               "library": source.library.model_dump() if source.library else None}
        if no_lean:
            out["note"] = ('no local Lean (lean = "none"): a package for this spec is accepted only when the '
                           "trusted library vouches for it")
        elif seal is None:
            out["warning"] = ("this library spec could not be sealed locally; packages for it can only be "
                              f"accepted through the library-trust rule ({problem})")
        return out

    @guard
    async def pose_problem(self, neg_id: str, respond_days: float | None, exchange: str) -> dict[str, Any]:
        draft = self.store.draft(neg_id)
        if draft is None:
            raise ToolError(f"no draft {neg_id}: call draft_spec first")
        if draft["status"] != "draft":
            raise ToolError(f"{neg_id} was already posed on {draft['exchange_id']}")
        sealed = self.store.seal(neg_id, 1)
        if sealed is None:
            raise ToolError(f"{neg_id} is not sealed yet: call seal_requirements first")
        card = await self.card(draft["provider"])
        if exchange:
            choice = self.endpoint(exchange)
            if exchange not in {r.exchange_id for r in card.exchanges}:
                raise ToolError(f"provider {card.agent_id} does not list exchange {exchange!r}; it lists "
                                f"{[r.exchange_id for r in card.exchanges]}")
        else:
            choice = gates.choose_exchange(card, self.policy, self.config.exchanges)
        if choice is None:
            reason = (f"no exchange in common: provider lists {[r.exchange_id for r in card.exchanges]}, you are "
                      f"configured for {[e.exchange_id for e in self.config.exchanges]}")
            self.store.audit("pose_problem", neg_id, False, [reason])
            raise ToolError(reason)
        data = await self.xcall(choice, "pose_problem", provider=draft["provider"], title=draft["title"],
                                english=draft["english"], spec_source=sealed.source.model_dump(mode="json"),
                                seal_sha256=sealed.seal.sha256 if sealed.seal else None,
                                respond_days=respond_days or self.policy.deadlines.provider_respond_days,
                                neg_id=neg_id)
        neg = Negotiation.model_validate(data)
        self.store.remember(neg_id, choice.exchange_id, "client", authoritative=True)
        self.store.mark_posed(neg_id, choice.exchange_id)
        if neg.specs[-1].source_sha256 != sealed.source_sha256:
            self.store.audit("pose_problem", neg_id, False, ["exchange recorded a different spec digest"])
            raise ToolError("the exchange recorded a spec digest different from yours; do not continue on it")
        self.store.mark_seal_posted(neg_id, 1)
        self.store.audit("pose_problem", neg_id, True, (), exchange_id=choice.exchange_id)
        return {"neg_id": neg_id, "exchange_id": choice.exchange_id, "state": neg.state,
                "deadline_at": neg.deadline_at, "next": "wait_for_update until the provider proposes or declines"}

    async def _verified_package(self, neg: Negotiation, round_: int) -> tuple[Package, str, ExecutorRef | None, Any]:
        """Fetch a proposal's package and confirm its digest locally against the exchange record."""
        proposal = next((p for p in neg.proposals if p.round == round_), None)
        if proposal is None:
            raise ToolError(f"{neg.neg_id} has no proposal round {round_} (latest is {neg.round})")
        fetched = await self.ncall(neg.neg_id, "fetch_package", round=round_)
        package = Package.model_validate(fetched["package"])
        sha = digest(package)
        claimed = {proposal.package_sha256, fetched.get("package_sha256")}
        if claimed != {sha}:
            reason = (f"package digest mismatch for round {round_}: the files hash to {sha}, the exchange "
                      f"recorded {sorted(x for x in claimed if x)}; the package was tampered with")
            self.store.audit("package_digest", neg.neg_id, False, [reason], round=round_)
            raise ToolError(reason)
        executor = ExecutorRef.model_validate(fetched["executor"]) if fetched.get("executor") else None
        if executor != proposal.executor:
            raise ToolError("the executor in the package record differs from the proposal's executor")
        return package, sha, executor, proposal

    def _own_seal(self, neg: Negotiation) -> StoredSeal:
        posted = self.store.latest_posted_version(neg.neg_id)
        if posted and neg.spec_version < posted:
            reason = f"the exchange reports spec v{neg.spec_version}, but you already posted v{posted}"
            self.store.audit("spec_version", neg.neg_id, False, [reason])
            raise ToolError(reason)
        stored = self.store.seal(neg.neg_id, neg.spec_version)
        if stored is None:
            raise ToolError(f"you hold no seal for spec v{neg.spec_version} of {neg.neg_id}; only specs sealed by "
                            "this gateway can be verified or accepted")
        spec = next((s for s in neg.specs if s.version == neg.spec_version), None)
        if spec is None or spec.source_sha256 != stored.source_sha256:
            reason = f"the exchange's spec v{neg.spec_version} differs from the one you sealed"
            self.store.audit("spec_digest", neg.neg_id, False, [reason])
            raise ToolError(reason)
        return stored

    @guard
    async def verify_proposal(self, neg_id: str, round_: int | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "client")
        if neg.round == 0:
            raise ToolError(f"{neg_id} has no proposal yet")
        round_ = round_ or neg.round
        package, sha, _, _ = await self._verified_package(neg, round_)
        stored = self._own_seal(neg)
        notes: list[str] = []
        receipt: CheckReceipt | None = None
        if stored.library is not None:
            trusted, how = await self.library_trusted_sha(stored.library, self.me, neg_id, neg.spec_version,
                                                          neg.provider, round_)
            if trusted == sha:
                now = self.clock.now()
                receipt = CheckReceipt(kind="library-trust", ok=True, request_satisfied=True, package_sha256=sha,
                                       spec_seal_sha256=None, spec_source_sha256=stored.source_sha256,
                                       report={"library_id": stored.library.library_id,
                                               "entry_id": stored.library.entry_id, "params": stored.library.params,
                                               "trusted_package_sha256": trusted, "how": how},
                                       started_at=now, finished_at=now)
            else:
                notes.append(f"library-trust rule does not apply: {how if trusted is None else 'digest differs'}")
        if receipt is None:
            if self.config.lean == "none":
                self.store.audit("verify_proposal", neg_id, False, ["no local Lean", *notes], round=round_,
                                 package_sha256=sha)
                raise ToolError('this gateway runs without Lean (lean = "none") and the trusted library does not '
                                "vouch for this package (" + "; ".join(notes) + "). Counter asking for the "
                                "library's reference package (propose_library), or decline.")
            if stored.seal is None:
                raise ToolError("no local seal for this spec and the library-trust rule does not apply: "
                                + "; ".join(notes))
            check_paths(neg.provider, "Candidates", list(package.files))
            await asyncio.to_thread(place_verified, self.lean, neg.provider, "Candidates", package.files)
            receipt = await asyncio.to_thread(self.lean.check_request, package, sha, stored.seal,
                                              stored.source_sha256, self.policy.max_verify_seconds)
            assert_unchanged(self.lean, neg.provider, "Candidates", package.files)
            bound = (receipt.package_sha256, receipt.spec_source_sha256, receipt.spec_seal_sha256)
            if bound != (sha, stored.source_sha256, stored.seal.sha256):
                raise ToolError(f"the Lean toolkit returned a receipt bound to other digests {bound}")
        self.store.add_receipt("verify", neg_id, round_, receipt)
        passed = receipt.ok and receipt.request_satisfied
        self.store.audit("verify_proposal", neg_id, passed, [] if passed else [receipt.error or "not satisfied"],
                         round=round_, package_sha256=sha, kind=receipt.kind)
        result: dict[str, Any] = {"neg_id": neg_id, "round": round_, "package_sha256": sha, "passed": passed,
                                  "receipt": receipt_view(receipt), "notes": notes}
        if round_ == neg.round:
            decision, _, _ = await self.accept_decision(neg)
            result["accept_gate"] = {"allowed": decision.allowed, "unmet": list(decision.reasons)}
            if self.policy.acceptance is not None:
                result["acceptance"] = await self.acceptance_report(neg_id, package, sha, stored)
        result["next"] = ("accept (if accept_gate allows) or request_human_review" if passed
                          else "the package does not meet your spec: counter with what is missing, or decline "
                               "with code unsatisfied")
        return result

    async def accept_decision(self, neg: Negotiation) -> tuple[gates.Decision, str, int]:
        package, sha, executor, proposal = await self._verified_package(neg, neg.round)
        stored = self._own_seal(neg)
        assumptions = package.manifest.get("assumptions") or []
        decision = gates.can_accept(
            self.policy, package_sha256=sha, spec_source_sha256=stored.source_sha256,
            receipts=self.store.receipts("verify", sha, stored.source_sha256), executor=executor,
            reviews=neg.reviews, proposal_at=proposal.at, known_executors=self.config.executors,
            assumptions=[str(a) for a in assumptions] if isinstance(assumptions, list) else [str(assumptions)])
        if self.policy.acceptance is not None:
            self.__dict__.setdefault("_providers", {})[neg.neg_id] = neg.provider
            extra = await self._acceptance_reasons(neg.neg_id, package, sha, stored)
            if extra:
                decision = gates.Decision(False, tuple(decision.reasons) + tuple(extra), evidence=decision.evidence)
        return decision, sha, neg.round

    def _provider_of(self, neg_id: str) -> str:
        return self.__dict__.setdefault("_providers", {})[neg_id]

    def _regression_path(self, neg_id: str) -> Path:
        return self.config.state_dir / "regression" / f"{neg_id}.json"

    def regression_cases(self, neg_id: str) -> list[OwnerCase]:
        path = self._regression_path(neg_id)
        if not path.is_file():
            return []
        return [OwnerCase.model_validate(c) for c in json.loads(path.read_text())]

    def add_regression_case(self, neg_id: str, case: OwnerCase) -> dict[str, Any]:
        """Every counterexample and wrong output joins the negotiation's regression set; a later package that
        fails any of them is refused at accept (and reported by verify_proposal)."""
        cases = [c for c in self.regression_cases(neg_id) if c.case_id != case.case_id] + [case]
        path = self._regression_path(neg_id)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps([c.model_dump(mode="json") for c in cases], indent=1) + "\n")
        self.store.audit("regression", neg_id, True, (), case_id=case.case_id)
        return {"neg_id": neg_id, "regression_cases": [c.case_id for c in cases]}

    async def acceptance_report(self, neg_id: str, package: Package, sha: str, stored: StoredSeal) -> dict[str, Any]:
        """J2 and J3 results for this package against the owner's acceptance condition (cached)."""
        cond = self.policy.acceptance
        assert cond is not None
        cache = self.__dict__.setdefault("_acceptance_cache", {})
        key_j2 = ("j2", stored.source_sha256, tuple(cond.properties))
        if key_j2 not in cache:
            done = await asyncio.to_thread(self.lean.check_adequacy, stored.source.module, stored.source.declaration,
                                           list(cond.properties))
            cache[key_j2] = {"ok": done.ok, "diagnostics": _clip(done.diagnostics, 1500) if not done.ok else ""}
        cases = list(cond.cases) + self.regression_cases(neg_id)
        key_j3 = ("j3", sha, digest([c.model_dump(mode="json") for c in cases]))
        if key_j3 not in cache:
            results = []
            if package.entrypoint is not None:
                check_paths(self._provider_of(neg_id), "Candidates", list(package.files))
                await asyncio.to_thread(place_verified, self.lean, self._provider_of(neg_id), "Candidates",
                                        package.files)
            for c in cases:
                if package.entrypoint is None:
                    results.append({"case_id": c.case_id, "ok": False, "got": {"error": "package has no entrypoint"}})
                    continue
                run = await asyncio.to_thread(self.lean.run_entrypoint, package.entrypoint, json.dumps(c.stdin))
                try:
                    got = json.loads(run.stdout.strip().splitlines()[-1]) if run.ok else {"error": run.stderr[-500:]}
                except (json.JSONDecodeError, IndexError):
                    got = {"error": "unparseable output: " + run.stdout[-300:]}
                results.append({"case_id": c.case_id, "ok": got == c.expected, "expected": c.expected, "got": got})
            cache[key_j3] = {"ok": all(r["ok"] for r in results), "cases": results}
        return {"j2_adequate": cache[key_j2], "j3_cases": cache[key_j3]}

    async def _acceptance_reasons(self, neg_id: str, package: Package, sha: str, stored: StoredSeal) -> list[str]:
        report = await self.acceptance_report(neg_id, package, sha, stored)
        reasons = []
        if not report["j2_adequate"]["ok"]:
            reasons.append("J2: your sealed spec does not imply your owner's acceptance condition "
                           f"{self.policy.acceptance.properties}; counter with a spec that includes them. "
                           + report["j2_adequate"]["diagnostics"])
        wrong = [r for r in report["j3_cases"]["cases"] if not r["ok"]]
        if wrong:
            reasons.append("J3: the package gives wrong outputs on your owner's cases or regression set: "
                           + "; ".join(f"{r['case_id']}: expected {r.get('expected')}, got {r['got']}" for r in wrong))
        return reasons

    @guard
    async def accept(self, neg_id: str) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "client")
        if neg.state not in (State.PROPOSED, State.REVIEWING):
            raise ToolError(f"{neg_id} is {neg.state}; accept needs a proposal (proposed or reviewing)")
        decision, sha, round_ = await self.accept_decision(neg)
        self.store.audit("accept", neg_id, decision.allowed, decision.reasons, round=round_, package_sha256=sha,
                         evidence=decision.evidence.kind if decision.evidence else None)
        if not decision:
            raise ToolError(decision.explain("accept"))
        result = Negotiation.model_validate(await self.ncall(neg_id, "accept", round=round_, package_sha256=sha))
        return {"neg_id": neg_id, "state": result.state, "agreement": result.agreement.model_dump(mode="json")
                if result.agreement else None, "evidence": decision.evidence.kind if decision.evidence else None,
                "next": "the agreed executor runs the package; submit your inputs to it"}

    @guard
    async def counter(self, neg_id: str, english: str, new_spec: bool, lean_text: str | None,
                      library_entry: str | None, params: dict[str, Any] | None,
                      respond_days: float | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "client")
        if neg.state not in (State.PROPOSED, State.REVIEWING):
            raise ToolError(f"{neg_id} is {neg.state}; counter needs a proposal (proposed or reviewing)")
        version = neg.spec_version + 1
        if lean_text is not None or library_entry or params is not None:
            if (existing := self.store.seal(neg_id, version)) and existing.posted:
                raise ToolError(f"spec v{version} is already posted")
            await self._seal_version(neg_id, version, english, lean_text, library_entry, params)
            new_spec = True
        arguments: dict[str, Any] = {"english": english,
                                     "respond_days": respond_days or self.policy.deadlines.provider_respond_days}
        stored = None
        if new_spec:
            stored = self.store.seal(neg_id, version)
            if stored is None or stored.posted:
                raise ToolError(f"no unposted seal for spec v{version}: call seal_requirements first")
            arguments |= {"spec_source": stored.source.model_dump(mode="json"),
                          "seal_sha256": stored.seal.sha256 if stored.seal else None}
        result = Negotiation.model_validate(await self.ncall(neg_id, "counter", **arguments))
        if stored is not None:
            if result.spec_version != version or result.specs[-1].source_sha256 != stored.source_sha256:
                self.store.audit("counter", neg_id, False, ["exchange recorded a different spec"])
                raise ToolError("the exchange recorded a different spec than the one you sealed")
            self.store.mark_seal_posted(neg_id, version)
        self.store.audit("counter", neg_id, True, (), new_spec=new_spec, spec_version=result.spec_version)
        return {"neg_id": neg_id, "state": result.state, "spec_version": result.spec_version,
                "deadline_at": result.deadline_at, "next": "wait_for_update for the provider's answer"}

    @guard
    async def publish_card(self, display_name: str, description: str) -> dict[str, Any]:
        card = AgentCard(agent_id=self.me, display_name=display_name, description=description,
                         families=self.policy.allowed_families or [],
                         exchanges=[ExchangeRef(exchange_id=e.exchange_id, url=e.url) for e in self.config.exchanges],
                         executors=[e for e in self.config.executors if e.executor_id in self.policy.trusted_executors],
                         libraries=list(self.policy.trusted_libraries), data_schema=self.policy.data_schema,
                         release_ceiling=self.policy.release_ceiling)
        results = {}
        for endpoint in self.config.exchanges:
            await self.xcall(endpoint, "register_provider", card=card.model_dump(mode="json"))
            results[endpoint.exchange_id] = "registered"
        return {"card": card.model_dump(mode="json"), "exchanges": results}

    def _require_open(self, neg: Negotiation) -> None:
        if neg.state not in (State.POSED, State.COUNTERED):
            raise ToolError(f"{neg.neg_id} is {neg.state}; the provider acts only in posed or countered")

    def _require_client_allowed(self, neg: Negotiation, action: str) -> None:
        decision = gates.client_allowed(self.policy, neg.client)
        if not decision:
            self.store.audit(action, neg.neg_id, False, decision.reasons, client=neg.client)
            raise ToolError(decision.explain(action) + "\nDecline with code untrusted_client.")

    @guard
    async def list_requests(self) -> dict[str, Any]:
        rows, errors = await self.list_all(role="provider")
        declined = await self.enforce_client_policy(rows)
        requests, waiting = [], []
        for row in rows:
            if row.get("provider") != self.me:
                continue
            if row.get("state") not in (State.POSED, State.COUNTERED):
                waiting.append({k: row.get(k) for k in ("neg_id", "client", "title", "state", "deadline_at")})
                continue
            neg = await self.negotiation(row["neg_id"], "provider")
            spec, family = neg.specs[-1], self._family(neg)
            module = candidate_module(self.me, neg.neg_id, neg.round + 1)
            requests.append({
                "neg_id": neg.neg_id, "client": neg.client, "title": neg.title, "state": neg.state,
                "exchange_id": neg.exchange_id, "deadline_at": neg.deadline_at,
                "hours_left": self._hours_left(neg.deadline_at), "spec_version": spec.version,
                "english": spec.english, "spec_module": spec.source.module, "spec_declaration": spec.source.declaration,
                "library": spec.source.library.model_dump() if spec.source.library else None, "family": family,
                "family_allowed": gates.family_allowed(self.policy, family), "next_round": neg.round + 1,
                "candidate_module": module, "candidate_path": module_path(module),
                "candidate_stem": module_path(module).removesuffix(".lean"),
                "release_ceiling": self.ceiling_view(neg.neg_id, neg.round + 1),
                "recent_messages": [m.model_dump(mode="json") for m in neg.messages[-3:]]})
        requests.sort(key=lambda r: r["hours_left"] if r["hours_left"] is not None else 1e9)
        return {"requests": requests, "auto_declined": declined, "not_your_turn": waiting, "exchange_errors": errors}

    @guard
    async def build_package(self, neg_id: str, manifest: dict[str, Any] | None, entrypoint: str | None,
                            io: dict[str, Any] | None, files: dict[str, str] | None, notes: str,
                            reads: list[str] | None = None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "provider")
        self._require_open(neg)
        self._require_client_allowed(neg, "build_package")
        round_ = neg.round + 1
        module = candidate_module(self.me, neg_id, round_)
        if files:
            written = {normalize_own_path(self.me, "Candidates", p): t for p, t in files.items()}
            await asyncio.to_thread(self.lean.materialize, self.me, "Candidates", written)
        collected = collect_own(self.lean, self.me, "Candidates", f"{neg_token(neg_id)}R{round_}")
        if module_path(module) not in collected:
            raise ToolError(f"{module_path(module)} does not exist: write the candidate first (round {round_})")
        full_manifest = {"schema": "dovetail-verification-v1", "module": module, "bundle": f"{module}.bundle",
                         "certificate": f"{module}.certificate", "assumptions": []} | (manifest or {})
        entry = None
        if io is not None or entrypoint:
            # keep: The executor runs only the canonical entrypoint, which the gateway writes itself: it serves the
            # candidate's `code` through the trusted glue and checks by rfl that it is the certified code.
            given = {k: v for k, v in (io or {}).items() if k != "interface"}
            family = family_of_io(PackageIO.model_validate(given).model_dump()) if io is not None else DATA_ACCESS
            if family is None:
                raise ToolError("io must be exactly one executor format: "
                                + "; ".join(f"{fam.io} ({fam.name})" for fam in FAMILIES))
            io = dict(family.io) | (self._interface(reads) if family is DATA_ACCESS else {})
            entry = entrypoint_path(module)
            text = canonical_entrypoint(module, neg.specs[-1].source.declaration, family)
            await asyncio.to_thread(self.lean.materialize, self.me, "Candidates", {entry: text})
            collected[entry] = text
        package = Package(files=collected, manifest=full_manifest, entrypoint=entry,
                          io=PackageIO.model_validate(io) if io else None, notes=notes)
        sha = digest(package)
        self.store.put_package(neg_id, round_, package, sha)
        return {"neg_id": neg_id, "round": round_, "package_sha256": sha, "files": sorted(collected),
                "manifest": full_manifest, "entrypoint": entry,
                **({"entrypoint_note": "generated by the gateway (canonical; any entrypoint you wrote is replaced)"}
                   if entry else {}),
                "next": "self_check(neg_id), then propose(neg_id)"}

    def _interface(self, reads: list[str] | None) -> dict[str, Any]:
        """The data interface a package carries: the owner's declared fields named in `reads`."""
        schema = self.policy.data_schema
        if not schema:
            if reads:
                raise ToolError("your owner declared no data schema (policy.data_schema), so `reads` cannot apply")
            return {}
        declared = [f.name for f in schema]
        unknown = sorted(set(reads or []) - set(declared))
        if unknown:
            raise ToolError(f"{unknown} are not declared fields; the declared ones are {declared}")
        chosen = [f for f in schema if reads is None or f.name in reads]
        return {"interface": {"data_schema": [f.model_dump(mode="json") for f in chosen]}}

    async def _peer_seal(self, neg: Negotiation, spec: Spec) -> SealResult:
        """The provider's own seal of the client's spec text, placed at the client's paths."""
        cached = self.store.seal(neg.neg_id, spec.version, "peer")
        if cached and cached.source_sha256 == spec.source_sha256 and cached.seal and Path(cached.seal.path).is_file():
            return cached.seal
        source = spec.source
        if not source.module.startswith(module_prefix(neg.client, "Requests") + ".") \
                or module_path(source.module) not in source.files:
            raise ToolError(f"the client's spec module {source.module} is not inside its own Requests area")
        check_paths(neg.client, "Requests", list(source.files))
        await asyncio.to_thread(place_verified, self.lean, neg.client, "Requests", source.files)
        compiled = await asyncio.to_thread(self.lean.compile, source.module)
        if not compiled.ok:
            raise ToolError(f"the client's spec does not compile here:\n{_clip(compiled.diagnostics, 4000)}")
        seal = await asyncio.to_thread(self.lean.seal_spec, source.module, source.declaration,
                                       self._seal_path(neg.neg_id, spec.version, "peer"))
        assert_unchanged(self.lean, neg.client, "Requests", source.files)
        self.store.put_seal(neg.neg_id, spec.version, "peer", source, spec.source_sha256, seal, spec.english)
        return seal

    @guard
    async def self_check(self, neg_id: str, round_: int | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "provider")
        self._require_client_allowed(neg, "self_check")
        round_ = round_ or neg.round + 1
        drafted = self.store.package(neg_id, round_)
        if drafted is None:
            raise ToolError(f"no package for round {round_}: call build_package first")
        package, sha, _ = drafted
        spec = neg.specs[-1]
        if digest(spec.source) != spec.source_sha256:
            raise ToolError("the exchange's spec does not hash to its recorded digest; refusing to check against it")
        check_paths(self.me, "Candidates", list(package.files))
        await asyncio.to_thread(self.lean.materialize, self.me, "Candidates", package.files)
        seal = await self._peer_seal(neg, spec)
        receipt = await asyncio.to_thread(self.lean.check_request, package, sha, seal, spec.source_sha256,
                                          self.policy.max_verify_seconds)
        assert_unchanged(self.lean, self.me, "Candidates", package.files)
        self.store.add_receipt("self_check", neg_id, round_, receipt)
        passed = receipt.ok and receipt.request_satisfied
        self.store.audit("self_check", neg_id, passed, [] if passed else [receipt.error or "not satisfied"],
                         round=round_, package_sha256=sha)
        result: dict[str, Any] = {"neg_id": neg_id, "round": round_, "package_sha256": sha, "passed": passed,
                                  "receipt": receipt_view(receipt)}
        ceiling_ok = True
        if self.policy.release_ceiling is not None:
            ceiling = await self._check_ceiling(neg_id, round_, package, sha, spec.source.declaration)
            ceiling_ok = ceiling.ok and ceiling.request_satisfied
            result["release_ceiling"] = {"passed": ceiling_ok, "ceiling": self.policy.release_ceiling.english,
                                         "declaration": self.policy.release_ceiling.declaration,
                                         "proof": proof_name(package.manifest.get("module", "")),
                                         "error": None if ceiling_ok else _clip(ceiling.error or "", 4000)}
        if passed and ceiling_ok:
            result["next"] = "propose(neg_id)"
        elif passed:
            result["next"] = ("the package meets the client's spec but no proof shows it stays within your owner's "
                              "release ceiling, so propose will be refused. " + ceiling_help(
                                  package.manifest.get("module", "<candidate>"), self.policy.release_ceiling))
        else:
            result["next"] = "fix the candidate, build_package, self_check again"
        if spec.seal_sha256 and spec.seal_sha256 != seal.sha256:
            result["note"] = "your seal of the client's spec differs from the client's informative seal digest"
        return result

    async def _check_ceiling(self, neg_id: str, round_: int, package: Package, sha: str,
                             spec_declaration: str) -> CheckReceipt:
        """Lean-check that the package's served code stays within the owner's release ceiling; store and
        audit the receipt."""
        ceiling = self.policy.release_ceiling
        assert ceiling is not None
        receipt = await asyncio.to_thread(self.lean.check_release_ceiling, package, sha, ceiling, spec_declaration,
                                          self.policy.max_verify_seconds)
        if (receipt.package_sha256, receipt.spec_source_sha256) != (sha, ceiling_digest(ceiling)):
            raise ToolError("the Lean toolkit returned a release-ceiling receipt bound to other digests")
        self.store.add_receipt("ceiling", neg_id, round_, receipt)
        passed = receipt.ok and receipt.request_satisfied
        self.store.audit("release_ceiling", neg_id, passed, [] if passed else [receipt.error or "not satisfied"],
                         round=round_, package_sha256=sha, ceiling_sha256=ceiling_digest(ceiling))
        return receipt

    @guard
    async def propose(self, neg_id: str, executor_id: str | None, notes: str,
                      respond_days: float | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "provider")
        self._require_open(neg)
        round_ = neg.round + 1
        drafted = self.store.package(neg_id, round_)
        if drafted is None:
            raise ToolError(f"no package for round {round_}: build_package (and self_check) or propose_library")
        package, sha, library_sha = drafted
        if package.library is not None:
            library_sha, _ = await self.library_trusted_sha(package.library, neg.client, neg_id, neg.spec_version,
                                                            self.me, round_)
        spec = neg.specs[-1]
        executor = self._executor(executor_id)
        decision = gates.can_propose(self.policy, client=neg.client, family=self._family(neg), package_sha256=sha,
                                     spec_source_sha256=spec.source_sha256,
                                     self_checks=self.store.receipts("self_check", sha, spec.source_sha256),
                                     library_sha256=library_sha, executor=executor,
                                     known_executors=self.config.executors,
                                     ceiling_checks=self.store.receipts("ceiling", sha),
                                     candidate_module=package.manifest.get("module"))
        self.store.audit("propose", neg_id, decision.allowed, decision.reasons, round=round_, package_sha256=sha,
                         release_ceiling=ceiling_digest(self.policy.release_ceiling)
                         if self.policy.release_ceiling else None)
        if not decision:
            hint = "\nDecline with code untrusted_client." if decision.code == DeclineCode.UNTRUSTED_CLIENT else ""
            raise ToolError(decision.explain("propose") + hint)
        result = await self.ncall(neg_id, "propose", package=package.model_dump(mode="json"),
                                  executor=executor.model_dump() if executor else None, notes=notes,
                                  respond_days=respond_days or self.policy.deadlines.client_respond_days,
                                  terms=self.policy.terms.model_dump())
        if result.get("package_sha256") != sha:
            self.store.audit("propose", neg_id, False, ["exchange recorded a different package digest"])
            raise ToolError(f"the exchange recorded package digest {result.get('package_sha256')}, expected {sha}")
        return {"neg_id": neg_id, "round": round_, "package_sha256": sha,
                "executor": executor.executor_id if executor else None,
                "terms": self.policy.terms.model_dump(),
                "evidence": "self_check" if decision.evidence else "library-trust",
                "next": "wait_for_update for the client's decision"}

    @guard
    async def propose_library(self, neg_id: str, entry_id: str | None, params: dict[str, Any] | None,
                              executor_id: str | None, notes: str, respond_days: float | None) -> dict[str, Any]:
        neg = await self.negotiation(neg_id, "provider")
        self._require_open(neg)
        self._require_client_allowed(neg, "propose_library")
        spec = neg.specs[-1]
        if entry_id is None:
            if spec.source.library is None:
                raise ToolError("the client's spec is not a library spec; pass entry_id and params")
            entry_id, params = spec.source.library.entry_id, spec.source.library.params
        info = await self.lcall("library_info")
        ref = LibraryRef(library_id=info["library_id"], entry_id=entry_id, params=params or {})
        round_ = neg.round + 1
        result = await self.lcall("library_instantiate", entry_id=ref.entry_id, params=ref.params, client=neg.client,
                                  neg_id=neg_id, spec_version=neg.spec_version, provider=self.me, round=round_)
        if not result.get("package"):
            raise ToolError(f"library entry {entry_id} has no reference package; author one instead")
        package = Package.model_validate(result["package"])
        sha = digest(package)
        trusted, how = await self.library_trusted_sha(package.library or ref, neg.client, neg_id, neg.spec_version,
                                                      self.me, round_)
        self.store.put_package(neg_id, round_, package, sha, library_sha256=trusted if trusted == sha else None)
        if trusted != sha:
            self.store.audit("propose_library", neg_id, False, [how], round=round_, package_sha256=sha)
            raise ToolError(f"the library package cannot be proposed on trust: {how}. It is stored as your "
                            f"round-{round_} package: run self_check(neg_id), then propose(neg_id).")
        return await self.propose(neg_id, executor_id, notes, respond_days)


def _import_backends() -> None:
    """Backends register themselves on import; the gateway process may not have imported them yet."""
    for name in ("pxc.agents.backends", "pxc.agents", "pxc.coding.workbench", "pxc.coding"):
        try:
            __import__(name)
        except ImportError:
            continue


INSTRUCTIONS = {
    "client": (
        "You are {me}, a CLIENT. This gateway is your only connection to exchanges, the trusted library and "
        "Lean. Flow: library_search -> draft_spec -> (seal_requirements) -> pose_problem -> wait_for_update -> "
        "verify_proposal -> accept | counter | decline. The gateway enforces your human owner's policy: "
        "accept is refused without a passing receipt for the exact package against YOUR sealed spec, a "
        "trusted executor, and (when required) an approved human review. Tool errors explain what is missing."),
    "provider": (
        "You are {me}, a PROVIDER. This gateway is your only connection to exchanges, the trusted library and "
        "Lean. Flow: list_requests -> fetch_spec -> propose_library (library hit) or author a candidate "
        "(lean_write / delegate_authoring) -> build_package -> self_check -> propose; or decline. The "
        "gateway enforces your owner's policy: untrusted clients are declined automatically and propose is "
        "refused without a passing self_check (or a vouched library reference) and a trusted executor, and, "
        "when your owner set a release ceiling (my_policy), without a Lean proof `respectsCeiling` that the "
        "served code reveals at most that ceiling (self_check checks it; decline with exceeds_ceiling if the "
        "request reveals more)."),
}


def build_server(gw: Gateway) -> MCPServer:
    server = MCPServer(f"pxc-gateway-{gw.me}", instructions=INSTRUCTIONS[gw.role].format(me=gw.me))
    tool = server.tool

    @tool()
    async def status() -> dict[str, Any]:
        """Overview of all your negotiations across exchanges: state, deadline, hours left and the next step,
        sorted so the ones needing your action and closest to their deadline come first. Start every turn
        here. Negotiations last days; act before `hours_left` reaches 0 or the exchange expires them."""
        return await gw.status()

    @tool()
    async def my_policy() -> dict[str, Any]:
        """The human-authored policy this gateway enforces (trusted libraries/executors/clients, review
        requirement, deadlines), plus your configured exchanges and executors. You cannot change it."""
        return gw.my_policy()

    @tool()
    async def find_providers(query: str = "", family: str = "", exchange: str = "") -> dict[str, Any]:
        """Search provider cards on your configured exchanges (all of them unless `exchange` is given).
        Each card shows `usable_exchange` (the exchange pose_problem would pick: one both sides list,
        in your policy's preference order; null means you cannot reach that provider) and which of its
        executors your policy trusts."""
        return await gw.find_providers(query, family, exchange)

    @tool()
    async def get_negotiation(neg_id: str) -> dict[str, Any]:
        """Full negotiation: specs (English + module + digest), proposals, messages, reviews, agreement,
        your local receipts, the next step and, for a client with a pending proposal, `accept_gate`: the
        conditions still unmet before accept would succeed."""
        return await gw.get_negotiation(neg_id)

    @tool()
    async def fetch_spec(neg_id: str, version: int | None = None) -> dict[str, Any]:
        """A spec version (latest by default) with its Lean files. `digest_ok` says whether the files hash
        to the recorded digest; a client also sees `matches_your_seal`."""
        return await gw.fetch_spec(neg_id, version)

    @tool()
    async def fetch_package(neg_id: str, round: int | None = None) -> dict[str, Any]:
        """A proposed package (latest round by default): files, manifest, entrypoint, io, executor.
        `digest_ok` says whether it hashes to the recorded digest. Reading is not verifying: a client
        must call verify_proposal."""
        return await gw.fetch_package(neg_id, round)

    @tool()
    async def send_message(neg_id: str, text: str) -> dict[str, Any]:
        """Send a free-text message to the other party (questions, explanations of a counter or decline).
        Messages carry no commitment; only accepted packages do."""
        return await gw.send_message(neg_id, text)

    @tool()
    async def withdraw(neg_id: str, reason: str) -> dict[str, Any]:
        """Withdraw from a negotiation before it is accepted. Final."""
        return await gw.withdraw(neg_id, reason)

    @tool()
    async def close_agreement(neg_id: str, reason: str) -> dict[str, Any]:
        """End an accepted agreement (either party). No new runs can start; final."""
        return await gw.close_agreement(neg_id, reason)

    @tool()
    async def request_human_review(neg_id: str, summary: str, extend_days: float = 2) -> dict[str, Any]:
        """Ask your human owner to review this negotiation and extend the deadline by `extend_days`
        (capped by the exchange). Write `summary` for a busy human: what is proposed, what the receipt
        says, what you recommend and why. Required before accept when your policy says so; also use it
        whenever the English intent and the Lean spec might diverge. A client may request it while a
        proposal is pending; a provider while posed or countered. The decision arrives as an event."""
        return await gw.request_human_review(neg_id, summary, extend_days)

    @tool()
    async def wait_for_update(timeout_s: float | None = None) -> dict[str, Any]:
        """Block up to `timeout_s` seconds (max 50) for new events on your negotiations (proposals,
        counters, declines, review decisions, messages, expiries). Returns the events; call status or
        get_negotiation next. Use instead of polling status in a loop."""
        return await gw.wait_for_update(timeout_s)

    @tool()
    async def library_search(query: str = "", family: str = "", kind: str = "") -> dict[str, Any]:
        """Search the trusted library: request templates (with reference packages) and Dovetail
        properties, proofs and primitives (`kind` = template|property|proof|primitive). Check it
        FIRST: a library spec gives both sides a known meaning, and a library reference package can be
        accepted by digest without running Lean when the client's policy trusts the library. Each hit
        has a `status_label`; entries not human reviewed are machine-checked at most."""
        return await gw.library_search(query, family, kind)

    @tool()
    async def library_get(entry_id: str) -> dict[str, Any]:
        """A library entry in full: English meaning, params JSON schema, guaranteed Dovetail properties,
        templates and expected verification cost."""
        return await gw.library_get(entry_id)

    @tool()
    async def library_properties(family: str = "") -> dict[str, Any]:
        """The Dovetail property vocabulary (name, Lean name, module, meaning). Use these names when
        writing requirements and when reading specs."""
        return await gw.library_properties(family)

    @tool()
    async def library_submit(entry: dict[str, Any], lean_text: str | None = None) -> dict[str, Any]:
        """Propose a new library entry (kind property|proof|primitive) in the style of Dovetail's ranked
        doc: {id (slug), kind, title, meaning (markdown, TeX ok), lean: [{name, module, kind}], boundary
        (required for proofs), tags, related}. Either pass `lean_text`, a NEW module that the library
        places at Dovetail/Library/<PascalId>.lean with every declaration inside namespace
        Dovetail.Library.<PascalId> (no sorry/axiom/#eval/set_option), or document EXISTING Dovetail
        declarations without Lean text. Returns a submission id at once; Lean checks it in the
        background (names exist, axioms within propext/Classical.choice/Quot.sound). A passing entry is
        committed as machine-checked only, NOT human reviewed; you cannot mark it reviewed."""
        return await gw.library_submit(entry, lean_text)

    @tool()
    async def library_submission(submission_id: str) -> dict[str, Any]:
        """Status of a library submission: queued | checking | committed | rejected (with the Lean
        diagnostics in `error`; fix and submit again)."""
        return await gw.library_submission(submission_id)

    @tool()
    async def lean_write(path: str, text: str) -> dict[str, Any]:
        """Write a Lean file in YOUR area of the shared Dovetail tree (client: Requests/<you>/, provider:
        Candidates/<you>/). `path` may be `X.lean`, `mine/X.lean` or the full `Dovetail/Exchange/...` path.
        Only needed if you cannot edit files in `mine/` directly. Module names must follow the
        N<hex>V<version> (spec) / N<hex>R<round> (candidate) naming the other tools report."""
        return await gw.lean_write(path, text)

    @tool()
    async def lean_compile(module: str) -> dict[str, Any]:
        """Compile one of your own modules (dotted name or path) and return Lean diagnostics. Lean runs one
        job at a time through a resource limiter, so this can take minutes."""
        return await gw.lean_compile(module)

    @tool()
    async def delegate_authoring(neg_id: str, brief: str) -> dict[str, Any]:
        """Hand Lean authoring to your configured lean_author coding agent, working in your workspace. The
        gateway adds the target module, path and requirements to your `brief`; put what matters most in
        the brief (approach, properties, what failed last time). Repeated calls resume the same session.
        Afterwards: lean_compile, then seal_requirements (client) or build_package + self_check (provider)."""
        return await gw.delegate_authoring(neg_id, brief)

    if gw.role == "client":
        _client_tools(server, gw)
    else:
        _provider_tools(server, gw)
    execution.register(server, gw)
    return server


def _client_tools(server: MCPServer, gw: Gateway) -> None:
    tool = server.tool

    @tool()
    async def draft_spec(provider: str, title: str, english: str, library_entry: str | None = None,
                         params: dict[str, Any] | None = None, lean_text: str | None = None) -> dict[str, Any]:
        """Start a request to `provider`. Allocates the negotiation id (`neg_id`, used from now on) and the
        spec module name `Dovetail.Exchange.Requests.<you>.N<hex>V1`. `english` is the binding plain-language
        requirement shown to the provider and to your human: say who learns what, what must never happen,
        inputs/outputs, and limits, concretely.
        Give the machine-checkable spec in ONE of these ways:
        - `library_entry` + `params` (preferred when a library entry fits): instantiated and sealed now;
        - `lean_text`: the full Lean module defining `specification`, written and sealed now;
        - neither: write the module yourself (editor, lean_write or delegate_authoring), then call
          seal_requirements(neg_id).
        Sealing stores YOUR digest of the spec locally; it is the only spec your accept gate trusts.
        If the provider's card (find_providers) publishes a `release_ceiling`, its gateway cannot propose
        anything that reveals more: state your entitlement within it, ideally
        `Dovetail.Exchange.DataAccess.entitles (<ceiling declaration>)` (import its module)."""
        return await gw.draft_spec(provider, title, english, library_entry, params, lean_text)

    @tool()
    async def seal_requirements(neg_id: str, lean_text: str | None = None, library_entry: str | None = None,
                                params: dict[str, Any] | None = None) -> dict[str, Any]:
        """Compile and seal a spec version from your Requests area: v1 of an unposed draft, or the NEXT
        version (current + 1) of a posed negotiation, to be sent with counter(new_spec=true). Uses the files
        on disk named N<hex>V<version>*.lean, or writes `lean_text` / instantiates `library_entry`+`params`
        first (params alone reuse the previous version's library entry). Fails with Lean diagnostics if it
        does not compile."""
        return await gw.seal_requirements(neg_id, lean_text, library_entry, params)

    @tool()
    async def pose_problem(neg_id: str, respond_days: float | None = None, exchange: str = "") -> dict[str, Any]:
        """Send a sealed draft to its provider. The gateway picks an exchange both sides list (policy
        preference order) unless `exchange` names one. `respond_days` is the provider's deadline (default
        from your policy)."""
        return await gw.pose_problem(neg_id, respond_days, exchange)

    @tool()
    async def verify_proposal(neg_id: str, round: int | None = None) -> dict[str, Any]:
        """Check a proposal (latest round by default) against YOUR sealed spec and store the receipt.
        Steps: re-hash the package and compare with the exchange record (tampering is refused); if your
        spec came from a library your policy trusts and the package is that library's reference for this
        exact placement, record a library-trust receipt (no Lean); otherwise place the package files at
        their paths in the provider's Candidates area (only after the digest matched; never overwriting
        a different file) and run Dovetail check-request (can take long). Returns `passed`, the receipt
        and `accept_gate`. A failed check means the package does not meet your spec."""
        return await gw.verify_proposal(neg_id, round)

    @tool()
    async def accept(neg_id: str) -> dict[str, Any]:
        """Accept the latest proposal, binding you to run exactly that package on its executor. Refused by
        the gateway unless: a passing receipt (verify_proposal) exists for this exact package and your
        sealed spec, the executor is in your policy's trusted_executors, no banned assumptions are used,
        and, when your policy requires human review, your human approved a review requested for this
        round. The error lists every unmet condition."""
        return await gw.accept(neg_id)

    @tool()
    async def add_regression_case(neg_id: str, case_id: str, stdin: dict[str, Any],
                                  expected: dict[str, Any]) -> dict[str, Any]:
        """Add a case to this negotiation's regression set (a counterexample or a wrong output you found):
        the executor input `stdin` and the exact output `expected`. Every later package must give exactly
        `expected`, or the gateway refuses accept. Only used when your owner's policy has an acceptance
        condition."""
        return gw.add_regression_case(neg_id, OwnerCase(case_id=case_id, stdin=stdin, expected=expected))

    @tool()
    async def counter(neg_id: str, english: str, new_spec: bool = False, lean_text: str | None = None,
                      library_entry: str | None = None, params: dict[str, Any] | None = None,
                      respond_days: float | None = None) -> dict[str, Any]:
        """Reject the current proposal but keep negotiating. `english` explains precisely what is missing or
        must change. To change the machine-checkable spec as well, pass `lean_text` or `library_entry`/
        `params` (sealed now as the next version) or set `new_spec=true` after seal_requirements. Counter
        when the gap is fixable; decline when it is not."""
        return await gw.counter(neg_id, english, new_spec, lean_text, library_entry, params, respond_days)

    @tool()
    async def decline(neg_id: str, code: str, reason: str) -> dict[str, Any]:
        """End the negotiation as the client (while a proposal is pending). Use code `unsatisfied` when the
        proposal cannot meet your requirements, `other` otherwise; `reason` is shown to the provider."""
        return await gw.decline(neg_id, code, reason)


def _provider_tools(server: MCPServer, gw: Gateway) -> None:
    tool = server.tool

    @tool()
    async def publish_card(display_name: str = "", description: str = "") -> dict[str, Any]:
        """Register your provider card on all configured exchanges. Exchanges, trusted executors, libraries
        and families come from your configuration and policy; you supply only the display text."""
        return await gw.publish_card(display_name, description)

    @tool()
    async def list_requests() -> dict[str, Any]:
        """Open requests waiting for you (posed or countered), soonest deadline first, with the client's
        English, spec module, library reference, whether the family is allowed, and the exact
        `candidate_module`/`candidate_path` to write for the next round (`candidate_stem` + suffix for helper
        files such as an `Exec.lean` entrypoint). Requests from clients your policy
        does not accept are declined automatically (code untrusted_client) and listed in `auto_declined`."""
        return await gw.list_requests()

    @tool()
    async def build_package(neg_id: str, manifest: dict[str, Any] | None = None, entrypoint: str | None = None,
                            io: dict[str, Any] | None = None, files: dict[str, str] | None = None,
                            notes: str = "", reads: list[str] | None = None) -> dict[str, Any]:
        """Assemble the package for the next round from your Candidates files named N<hex>R<round>*.lean
        (optionally writing `files` first). `manifest` overrides the default Dovetail manifest (module,
        bundle, certificate, assumptions); `entrypoint` is the Lean file the executor runs;
        `io` = {"inputs": {slot: "client"|"provider"}, "outputs": {slot: "client"|"provider"|"both"}}.
        If your owner declared a data schema (my_policy().data_schema), the package carries the data
        interface: the declared fields named in `reads` (default: all of them). The executor gives the
        code only those fields, with values of the declared format, on every run. Returns the package
        digest. Next: self_check."""
        return await gw.build_package(neg_id, manifest, entrypoint, io, files, notes, reads)

    @tool()
    async def self_check(neg_id: str, round: int | None = None) -> dict[str, Any]:
        """Run Dovetail check-request on your built package against the client's CURRENT spec, sealed by
        you locally from the exchange text (the spec files are placed at the client's paths only after
        their digest matched). Stores the receipt propose requires. If your owner set a release ceiling,
        also checks in Lean that the package's `respectsCeiling` proves the served code reveals at most
        the ceiling (`release_ceiling` in the result). Can take long."""
        return await gw.self_check(neg_id, round)

    @tool()
    async def propose(neg_id: str, executor_id: str | None = None, notes: str = "",
                      respond_days: float | None = None) -> dict[str, Any]:
        """Propose your built package for the next round. Refused unless the client is allowed by your
        policy, a passing self_check exists for this exact package and the current spec (or it is a
        vouched library reference), the executor (default: your first trusted one) is in
        trusted_executors, and, when your owner set a release ceiling, a passing release-ceiling check
        exists for this exact package (from self_check). `notes` explain the package to the client;
        `respond_days` is their deadline."""
        return await gw.propose(neg_id, executor_id, notes, respond_days)

    @tool()
    async def propose_library(neg_id: str, entry_id: str | None = None, params: dict[str, Any] | None = None,
                              executor_id: str | None = None, notes: str = "",
                              respond_days: float | None = None) -> dict[str, Any]:
        """Propose the trusted library's reference package. With no `entry_id` it uses the library entry and
        params of the client's spec (the usual case: the client asked for a library request). The gateway
        recomputes the library's digest locally; no Lean needed. Same gate as propose."""
        return await gw.propose_library(neg_id, entry_id, params, executor_id, notes, respond_days)

    @tool()
    async def decline(neg_id: str, code: str, reason: str) -> dict[str, Any]:
        """Refuse a request (posed or countered). Codes: cannot_provide (you cannot build or prove it),
        out_of_scope (not your family/business), untrusted_client (only when your policy rejects the
        client; the gateway checks), exceeds_ceiling (the request reveals more than your owner's release
        ceiling, so no package may serve it; only with a ceiling), other. Decline early rather than
        letting the deadline expire."""
        return await gw.decline(neg_id, code, reason)


def build_gateway(config: AgentConfig, lean: LeanToolkit, exchange_connector: ExchangeConnector | None = None,
                  library_target: LibraryTarget = None, clock: Clock | None = None,
                  library_catalog: Path | None = None) -> MCPServer:
    """Factory used by `python -m pxc.gateway` and the runner: one MCP server per party."""
    return Gateway(config, lean, exchange_connector, library_target, clock, library_catalog=library_catalog).mcp
