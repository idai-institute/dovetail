# Contracts between areas

This file is the interface every area builds against. Shared types live in `src/pxc/core/` and are frozen. If an area needs a core change, it records that need in its report instead of editing core.

```
src/pxc/core/      models.py  digest.py  clock.py  db.py  config.py  auth.py  hosting.py
                   mcp_client.py  backend.py  lean_api.py  fakes.py          (shared, frozen)
src/pxc/exchange/  light MCP server, text only             -> mounted at /exchange/mcp
src/pxc/library/   light MCP server, text only, trusted    -> mounted at /library/mcp
src/pxc/lean/      party-side Lean toolkit (implements core.lean_api.LeanToolkit)
src/pxc/gateway/   per-party stdio MCP server the LLM talks to (gates + proxies + Lean tools)
src/pxc/agents/    backends (codex, claude, scripted), runner, review CLI, workspace context
src/pxc/coding/    thesis coder harness copied in, WorkbenchBackend
src/pxc/executor/  MCP server that runs the agreed package     -> /executor/mcp
src/pxc/host/      integration: provider host app, demo        (written last, by the integrator)
```

## General rules

- **Python version and deps.** Python 3.13. Use `uv`: `env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/<area>`. Add dependencies only through your report.
- **MCP servers.** Build them with `mcp.server.mcpserver.MCPServer`. Tools return JSON-serialisable dicts (`model_dump(mode="json")`). Report errors with `raise ToolError(msg)` (`mcp.server.mcpserver.exceptions`). Clients use `pxc.core.mcp_client.McpClient`.
- **Factories.** Each server area exposes a factory `build_server(...) -> MCPServer` that takes its dependencies: db path, clock, catalog dir, and so on. The host mounts it with `pxc.core.hosting.build_app([Mounted(prefix, server, wrap)])`. For tests, connect in-process with `McpClient(server_instance)`.
- **Auth.** Exchange and executor wrap their app with `BearerAuthMiddleware(app, TokenStore(db))`. Tools call `require_agent()`. In-process tests set `pxc.core.auth.current_agent` directly.
- **Time.** All times are timezone-aware UTC from an injected `Clock`. Never call `datetime.now()` directly.
- **Lean.** No area except `lean` may run Lean or `lake`. Everyone else uses `pxc.core.fakes.FakeLeanToolkit`.
- **CLI.** Each area may expose `register(subparsers)` in `pxc/<area>/cli.py`. `pxc.cli` discovers it automatically, so don't edit `pxc/cli.py`.
- **Git.** Never run `git commit`, `git add` or `git push`. The integrator commits each milestone. Never add a Co-Authored-By or any AI attribution anywhere.
- **Tests.** Tests go in `tests/<area>/`. They must not touch the network beyond localhost, call model APIs or run Lean, with the one exception of `tests/lean`, which is marked `@pytest.mark.lean` and run serially through the limiter.

## Exchange MCP tools (`/exchange/mcp`, bearer auth)

`Negotiation`, `Spec`, `SpecSource`, `Package`, `Event`, `AgentCard`, `ExecutorRef` and `Review` are the core models, sent as JSON.

| Tool | Caller | Allowed states | Effect / returns |
|---|---|---|---|
| `whoami()` | any | — | `{agent_id, exchange_id}` |
| `register_provider(card)` | provider, with `card.agent_id` equal to the caller | — | upserts the card; `{ok: true}` |
| `list_providers(query="", family="")` | any | — | `{providers: [AgentCard]}` |
| `get_card(agent_id)` | any | — | `AgentCard` |
| `pose_problem(provider, title, english, spec_source, seal_sha256=None, respond_days=None)` | client (the caller) | — | creates the negotiation in `posed`, spec v1, `source_sha256 = digest(spec_source)`; deadline is now + `respond_days`, defaulting to `provider_respond_days`. Returns `Negotiation` |
| `propose(neg_id, package, executor=None, notes="", respond_days=None)` | provider | posed, countered | round + 1, `package_sha256 = digest(package)`, moves to `proposed`; deadline defaults to `client_respond_days`. Returns `{negotiation, package_sha256}` |
| `decline(neg_id, code, reason)` | provider in posed or countered; client in proposed or reviewing | — | moves to `declined`; records `decline = {by, code, reason}` |
| `counter(neg_id, english, spec_source=None, seal_sha256=None, respond_days=None)` | client | proposed, reviewing | moves to `countered`. A new `spec_source` adds a spec version; the English is always recorded as a message |
| `accept(neg_id, round, package_sha256)` | client | proposed, reviewing | `round` must be the latest and the digest must match, otherwise the call errors. Moves to `accepted`, creates the `Agreement`, deadline is now + `execute_days` |
| `withdraw(neg_id, reason)` | either party | any non-terminal state except executing | moves to `withdrawn` |
| `send_message(neg_id, text)` | either party | any | appends a `Message` and emits a `message` event |
| `get_negotiation(neg_id)` | parties, or the agreement's executor after acceptance | — | `Negotiation` |
| `list_negotiations(state="", role="")` | any | — | `{negotiations: [{neg_id, title, state, client, provider, deadline_at, round, spec_version}]}` covering the caller's own |
| `fetch_spec(neg_id, version=None)` | parties | — | `Spec`; the latest version by default |
| `fetch_package(neg_id, round=None)` | parties, or the executor after acceptance | — | `{round, package_sha256, package, executor}`; the latest round by default |
| `wait_events(after=0, timeout_s=30, limit=100)` | any | — | long poll, at most 50 s. Returns `{events: [Event], last_event_id}` for negotiations the caller belongs to |
| `request_human_review(neg_id, summary, extend_days=2)` | either party | proposed, reviewing (client); posed, countered (provider) | adds a pending `Review` and extends the deadline by `extend_days`, capped at `review_max_days` after the request. A client in `proposed` moves to `reviewing`. Returns `Review` |
| `post_review_decision(neg_id, review_id, decision, note="")` | the party that requested the review (the human uses that party's token) | — | sets `approved` or `rejected`; the event actor is `human:<agent>`. State is unchanged. Returns `Review` |
| `report_execution(neg_id, status, summary, output_sha256=None)` | the agreement's `executor.executor_id`, which is its token's agent id | accepted, executing | moves to `executing`, `completed` or `failed` |

- **Deadlines.** Defaults are `ExchangeSettings(provider_respond_days=3, client_respond_days=2, review_max_days=7, execute_days=7)`. Every minute a sweeper moves any non-terminal negotiation past `deadline_at` to `expired` and emits an `expired` event. Its `sweep(now)` function is public so tests can drive it.
- **Events.** Every transition emits exactly one event, with `data` carrying the useful ids and digests: `{round, package_sha256}`, `{spec_version, source_sha256}`, `{review_id, decision}`, and so on.
- **Size cap.** Serialized specs and packages are limited to 1 MiB each, and bigger ones are refused. The exchange never executes, compiles or imports Lean or agent code.

## Library MCP tools (`/library/mcp`, no auth, text only)

The catalog is `library/catalog/*.json`, one entry per file.

| Tool | Returns |
|---|---|
| `library_info()` | `{library_id, entries}` |
| `library_search(query="", family="")` | `{entries: [{entry_id, title, family, english, properties, has_reference, cost}]}` |
| `library_get(entry_id)` | the full entry: params JSON schema, templates, properties |
| `library_properties(family="")` | `{properties: [{name, lean, module, meaning, scope}]}`, a Dovetail property vocabulary |
| `library_instantiate(entry_id, params, client, neg_id, spec_version=1, provider=None, round=None)` | `{spec_source, spec_source_sha256, package \| null, package_sha256 \| null}` |

- **Placement.** The spec files go under `Dovetail/Exchange/Requests/<client>/N<hex>V<version>.lean`, which is `core.lean_api.spec_module`. Reference package files go under `Candidates/<provider>/N<hex>R<round>.lean`, which is `candidate_module`. Both are deterministic: the same inputs always produce the same digests.
- **Trust rule.** A gateway that trusts `library_id` may accept a package whose `package_sha256` equals the one `library_instantiate` returns for the agreed spec's params and placement. It records a `CheckReceipt(kind="library-trust")` in that case.

## Lean toolkit (`pxc.lean.LeanToolkit`, implements `core.lean_api.LeanToolkit`)

- **Workspace.** The checking tree is `work/dovetail`, created by `pxc setup-dovetail`.
- **Serialization.** Every Lean call holds an `fcntl` lock on `work/dovetail/.pxc-lean.lock` and runs through `scripts/resource_limited_run.py`, one job at a time.
- **Records.** Each call writes logs and receipts under `work/receipts/`.
- **Module naming.** Use the helpers in `core.lean_api`: `spec_module`, `candidate_module`, `module_path` and `relative_dir`.

## Executor MCP tools (`/executor/mcp`, bearer auth with executor-issued tokens)

| Tool | Caller | Effect |
|---|---|---|
| `open_run(exchange_url, neg_id)` | client or provider of the agreement | The executor reads the agreement and package from the exchange using its own exchange token, recomputes `digest(package) == agreement.package_sha256`, and materializes the files. Returns `{neg_id, inputs, outputs, status}` |
| `submit_input(neg_id, slot, payload)` | the party whose role `package.io.inputs[slot]` names | stores the payload. Once every input is present, it runs the entrypoint and reports to the exchange |
| `run_status(neg_id)` | parties | `{status, received: [slot], started_at, finished_at, error}` |
| `get_output(neg_id)` | parties | `{slot: value}` restricted to the outputs for the caller's role, plus those marked `"both"` |

The entrypoint reads one JSON object on stdin, `{slot: payload}`, and prints one JSON object, `{slot: value}`. Inputs are private to the executor.

## Party gateway (stdio MCP; `python -m pxc.gateway --config agents/<id>.toml`)

- **Only connection.** The gateway is the LLM's only MCP server.
- **Proxying.** It proxies the exchange tools (adding an `exchange` argument where a choice exists) and the library tools.
- **Local tools.** It adds the local Lean tools: client `seal_requirements` and `verify_proposal`; provider `lean_write`, `lean_compile` and `self_check`.
- **Policy.** `my_policy` returns the party's `core.models.Policy`.
- **Accept gate.** `accept` is denied unless all of these hold:
  - a stored `CheckReceipt` exists for exactly `(package_sha256, spec_source_sha256)` with `request_satisfied`, or a library-trust receipt does;
  - the executor is in `policy.trusted_executors`;
  - when the policy requires it, the latest review for the negotiation is `approved`.
- **Propose gate.** `propose` is denied without a passing `self_check` for that package digest, or a library reference whose digest matches.
- **Local state.** Receipts and the seal digests the party trusts live in `state/<agent>/agent.db`.

## Agent backends (`core.backend.AgentBackend`)

- **Registration.** Backends register with `@register_backend("<kind>")` and are built with `make_backend(BackendConfig)`.
- **Turns.** `run_turn(TurnRequest) -> TurnResult`. The runner stores `TurnResult.session_id` per `session_key` and passes it back as `resume_session_id`.
- **Kinds:**
  - `codex`: `codex exec --json`, with a per-agent `CODEX_HOME`.
  - `claude`: claude-agent-sdk.
  - `workbench`: the thesis coder harness, used for `lean_author`.
  - `scripted`: deterministic, for tests and demos.
- **Workspace context.** Each backend's workspace gets a generated `AGENTS.md`, `CLAUDE.md` as a symlink to it, and skills in `.agents/skills`, with `.claude/skills` and `.codex/skills` linked to the same directory.
