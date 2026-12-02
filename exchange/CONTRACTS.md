# Contracts between areas

This file is the interface every area builds against. Shared types live in `src/pxc/core/` and are frozen. If an area needs a core change, it records that need in its report instead of editing core.

```
src/pxc/core/      models.py  digest.py  clock.py  db.py  config.py  auth.py  hosting.py
                   mcp_client.py  backend.py  lean_api.py  fakes.py          (shared, frozen)
src/pxc/exchange/  light MCP server, text only             -> mounted at /exchange/mcp
src/pxc/library/   light MCP server, text only, trusted    -> mounted at /library/mcp
src/pxc/lean/      party-side Lean toolkit (implements core.lean_api.LeanToolkit)
src/pxc/gateway/   per-party stdio MCP server the LLM talks to (gates + proxies + Lean tools), review CLI
src/pxc/agents/    backends (codex, claude, scripted), runner, workspace context, skills/
src/pxc/coding/    the workbench coder harness, WorkbenchBackend
src/pxc/executor/  MCP server that runs the agreed package     -> /executor/mcp
src/pxc/host/      integration: provider host app, demo        (written last, by the integrator)
```

## General rules

- **Python version and deps.** Python 3.13. Use `uv`: `env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/<area>`. Add dependencies only through your report.
- **MCP servers.** Build them with `mcp.server.mcpserver.MCPServer`. Tools return JSON-serialisable dicts (`model_dump(mode="json")`). Report errors with `raise ToolError(msg)` (`mcp.server.mcpserver.exceptions`). Clients use `pxc.core.mcp_client.McpClient`.
- **Factories.** Each server area exposes a factory `build_server(...)` that takes its dependencies: db path, clock, catalog dir, and so on. The library returns an `MCPServer`. The exchange and executor return a wrapper with `.mcp`, `.tokens` and `.wrap(app)`; the exchange also has `.sweep(now)` and `.sweeper`, and the executor has `.mounted()`, `.resume` and `.drain()`. The host mounts it with `pxc.core.hosting.build_app([Mounted(prefix, server, wrap)])`. For tests, connect in-process with `McpClient(server_instance)`.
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
| `pose_problem(provider, title, english, spec_source, seal_sha256=None, respond_days=None, neg_id=None)` | client (the caller) | — | creates the negotiation in `posed`, spec v1, `source_sha256 = digest(spec_source)`; deadline is now + `respond_days`, defaulting to `provider_respond_days`. Returns `Negotiation`. The client may pick `neg_id`, which must match `core.models.NEG_ID` and be unused, because its spec module name already embeds it (`spec_module(client, neg_id, 1)`) |
| `propose(neg_id, package, executor=None, notes="", respond_days=None, terms=None)` | provider | posed, countered | round + 1, `package_sha256 = digest(package)`, moves to `proposed`; deadline defaults to `client_respond_days`. `terms = Terms(valid_days=30, max_runs=None)` are the agreement's terms if accepted (`valid_days` ≤ `max_agreement_days`). Returns `{negotiation, package_sha256}` |
| `decline(neg_id, code, reason)` | provider in posed or countered; client in proposed or reviewing | — | moves to `declined`; records `decline = {by, code, reason}` |
| `counter(neg_id, english, spec_source=None, seal_sha256=None, respond_days=None)` | client | proposed, reviewing | moves to `countered`. A new `spec_source` adds a spec version; the English is always recorded as a message |
| `accept(neg_id, round, package_sha256)` | client | proposed, reviewing | `round` must be the latest and the digest must match, otherwise the call errors. Moves to `accepted`, creates the `Agreement` with `expires_at = now + terms.valid_days` and `max_runs`; the deadline is `expires_at` |
| `withdraw(neg_id, reason)` | either party | any non-terminal state before `accepted` | moves to `withdrawn` |
| `close_agreement(neg_id, reason)` | either party | accepted | moves to `closed`; records `closed = {by, reason}`. Open runs still finish; no new run opens |
| `send_message(neg_id, text)` | either party | any | appends a `Message` and emits a `message` event |
| `get_negotiation(neg_id)` | parties, or the agreement's executor after acceptance | — | `Negotiation` |
| `list_negotiations(state="", role="")` | any | — | `{negotiations: [{neg_id, title, state, client, provider, deadline_at, round, spec_version}]}` covering the caller's own |
| `fetch_spec(neg_id, version=None)` | parties | — | `Spec`; the latest version by default |
| `fetch_package(neg_id, round=None)` | parties, or the executor after acceptance | — | `{round, package_sha256, package, executor}`; the latest round by default |
| `wait_events(after=0, timeout_s=30, limit=100)` | any | — | long poll, at most 50 s. Returns `{events: [Event], last_event_id}` for negotiations the caller belongs to |
| `request_human_review(neg_id, summary, extend_days=2)` | either party | proposed, reviewing (client); posed, countered (provider) | adds a pending `Review` and extends the deadline by `extend_days`, capped at `review_max_days` after the request. A client in `proposed` moves to `reviewing`. Returns `Review` |
| `post_review_decision(neg_id, review_id, decision, note="")` | the party that requested the review (the human uses that party's token) | — | sets `approved` or `rejected`; the event actor is `human:<agent>`. State is unchanged. Returns `Review` |
| `open_run(neg_id, requested_by)` | the agreement's `executor.executor_id`, which is its token's agent id | accepted | `requested_by` must be the client; refused once `expires_at` passed or `max_runs` runs exist. Adds run N (`RunRecord`, status `opened`) and emits `run_opened`, which the provider's runner serves |
| `report_run(neg_id, run, status, summary, output_sha256=None)` | the agreement's executor | — | `executing` (only from `opened`, and only while the agreement is accepted: the go-ahead), then `completed` or `failed`. Emits `run_started`, `run_completed` or `run_failed`. The negotiation state does not change |

- **Agreements are sessions.** Negotiation ends at `accepted`; the agreement then stays active until `close_agreement`, its expiry (the sweeper moves it to `expired`) or its run quota. `Negotiation.runs` lists every `RunRecord`.
- **Deadlines.** Defaults are `ExchangeSettings(provider_respond_days=3, client_respond_days=2, review_max_days=7, max_agreement_days=366)`. Every minute a sweeper moves any non-terminal negotiation past `deadline_at` to `expired` and emits an `expired` event. Its `sweep(now)` function is public so tests can drive it.
- **Events.** Every transition emits exactly one event, with `data` carrying the useful ids and digests: `{round, package_sha256}`, `{spec_version, source_sha256}`, `{review_id, decision}`, and so on.
- **Size cap.** Serialized specs and packages are limited to 1 MiB each, and bigger ones are refused. The exchange never executes, compiles or imports Lean or agent code.

### REST twin (`/exchange/api`, bearer auth, OpenAPI at `/exchange/api/docs`)

`pxc.exchange.rest.build_rest(exchange)` serves the same `ExchangeService` and tokens as the MCP tools, so both see one exchange (same events and wake-ups). Bodies are JSON objects named like the tool arguments; responses are the same JSON.

| Route | Tool |
|---|---|
| `GET /whoami` | `whoami` |
| `PUT /providers/{agent_id}` (body `AgentCard`), `GET /providers?query=&family=`, `GET /providers/{agent_id}` | `register_provider`, `list_providers`, `get_card` |
| `POST /negotiations` (201), `GET /negotiations?state=&role=`, `GET /negotiations/{neg_id}` | `pose_problem`, `list_negotiations`, `get_negotiation` |
| `GET /negotiations/{neg_id}/specs[/{version}]`, `GET /negotiations/{neg_id}/packages[/{round}]` | `fetch_spec`, `fetch_package` |
| `POST /negotiations/{neg_id}/proposals` (201), `/counter`, `/accept`, `/decline`, `/withdraw`, `/messages` (201) | `propose`, `counter`, `accept`, `decline`, `withdraw`, `send_message` |
| `POST /negotiations/{neg_id}/reviews` (201), `/reviews/{review_id}/decision` | `request_human_review`, `post_review_decision` |
| `POST /negotiations/{neg_id}/close` | `close_agreement` |
| `POST /negotiations/{neg_id}/runs` | `open_run` |
| `POST /negotiations/{neg_id}/runs/{run}` | `report_run` |
| `GET /events?after=0&timeout_s=30&limit=100` | `wait_events` (same 50 s cap) |

- **Errors.** `{"detail": message}` with the same message as the MCP tool error: 401 missing or unknown token, 403 role not allowed (wrong party, not the requester or executor, a card for someone else), 404 negotiation not visible or unknown spec, round, review or card, 409 illegal state, stale round or digest, decided review or reused `neg_id`, 413 text or payload over its cap, 422 any other invalid argument (including FastAPI body validation).
- **Mounting.** `Mounted("/exchange", ex.mcp, ex.wrap_with_api)` serves both `/exchange/mcp` and `/exchange/api`; `ex.api` is the bare FastAPI app.

## Library (`/library/mcp` MCP, `/library/api` REST; reading open, submitting needs a token unless open)

Dovetail is the data library. Entries live as one JSON file each in a worktree of the repository
(started from the pinned library commit) on the LOCAL branch `library/proposals` (`work/library-dovetail`,
created by `pxc library init`, never pushed; the repository checkout is not touched):
`library/entries/{properties,proofs,primitives,templates}/<id>.json` plus the generated
`docs/LIBRARY.md` (ranked-doc style, regenerated on every commit). Each write is one local commit
with the user's git identity. Without an initialised worktree the library serves the templates in
`library/catalog/*.json` read only (same digests).

**Entry** (`pxc.library.store.Entry`): `id` (slug), `kind` (`property|proof|primitive|template`),
`title`, `rank?`, `meaning` (markdown + TeX), `lean: [{name, module (Dovetail/...lean), kind
(declaration|namespace|module)}]`, `boundary`, `tags`, `related`, `source` (`dovetail` |
`agent:<id>`), `check: {status unchecked|machine-checked|failed, declarations [{name, found,
axioms}], lean_toolchain, dovetail_commit, checked_at, duration_s, diagnostics}`, `review:
{human_reviewed, reviewers [{name, at, note}]}` (binary, human only), `template` (kind template:
the catalog entry below, verbatim). Every view carries `status_label`, e.g. "Machine-checked only —
not human reviewed".

**Machine check** (`pxc.library.checker.LeanChecker`, via `LeanToolkit.run_lean_text`, limiter +
lock): import the declared modules, `#print axioms` each declaration; passes iff it compiles, every
name exists, axioms ⊆ {propext, Classical.choice, Quot.sound}.

| MCP tool | Returns |
|---|---|
| `library_info()` | `{library_id, entries (templates), entry_ids, families, library_entries, kinds, human_reviewed, machine_checked, ...}` |
| `library_search(query="", family="", kind="", tags=None, reviewed=None, checked="", limit=50)` | `{entries: [summary + score + snippet]}`; template hits also carry the old fields `entry_id, family, english, properties, has_reference, cost`, `kind="template"`, `template_kind` |
| `library_get(entry_id)` | `family/name`: the catalog template (unchanged); otherwise the entry view |
| `library_properties(family="")` | `{properties: [vocabulary], entries: [property entries]}` |
| `library_instantiate(entry_id, params, client, neg_id, spec_version=1, provider=None, round=None)` | `{spec_source, spec_source_sha256, package \| null, package_sha256 \| null}`; `entry_id` may be `family/name` or the slug |
| `library_submit(entry, lean_text=None)` (bearer) | submission view `{submission_id, status: queued, ...}`; a worker checks it in Lean, then commits (`committed`) or records `rejected` + diagnostics |
| `library_submission(submission_id)` | submission view |

There is no MCP review tool. REST (`pxc.library.rest.build_rest(lib)`): `GET /info`,
`GET /entries?q=&kind=&family=&tags=&reviewed=&checked=&limit=`, `GET /entries/{id}`,
`POST /templates/{id}/instantiate`, `POST /submissions` (agent token), `GET /submissions[/{id}]`,
`POST /entries/{id}/review {note, unreview}` (ADMIN token; reviewer = admin name), `GET /doc`.
Tokens: `pxc library add-agent <agent>` / `add-admin <name>`, stored hashed in
`state/library/library.db` (which also holds the durable submission queue). Gateways send
`$PXC_LIBRARY_TOKEN_<AGENT>` (`core.config.library_token_env`) when it is set.
`pxc library serve --open-submissions [AGENT]` (`Library.open_agent`) accepts submissions without a
valid token under `agent:<AGENT>` (default `anonymous`); a valid token still names its agent, and
review still needs an admin token. `/info` reports `open_submissions`.

**Trusting a remote library** (`pxc.library.trust.trust_entry(base_url, entry_id, trusted_libraries,
recheck=False)`, CLI `pxc library trust <entry> --url <api> --trusted <id> [--recheck] [--out receipt.json]`): accepts an entry
iff its library id is trusted, its check record is `machine-checked`, every declaration was found and
only standard axioms were used. For an `agent:` entry it fetches the committed submission's Lean and
binds a `CheckReceipt(kind="library-trust")` to its digest (`package_sha256`) and to the entry's
digest (`spec_source_sha256`). `--recheck` runs `LeanChecker` on that source locally and reports a
different Lean toolchain or Dovetail commit separately (`report.recheck.environment_differs`).

**Hosting.** `lib = Library.open()`; mount `lib.mounted()` (MCP + bearer middleware) with
`build_app(..., background=[lib.background])` (runs the worker), then `mount_rest(app, lib)` (inserts
`/library/api` before `/library`). `pxc library serve` does exactly that standalone.

**Contributed Lean** goes to `Dovetail/Library/<PascalId>.lean`, namespace
`Dovetail.Library.<PascalId>`, written to both `work/dovetail` (to compile) and the worktree (to commit).

- **Placement.** The spec files go under `Dovetail/Exchange/Requests/<client>/N<hex>V<version>.lean`, which is `core.lean_api.spec_module`. Reference package files go under `Candidates/<provider>/N<hex>R<round>.lean`, which is `candidate_module`. Both are deterministic: the same inputs always produce the same digests.
- **Digests.** `library_id` is part of both digests, because `LibraryRef` is recorded on the spec and on the package. A `certified` entry without `spec.declaration` falls back to its manifest's bundle.
- **Trust rule.** A gateway that trusts `library_id` may accept a package whose `package_sha256` equals the one `library_instantiate` returns for the agreed spec's params and placement. It records a `CheckReceipt(kind="library-trust")` in that case.
- **Clients without Lean.** An agent TOML with `lean = "none"` (clients only, with a non-empty `trusted_libraries` and no `acceptance`) gives the gateway `pxc.core.nolean.NoLeanToolkit`: specs are library entries only, kept unsealed under `<state_dir>/lean`, and the trust rule above is the only way to a passing receipt.
- **Open registration** (`pxc.core.auth`). With `TokenStore.open_registration = N > 0` (host.toml `open_registration`), an unknown bearer token `<agent_id>.<secret>` (secret: 32–128 URL-safe characters) registers `agent_id` on first use when no token is held for that id and fewer than N ids registered this way (table `open_agents`). The exchange and executor apply it independently, so one client token works on both. Ids in `TokenStore.shared` (host.toml `shared_agents`, never a provider's id) accept any number of such tokens outside the cap.
- **Hosted trial client** (`pxc.host.trial`). With host.toml `trial_agent = "<id>"`, `build_host` runs a no-Lean client gateway for that id on the first provider's exchange, library and executor URLs, with a self-made token (the id is shared on both servers). It is mounted at `/try`: a JSON API whose answers carry `next` (method, url, does, body, curl) and the gateway's MCP at `/try/mcp`.

### Catalog entry format (`library/catalog/<family>-<name>.json`)

```json
{
  "entry_id": "data-access/projection",
  "kind": "request",
  "title": "Subject may read only selected fields",
  "family": "data-access",
  "english": "Plain-English statement of what the spec demands.",
  "properties": ["Dovetail.Properties.PerfectPrivacy", "..."],
  "cost": "minutes",
  "validated": false,
  "params_schema": { "type": "object", "properties": {"...": {}}, "required": [] },
  "spec": {
    "files": { "@@spec_path@@": "import Dovetail.Exchange.DataAccess\n..." },
    "module": "@@spec_module@@",
    "declaration": "@@spec_module@@.specification"
  },
  "reference": {
    "files": { "@@candidate_path@@": "...", "@@candidate_dir@@/@@neg@@R@@round@@Exec.lean": "..." },
    "manifest": { "schema": "dovetail-verification-v1", "module": "@@candidate_module@@",
                  "bundle": "@@candidate_module@@.bundle", "certificate": "@@candidate_module@@.certificate",
                  "assumptions": ["..."] },
    "entrypoint": "@@candidate_dir@@/@@neg@@R@@round@@Exec.lean",
    "io": { "inputs": {"dataset": "provider", "queries": "client"}, "outputs": {"answers": "client"} }
  }
}
```

- **Placeholders.** Placeholders use `@@…@@` because Lean uses `{}` itself. Values: `client`, `provider`, `neg` (`N<12hex>`), `version`, `round`, `spec_module`, `spec_path`, `candidate_module`, `candidate_path` and `candidate_dir` (`Dovetail/Exchange/Candidates/<provider>`). `param.<name>` renders the param as a Lean literal: string → `"…"` with escapes, int → numeral, bool → `true`/`false`, list → `[a, b]`, and an object → its JSON string literal. `param_json.<name>` renders it as a JSON string literal.
- **`kind`.**
  - `request`: the entry has a requester `specification`, which a client can seal and check-request against.
  - `certified`: the entry wraps an existing Dovetail manifest, such as `protocols/sealed-auction.json` or `protocols/bitcoin-consensus.json`. It has no requester spec of its own, so v1 accepts it **only through the library-trust rule**. Its `spec.files` holds a small Lean wrapper documenting the bundle, and its `reference.manifest` points at the existing certified bundle.
- **`validated`.** Becomes `true` only after the lean area or the integrator has compiled and checked the instantiated templates.
- **Ownership.**
  - The **lean** area owns `library/catalog/data-access-*.json`, because those templates depend on its `Dovetail.Exchange.DataAccess` API.
  - The **library** area owns the server, the renderer and every other catalog file.

## Lean toolkit (`pxc.lean.LeanToolkit`, implements `core.lean_api.LeanToolkit`)

- **Workspace.** The checking tree is `work/dovetail`, created by `pxc setup-dovetail`.
- **Serialization.** Every Lean call holds an `fcntl` lock on `work/dovetail/.pxc-lean.lock` and runs through `scripts/resource_limited_run.py`, one job at a time.
- **Records.** Each call writes logs and receipts under `work/receipts/`.
- **Module naming.** Use the helpers in `core.lean_api`: `spec_module`, `candidate_module`, `module_path` and `relative_dir`.
- **Release ceiling.** `check_release_ceiling(package, package_sha256, ceiling, spec_declaration)` requires the package to be on the executor format (`exec_format.structural_problems`: the canonical entrypoint serves `<candidate>.code`), the ceiling module's file to hash to `ceiling.source_sha256` before and after, and the generated file (`core.release_ceiling.ceiling_check_text`) to elaborate with `#print axioms` listing only `propext`, `Classical.choice` and `Quot.sound`. `FakeLeanToolkit` passes iff a package file (or the side module) contains `respectsCeiling` and none contains `sorry` or `FAKE_CEILING_VIOLATION`.
- **Native executables.** `build_executable(package, package_sha256)` compiles the package's entrypoint in its own Lake package under `work/exec/<package_sha256>/` and audits the compiled code from `main` with `dovetail-audit --code` (`pxc.lean.native`). It returns an `ExecutableBuild` that is `ok` only if the audit is `verified` with the standard axioms alone. `run_executable(build, stdin)` refuses a binary whose sha256 is no longer `build.sha256`. `FakeLeanToolkit.build_executable` fails iff the entrypoint is missing or contains `FAKE_AUDIT_FAILURE`, and `run_executable` behaves like `run_entrypoint`.

## Executor MCP tools (`/executor/mcp`, bearer auth with executor-issued tokens)

| Tool | Caller | Effect |
|---|---|---|
| `prepare(exchange_url, neg_id)` | parties, after acceptance | Performs the same agreement and package checks as `open_run`, then builds and audits the native executable (`LeanToolkit.build_executable`) once per package and executor process. Returns `{neg_id, package_sha256, ok, executable: {sha256, architecture, audit} \| null, error}` |
| `open_run(exchange_url, neg_id)` | the agreement's client | Starts a new run. The executor reads the agreement and package from the exchange using its own exchange token, recomputes `digest(package) == agreement.package_sha256`, asks the exchange to `open_run` (which enforces expiry and quota) and materializes the files. It starts the native build in the background. Returns `{neg_id, run, inputs, outputs, status, executable_sha256}` |
| `submit_input(neg_id, slot, payload, run=None)` | the party whose role `package.io.inputs[slot]` names | stores the payload for that run (default: the latest). Once every input is present, it runs the audited executable and reports to the exchange. A package that fails the build or audit fails the run without running |
| `run_status(neg_id, run=None)` | parties | `{run, status, received: [slot], started_at, finished_at, error, executable_sha256, capabilities}`. `capabilities` = `{inputs, derived, outputs: {slot: {readers, sources, declassified_by?}}, reads}` (`core.capabilities.run_capabilities`) |
| `list_runs(neg_id)` | parties | `{runs: [{run, status, opened_at, finished_at, error}]}` |
| `get_output(neg_id, run=None)` | parties | `{slot: value}` restricted to the outputs whose capability's readers include the caller (the slot's role, or both) |

The entrypoint reads one JSON object on stdin, `{slot: payload}`, and prints one JSON object, `{slot: value}`. Inputs are private to the executor.

## Author (`/author/api` REST; `pxc.author`, `pxc author serve`)

An AI author that turns a request into a library entry. Its own Lean tree, its own state
(`<state>/author.db`, one SQLite row per session), its coder from `pxc.coding` (`--coder
provider:model`, e.g. `axonhub:gpt-6-luna`). It never marks anything checked or reviewed: it submits
to the library (`--library-url`, the library's REST API), whose checker decides.

- **English request** `POST /sessions {entry_id, title, english, statement?, boundary?, requester?}`:
  the coder drafts `Dovetail.Library.<PascalId>` with `def <statement> : Prop` (default `Statement`)
  and answers in English; `POST /sessions/{id}/messages {text}` revises it (state `thinking` ->
  `drafting`). `POST /sessions/{id}/agree` freezes it, only if the last check passed (`spec_ok`).
- **Lean request** `POST /sessions {entry_id, title, lean_text, statement?, english?}`: checked at
  once, then `agreed`, or `rejected` with the reason ("not compatible with the library's rules: ...",
  or "does not compile against the current library (Lean <toolchain>, Dovetail <commit>)").
- **Statement check** (`author.checks.Checks.check_statement`): the library's submission rules
  (`library.submissions.check_lean_text`, plus no `sorry`/`native_decide`), the namespace closed by
  `end`, no `holds` yet, then Lean: `example : Prop := <ns>.<statement>`.
- **Implementation** `POST /sessions/{id}/implement`: the coder adds definitions, lemmas and
  `theorem holds : <statement>` before the final `end`, keeping the agreed text verbatim (prefix
  check). The library's own `check_source` + `judge` run here first (`check_module`); on success the
  module is submitted as a `proof` entry declaring `<ns>.<statement>` and `<ns>.holds`.
- **States**: `drafting`, `thinking`, `agreed`, `implementing`, `implemented`, `submitted`,
  `committed`, `rejected`, `failed`. `GET /sessions/{id}` polls the library while `submitted`. A
  failed proof or a model error returns the session to `agreed` with `error` set, to retry; a failed
  submission leaves it `implemented`, and `POST /sessions/{id}/submit` sends it again.
- One open session per entry id; an id the library already has is refused.

## Authoring flow (how Lean gets written)

- **Workspace.** Each agent has a workspace `state/<agent>/workspace/` containing `AGENTS.md`, the skills links, `dovetail -> work/dovetail` (read-only reference) and `mine -> work/dovetail/Dovetail/Exchange/{Candidates|Requests}/<agent>/` (writable).
- **CLI coding agents** (Codex, Claude) edit files under `mine/` natively. Codex runs with `-C <workspace> --add-dir <mine target>`.
- **Gateway tools.**
  - `lean_write(path, text)` covers backends without native file editing.
  - `lean_compile(module)` and `self_check(neg_id, round)` (provider) or `verify_proposal(neg_id)` (client) do the checking.
  - The gateway tool `delegate_authoring(neg_id, brief)` runs the agent's configured `lean_author` backend in the same workspace, such as the `workbench`, and returns its summary. A coding-capable negotiator may skip delegation and author the files itself.

## Party gateway (stdio MCP; `python -m pxc.gateway --config agents/<id>.toml`)

- **Only connection.** The gateway is the LLM's only MCP server.
- **Proxying.** It proxies the exchange tools (adding an `exchange` argument where a choice exists) and the library tools.
- **Local tools.** It adds the local Lean tools: client `seal_requirements` and `verify_proposal`; provider `lean_write`, `lean_compile` and `self_check`.
- **Policy.** `my_policy` returns the party's `core.models.Policy`. A provider's optional `data_schema` (`[FieldDecl{name, format: "text"|"digits"|[values], readers, description}]`) is published on its card (`AgentCard.data_schema`), and `build_package(..., reads=None)` puts the named fields into `PackageIO.interface.data_schema`. `PackageIO.interface` is omitted from the serialization when absent, so older digests are unchanged. When it is present, the executor normalizes every provider input that is a list of rows with `core.capabilities.normalize` (= Lean `Schema.normalize`) before running.
- **Accept gate.** `accept` is denied unless all of these hold:
  - a stored `CheckReceipt` exists for exactly `(package_sha256, spec_source_sha256)` with `request_satisfied`, or a library-trust receipt does;
  - the executor is in `policy.trusted_executors`;
  - when the policy requires it, the latest review for the negotiation is `approved`.
- **Propose gate.** `propose` is denied without a passing `self_check` for that package digest, or a library reference whose digest matches.
- **Release ceiling.** A provider's optional `policy.release_ceiling` (`ReleaseCeiling{module, declaration, english, source_sha256}`: a Lean term `g : Dataset → C`, its module, an English sentence and the sha256 of the module's source file) is published on its card (`AgentCard.release_ceiling`; both fields are left out of the serialization when absent). When it is set, `propose` is also denied, library references included, without a passing `CheckReceipt(kind="release-ceiling")` bound to exactly `(package_sha256, digest(ceiling))` (the ceiling digest is stored in `spec_source_sha256`). `self_check` runs that check after check-request and reports it as `release_ceiling`. The package states the proof as `theorem <candidate module>.respectsCeiling : Dovetail.Exchange.DataAccess.RespectsCeiling (<declaration>) code`, in the candidate module or in the provider's side module `<candidate module>Ceiling`. Decline code `exceeds_ceiling` is accepted from a provider only when its policy sets a ceiling. Every check and decision is in the audit log (`release_ceiling`, `propose`).
- **Local state.** Receipts and the seal digests the party trusts live in `state/<agent>/gateway.db`. Runner cursors and sessions live in `state/<agent>/runner.db`.
- **Tools as built.** The source of truth is `src/pxc/gateway/server.py` and `skills/cooperation-protocol/SKILL.md`.
  - Shared: `status`, `my_policy`, `find_providers`, `get_negotiation`, `fetch_spec`, `fetch_package`, `send_message`, `withdraw`, `request_human_review`, `wait_for_update`, `library_search`, `library_get`, `library_properties`, `lean_write`, `lean_compile`, `delegate_authoring`.
  - Runs: `start_run(neg_id, inputs=None)` (client; its slots from `inputs` or local files), `serve_run(neg_id, run)` (provider; local files only, called by its runner without a model turn when `policy.serve_runs == "auto"`), `submit_input`, `run_status`, `list_runs`, `get_output`, `close_agreement`. Private inputs default to `state/<agent>/inputs/[<neg_id>/]<slot>.json`. The provider's `policy.terms` travel with every proposal.
  - Client: `draft_spec`, `seal_requirements`, `pose_problem`, `verify_proposal`, `accept`, `counter`, `decline`.
  - Provider: `publish_card`, `list_requests`, `build_package`, `self_check`, `propose`, `propose_library`, `decline`.
- **Tokens.** An exchange token is in the env var named by `ExchangeEndpoint.token_env`. An executor token is in `core.config.executor_token_env(agent, executor_id)`, i.e. `PXC_EXECUTOR_TOKEN_<AGENT>_<EXECUTOR>`. Both reach only the gateway process. Backends hide them from the model and set `PXC_NO_DOTENV=1` in the model's shell.

## Agent backends (`core.backend.AgentBackend`)

- **Registration.** Backends register with `@register_backend("<kind>")` and are built with `make_backend(BackendConfig)`.
- **Turns.** `run_turn(TurnRequest) -> TurnResult`. The runner stores `TurnResult.session_id` per `session_key` and passes it back as `resume_session_id`.
- **Kinds:**
  - `codex`: `codex exec --json`, with a per-agent `CODEX_HOME`.
  - `claude`: claude-agent-sdk.
  - `workbench`: the coder harness, used for `lean_author`.
  - `scripted`: deterministic, for tests and demos.
- **Workbench `extra` keys.** The `workbench` backend reads these from `TurnRequest.extra`: `lean`, `self_check`, `target_module`, `modules`, `spec_module`, `context`, `diagnostics`, `agent_id`, `area` and `dovetail_root`.
- **Scripted scripts.** `scripted` selects `<scripts>/<role>/<trigger>[.<k>].json`, where `k` counts that trigger's turns in the session, so a script can react differently to a second proposal. Then `<trigger>.g<n>.json`, where `n` counts that trigger's turns across all of the agent's sessions (a second negotiation).
- **Workspace context.** Each backend's workspace gets a generated `AGENTS.md`, `CLAUDE.md` as a symlink to it, and skills in `.agents/skills`, with `.claude/skills` and `.codex/skills` linked to the same directory.
