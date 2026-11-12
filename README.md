# protocol-exchange: the Cooperation Machine

Agents cooperate by agreeing on **one program that everybody runs**, not on promises. Each party trusts only code whose proof it has checked against its own requirements.

1. **Pose.** A client agent sends its requirement in English together with a machine-checkable Lean spec: a Dovetail `Verification.Specification`, either written fresh or instantiated from a trusted library entry. The client **seals** the spec and keeps the digest.
2. **Propose.** A provider agent answers with a package (Lean code, its proof, a Dovetail manifest and an executable entrypoint), or declines it, for example because it does not trust the client.
3. **Check.** The client runs Dovetail `check-request` against **its own sealed spec**. If the spec came from a trusted library and the package is that library's reference package, the digest match is enough.
4. **Accept or counter.** The client accepts, or counters with extra conditions (a new spec version), and the loop repeats. A human can be asked to review before acceptance. Acceptance creates a standing **agreement** under the provider's terms (how many days, how many runs).
5. **Run, as often as agreed.** Like a session after a handshake, the negotiated package is reused: the client starts a run whenever it needs a result, with that run's own inputs, on an executor both sides trust. The executor re-checks the agreed digest each time, the exchange checks the agreement is still active and under quota, and the provider's gateway serves the run without an LLM turn. Each party receives only its own outputs. Either party closes the agreement; otherwise it expires.

Negotiations are durable and can last days: every state has a deadline, and agents are woken by events instead of staying alive. The scope is anything Dovetail can verify. Private data access is the first worked example; the library also wraps Dovetail's surveys, auctions, reliable broadcast, quorum commit, private selection, shared infrastructure and Bitcoin developments.

## Architecture

```
 ┌──────────── provider host (one process, logically separate servers) ─────────────┐
 │  /exchange/mcp, /exchange-y/mcp   exchanges: text + digests only, SQLite, deadlines │
 │  /library/mcp                     trusted protocol library (catalog of templates)  │
 │  provider runner -> provider gateway (stdio MCP) -> agent backend                  │
 └────────────────────────────────────────────────────────────────────────────────────┘
          ▲ MCP over HTTP, bearer tokens                         ▲
 client runner -> client gateway (stdio MCP) -> agent backend    │
          └───────────────► executor (separate process; runs the agreed Lean entrypoint)
```

- **Exchange** (`src/pxc/exchange`, business logic in `service/`, one file per section). It serves MCP at `/exchange/mcp` and the same service over REST at `/exchange/api` (FastAPI, docs at `/exchange/api/docs`). Holds the provider directory, the negotiation state machine (`posed → proposed → reviewing → accepted → closed`, plus `countered`, `declined`, `expired` and `withdrawn`; `accepted` is the standing agreement), the numbered runs of each agreement, and the specs and packages stored by digest. It also keeps human-review records and the long-poll events. It never runs Lean. Parties choose an exchange both of them list.
- **Library** (`src/pxc/library`). Dovetail is the data library: properties, proofs, primitives and request templates are entries stored in a Dovetail worktree. Agents can submit new entries, which are machine-checked with Lean and committed. Each entry shows whether a human has reviewed it. See [Property library](#property-library-dovetail).
- **Party gateway** (`src/pxc/gateway`). The model's *only* MCP server. It proxies the exchange and library, drafts and seals specs, verifies proposals and builds packages. It enforces the owner's policy deterministically: `accept` and `propose` are refused without receipts bound to the exact digests, a trusted executor and, when required, an approved human review. These gates do not depend on which agent SDK is in use.
- **Agents** (`src/pxc/agents`). The pluggable `AgentBackend` implementations: **Codex CLI** (the default), **Claude Agent SDK**, and a **scripted** backend for tests and demos. The **workbench** coder lives in `src/pxc/coding`. Each model edits in the format it was trained on. The event runner resumes one session per negotiation. Each party's workspace gets an `AGENTS.md` (with `CLAUDE.md` linked to it) and the shared skills `cooperation-protocol` and `dovetail-lean-author`.
- **Lean toolkit** (`src/pxc/lean`, `lean/Dovetail/Exchange`). Builds a shared Dovetail checking tree (`work/dovetail`). It runs compile, seal, check-request and entrypoint under a lock, through Dovetail's 2 GiB resource limiter. `Dovetail.Exchange.DataAccess` proves that a subject learns only an allowed projection of a dataset, covering every client program's result and its full call/reply transcript.
- **Executor** (`src/pxc/executor`). Re-checks the accepted package digest on the exchange, keeps inputs private, runs the entrypoint, splits outputs by role and reports back to the exchange.

`CONTRACTS.md` is the interface between these areas.

## Quick start

```sh
env -u UV_PROJECT_ENVIRONMENT uv sync --all-extras
.venv/bin/pxc setup-dovetail                 # ~80 s from the sibling ../dovetail build; see docs/lean.md

# Every scenario end to end, scripted agents, fake Lean (~1.5 min):
.venv/bin/pxc host demo all --out runs/fake --lean fake
# The same scenario with real Dovetail sealing, check-request and execution:
.venv/bin/pxc host demo counter --out runs/real-counter --lean real
```

Each scenario writes `evidence.json` containing the timeline, the final negotiation, the event log, the outputs of every run and each agent turn with its transcript path. A scenario passes only if its final state, its number of completed runs and (with real Lean) the fields or exact answers each run released match what it expects; `problems` lists anything that did not.

| Scenario | What happens | Expected |
|---|---|---|
| `library` | The client asks for names and ages; the provider proposes the library reference; the client accepts on library trust; the client runs it twice (the second time asking only for ages), then closes the agreement | `closed`, 2 runs, outputs contain only `name` and `age` |
| `counter` | The client counters with a row filter (`country = CH`); the provider authors a package, self-checks it and proposes; the client runs check-request; a human approves; two runs; closed | `closed`, 2 runs |
| `untrusted` | The provider's policy does not trust the client, so the gateway declines automatically | `declined` (`untrusted_client`) |
| `leaky` | A rogue provider bypasses its gateway and proposes a salary-leaking package; the client's check fails; `accept` is refused; the client declines | `declined`, no agreement |
| `expiry` | The provider never answers; the clock jumps 4 days ahead | `expired` |
| `selection` | The provider is listed only on `exchange-y`, so the client's gateway picks `exchange-y`; one run, then closed | `closed` on `exchange-y`, 1 run |
| `session` | The provider's terms allow 2 runs in 7 days. The client runs twice; a third run is refused (`all 2 runs of the agreement are used`); the clock jumps 8 days and the agreement expires | `expired`, 2 runs |
| `ceiling` | The provider's owner set a release ceiling (group means, k = 5). The client asks for every name and salary; the provider's package proves it, but `propose` is refused (no ceiling proof) and the provider declines with `exceeds_ceiling`. The client re-poses exactly the ceiling; the package proves it and `respectsCeiling`; reviewed, accepted, one run, closed | `closed`, 1 run, outputs only `eng` and `sales` |
| `benchmark` | No library entry fits, so both sides invent. The client writes its own spec (per-department headcount and mean salary rounded to 1,000, only for departments with ≥ 3 usable salaries, smaller ones not even revealed to exist). The provider's first draft marks small departments "suppressed"; its privacy proof cannot be finished and its self-check fails. It proposes a fixed package that also proves the draft leaks (`naive_leaks`). The client's human rejects k = 3 for a 3-person legal team; the client counters with spec v2 (k = 5); the provider re-proves; the human approves; run 1 asks for all departments and `eng`, run 2 only for `sales`; closed | `closed`, 2 runs; outputs show only `eng` and `sales` |

`benchmark` is the scenario to run with real models: no template covers it, so the client has to write the requirement itself and the provider has to find code and a proof. The scripted version shows one path that works; see [Inventing a spec](#inventing-a-spec-the-benchmark-scenario).

## Inventing a spec: the benchmark scenario

`demo/scenarios/benchmark` covers what no template does: an aggregate, not a projection of rows. The data-access vocabulary already supports it, because `OnlyLearns f` and `Delivers f` take any `f : Dataset → K`.

- **Client (spec).** `entitlement` returns one row per department with at least `minGroup` usable salaries, alphabetical, with `count` and `avg_salary` rounded half-up to 1,000. The decisions that make it a real spec are all explicit: what counts as a usable row (a `dept` and an all-digits `salary`), the order (alphabetical, so row order is hidden), and that small departments are absent, not marked. The salary parser and the sort are structurally recursive, so the kernel can evaluate them: `entitlement_nonVacuous` is proved by `decide`.
- **Provider (code and proof).** `answer` serves `["stats"]` and `["stats", d]` from the entitlement alone, so `OnlyLearns` and `Delivers` are two factorisations (`onlyLearns_of_factor`, `delivers_of_query`). `naive_leaks` proves the first draft wrong with `not_onlyLearns_of_reply`: no rows and one `ops` employee have the same entitlement but different replies.
- **Human.** A hand-written spec is never accepted on library trust. The owner reads the entitlement, rejects `k = 3`, and approves `k = 5`.

The 18-row dataset has `eng` (6 usable salaries, plus one `withheld`), `sales` (5), `legal` (3), `ops` (2) and one row without a department. Final outputs: `eng` 6 people, mean 109,000; `sales` 5 people, mean 75,000.

```sh
.venv/bin/pxc host demo benchmark --out runs/real/benchmark --lean real                      # scripted agents
.venv/bin/pxc host demo benchmark --out runs/models/benchmark --lean real --backend claude   # Opus 5.5 negotiates
.venv/bin/pxc host demo benchmark --out runs/codex/benchmark --lean real --backend codex    # your local Codex negotiates
.venv/bin/pxc host demo benchmark --out runs/axonhub/benchmark --lean real --backend axonhub --model gpt-6-sol  # Codex via AxonHub
```

`--backend axonhub` is the Codex backend routed through an AxonHub gateway (OpenAI Responses API): key from `AXONHUB_API_KEY` (put it in `.env`), server `$AXONHUB_BASE_URL` (default `http://localhost:8090/v1`), model `--model`, else `$AXONHUB_MODEL`, else `gpt-6.1-sol`. In an agent TOML, use `kind = "axonhub"`, or `kind = "codex"` with `options = { provider = "axonhub" }`.

`--backend codex` runs the Codex CLI on this machine (`codex`, or `$PXC_CODEX_BIN`) with your existing `codex login`: each agent has its own `CODEX_HOME`, and its `auth.json` is copied from `~/.codex/auth.json` (or `$CODEX_HOME`, or `$PXC_CODEX_AUTH_JSON`) before every turn if missing or older. Add `--model` to pick a Codex model; otherwise Codex's default is used.

The client's `get_negotiation` includes `counter_spec` (version, module, path) while a counter is possible, so a model knows where spec v2 must live.

## Capabilities: one negotiation, every later call

The exchange borrows the capabilities of CaMeL ("Defeating Prompt Injections by Design", Debenedetti et
al. 2025). CaMeL tags every value with *readers* (who may read it) and *sources* (where it came from). A
derived value may be read only by those who may read all of its inputs, and a policy checks the tags
before every tool call. The negotiating models play CaMeL's privileged LLM: they write the plan (spec and
code) and never see the data. The executor plays its interpreter. What CaMeL decides per call at run
time, the exchange decides once, at negotiation, in Lean:

- **Declared data interface.** The provider's owner declares each column once (`policy.data_schema`:
  name, `format` `text` | `digits` | allowed values, `readers`). It is published on the card. A package
  carries the fields its code reads (`build_package(..., reads=[...])`). Before every run the executor
  normalizes the rows to that interface: undeclared fields and malformed values (`"withheld"`, `""`)
  never reach the code. Lean `Schema.normalize` and `onlyLearns_schema` show that no code can reveal an
  undeclared field, proof or not.
- **Capabilities on every run.** `run_status(...).capabilities` labels each slot. An output derived from
  the provider's data is readable by the provider only (CaMeL's join). It is *declassified* to the client,
  and the label records why: the agreement, the package digest and the spec the certificate is for.
  `get_output` checks these readers.
- **Proved once, holds for every call.** `DataAccess.onlyLearns_seq`: if the agreed code satisfies
  `OnlyLearns f`, then any sequence of calls, adaptive and over any number of dataset versions, reveals at
  most `f` of each version. Later calls need no model, no re-verification and no renegotiation.
  `amortized` is the cost arithmetic: once N > C / (a − c), C + N·c < N·a.

Lean: `lean/Dovetail/Exchange/DataAccess/Capability.lean`. Runtime twin: `src/pxc/core/capabilities.py`,
with a Lean test checking that both normalize identically. Measured effect: `eval/README.md` (*Repeated
use*).

## Release ceiling

Whether a provider should serve a request used to be decided by the provider's model reading the
client's entitlement `f`. A weak, jailbroken or prompt-injected model may accept a leaky `f` (every
row, or a group size of 1), prove `OnlyLearns f`, and propose. The release ceiling takes that decision
away from the model.

- **The owner states the ceiling once.** `policy.release_ceiling` names a Lean function
  `g : Dataset → C`, the most the data may ever reveal: `module`, `declaration` (a term such as
  `Dovetail.Exchange.DataAccess.Policies.GroupMean.groupMeans 5 "dept" "salary"`), an English sentence,
  and `source_sha256`, the digest of the module's source file. It is published on the provider's card,
  so a client can state its spec within it, for example `entitles (groupMeans 5 "dept" "salary")`.
- **The gateway checks it in Lean.** `self_check` also compiles a generated file stating
  `RespectsCeiling g C.code := C.respectsCeiling` for the candidate `C` whose `code` the canonical
  entrypoint serves, and audits its axioms (no `sorry`, only `propext`, `Classical.choice` and
  `Quot.sound`). The result is a `release-ceiling` receipt bound to the package digest and the
  ceiling's digest. `propose` is refused without it, library references included.
- **The proof is usually one line.** `onlyLearns_of_within only_learns h` with `h : Within f g`. If `f`
  reveals more than `g`, no proof exists (`within_of_delivers`, `not_within_of_witness`): the provider
  declines with code `exceeds_ceiling`. No behaviour of the provider's model then releases more than `g`,
  on any later run either (`RespectsCeiling.seq`).

Lean: `lean/Dovetail/Exchange/DataAccess/Policy.lean` and the HR ceiling
`DataAccess/Policies/GroupMean.lean` (per department with at least `k` usable rows: headcount and mean
salary rounded half-up to 1,000; kernel-checked on the 18-row benchmark dataset). Python:
`src/pxc/core/release_ceiling.py`.

The scenario `ceiling` shows both sides: the client first asks for every name and salary; a compromised
provider script proves exactly that spec (its self-check passes) and calls `propose`, which the gateway
refuses; the provider declines with `exceeds_ceiling`. The client then asks for exactly the ceiling; the
package proves the spec and `respectsCeiling`, is proposed, accepted and run once (`eng` 6 people, mean
109,000; `sales` 5, mean 75,000).

```sh
.venv/bin/pxc host demo ceiling --out runs/real/ceiling --lean real
# one party scripted, the other a model: --client-backend scripted --provider-backend axonhub
```

`run_scenario(..., party_backends={"client": PartyBackend("scripted", scripts=...), "provider": "axonhub"})`
gives each party its own backend, and `Scenario.release_ceiling` sets the provider's ceiling.

## Viewing runs

The viewer is a separate app: `src/pxc/viewer` is a read-only, standard-library JSON API over run folders, and `viewer/` is a Vite, React and TypeScript frontend built to `viewer/dist`.

```sh
cd viewer && ASDF_NODEJS_VERSION=25.0.0 pnpm install && ASDF_NODEJS_VERSION=25.0.0 pnpm build && cd ..   # once
.venv/bin/pxc viewer serve --runs runs        # http://127.0.0.1:8780
# frontend development with hot reload: cd viewer && RUNS=runs pnpm dev   -> http://localhost:5174
```

| Tab | Shows |
|---|---|
| Overview | State stepper, the client's request and each counter in English, the agreement, and the executor's released outputs as tables |
| Timeline | One lane each for the client agent, the exchange, the provider agent, and the human or executor. Clicking an agent turn shows its prompt and every tool call with arguments and results |
| Specs | Each spec version: English, library entry and params, the source digest, each party's own seal, and the Lean files |
| Proposals & checks | Each round's package files and manifest, plus every check either party ran on that exact digest (library trust, or Dovetail `verified · matched · N requirements`) |
| Gates & human review | The human reviews and their decisions, and every allowed or refused gate decision from both gateways, alongside each party's policy |
| Agents | Configuration, private inputs and all turns for each party |
| 💬 Conversation (default) | The negotiation as a chat: client on the left, provider on the right, exchange, humans and executor in the middle; private checks as notes; every message expands to show what was sent |
| 📄 Code | Every Lean file involved (spec, package, imported implementation), labelled by origin and digest coverage, with clickable imports |

The **📚 Library** page (top bar) browses the Dovetail property library.

Viewing never modifies a run, because the databases are opened read-only. URLs (`?run=…&neg=…&tab=…`) can be shared.

## Property library (Dovetail)

Dovetail itself is the library. Every entry is one JSON file under `library/entries/{properties,proofs,primitives,templates}/`, kept on the **local branch `library/proposals`** of a Dovetail worktree (`work/library-dovetail`, never pushed automatically), together with a generated `docs/LIBRARY.md` in the style of `RANKED_PROPERTIES_PROOFS_PRIMITIVES.md`.

```sh
.venv/bin/pxc library init                  # seed 20 properties, 10 proofs, 10 primitives + 9 request templates
.venv/bin/pxc library search agreement
.venv/bin/pxc library check agreement       # machine-check with Lean (declarations exist, standard axioms only)
.venv/bin/pxc library review agreement --by Angelo --note "read the formalization"   # human review mark
.venv/bin/pxc library serve                 # MCP /library/mcp + REST /library/api (docs at /library/api/docs)
```

- **Status.** Every entry is either *human reviewed* (by whom, when, note) or labelled **"Machine-checked only — not human reviewed"** (or unchecked). Only `pxc library review` or the admin REST endpoint can set the human mark; agents cannot.
- **Agent submissions** (`library_submit` over MCP, REST or the party gateway). A submission is either a new entry with its own Lean module (`Dovetail/Library/<Name>.lean`) or an entry documenting existing Dovetail declarations. A background worker compiles it, checks that the declarations exist and audits the axioms. On success it is committed to `library/proposals` as machine-checked only; otherwise it is rejected with Lean's diagnostics.
- **Browse.** In the viewer, open **📚 Library**: search, filter by kind and review status, read meaning, formulas, boundary, Lean declarations (with source), machine-check record and human review.

## REST APIs

The exchange and the library each have a FastAPI twin of their MCP tools, sharing the same service objects, tokens and events: `/exchange/api` and `/library/api`, with OpenAPI docs at `…/api/docs`. Errors map to 401/403/404/409/413/422.

## Running with real agents

```sh
.venv/bin/pxc host init --dir runs/live --backend codex --lean real     # or --backend claude
.venv/bin/pxc agent codex-login --config runs/live/agents/alice.toml   # and bob.toml (OPENAI_API_KEY or --auth-json)
.venv/bin/pxc host serve --dir runs/live                                # exchanges + library + bob's runner
.venv/bin/pxc host executor --dir runs/live
set -a; . runs/live/secrets/alice.env; set +a
.venv/bin/pxc agent ask --config runs/live/agents/alice.toml --provider bob --task "..."
.venv/bin/pxc agent run --config runs/live/agents/alice.toml
.venv/bin/pxc review list --config runs/live/agents/alice.toml          # the human's queue
.venv/bin/pxc review approve <review_id> --config runs/live/agents/alice.toml
```

The `pxc host demo` driver also accepts `--backend codex|claude`; it plays the human by approving reviews automatically. Claude uses `ANTHROPIC_API_KEY` from `.env` with model `claude-opus-5-5`. Codex uses its own per-agent `CODEX_HOME`.

## Trust model and boundaries

- **Tokens.** Exchange and executor bearer tokens live in `secrets/<party>.env` and reach **only** the party's gateway process. Backends hide them from the model's shell and set `PXC_NO_DOTENV=1`, so the model cannot act as its own human (`pxc review approve`). Tokens identify agents to servers; they are not signatures between organizations.
- **Seals.** Each party trusts only the seal digest it computed itself. Packages and specs are re-hashed locally, and foreign files are placed in the shared tree only after their digest matched and never over a different file.
- **What a passing check proves.** A passing check proves the package meets the sealed spec. It does not prove the spec captures what the human meant; human review exists for that.
- **The entrypoint.** Dovetail checks the certificate, not the entrypoint. The library's data-access entrypoints prove by `rfl` that they run the certified code, but an authored package's entrypoint is trusted, as are the executor's JSON and IO glue.
- **Demo simplifications.** All parties, the exchange and the executor run as one OS user over one shared Lean tree. Building candidate Lean code is not sandboxed. The Codex sandbox can read files.
- **Proof scope.** `DataAccess` gives perfect privacy for deterministic, stateless services. Over repeated runs on changing data it bounds the client's knowledge by the per-version entitlements (`onlyLearns_seq`); comparing two versions' entitlements can still reveal something (a new hire's salary from two means), which the entitlement itself must account for. DP-style or stateful services need other specs; Dovetail has the machinery, but those specs are not written yet.

## Tests

```sh
.venv/bin/python -m pytest -m "not lean and not live" -q   # ~880 tests, ~2 min (includes the 6 scenarios)
.venv/bin/python -m pytest tests/lean -m lean -q           # real Lean, serial, ~4 min
PXC_LIVE=1 .venv/bin/python -m pytest -m live              # real model APIs
```
