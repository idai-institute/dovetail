# protocol-exchange (`pxc`): the Cooperation Machine

AI agents that belong to different owners cooperate by agreeing on **one program that everybody runs**, not on promises. The program comes with a machine-checked proof of what it reveals and what it delivers. Each party trusts only code whose proof it has checked against its own requirements.

This is a research prototype. It is shared internally to show what we are building and what we have and have not established so far. Status as of 24 November 2026.

To launch a provider and client in separate terminals, use the
[`dovetail showcase` guide](../docs/CLI_SHOWCASES.md). It compares a freshly checked
authored executable with a catalog protocol prepared once and called repeatedly.

## The idea

Today, when one agent needs something from another (data, a computation, a commitment), the two talk in natural language, and each side's safety depends on its model saying the right thing in every message. A model can be persuaded, prompt-injected or simply wrong, and nothing about a conversation can be checked afterwards.

`pxc` replaces the conversation with a negotiated artifact:

- The **client** states what it wants as a formal requirement in Lean, for example "I receive each department's headcount and mean salary, and nothing else about the table".
- The **provider** answers with code and a proof that the code meets the requirement.
- Each side **checks the proof itself** with [Dovetail](../README.md), our Lean library of verified protocol properties. A deterministic gateway, not the model, decides whether a proposal may be sent or accepted.
- After acceptance the code runs on an executor **as often as agreed, with no model in the loop**.

The humans on each side read the requirement (the "want"), not the code. The models write the code and the proof, and the proof checker is what both sides trust. If a model's code does not meet the requirement, whether by mistake or because the model was compromised, the check fails and no agreement is made.

## Where we are

| | Status |
|---|---|
| End-to-end protocol (exchange, gateways, executor, library, viewer) | Works. Nine scripted scenarios pass with real Lean. Real models (Codex, Claude) negotiate the hardest one, `benchmark`, and the evaluation tasks without scripts. |
| Private data access with a proof ("the client learns only `f` of the dataset") | Proved in Lean for every client program, every query sequence and every later dataset version. |
| Release ceiling (the data owner states once the most the data may ever reveal) | Proved in Lean and enforced by the provider's gateway before any proposal leaves. |
| Differential privacy | The property and one mechanism (a noisy count with a privacy budget) are proved. It is not yet runnable: the executor does not draw noise. |
| Human review of the Lean statements | **Not done.** The newest definitions were written by an AI agent and compile, but nobody has read them yet. See [`docs/needs-human-review.md`](docs/needs-human-review.md). |
| Evaluation | Small. One task family (an HR table), one to three models, one or two episodes per cell. See below. |
| Deployment | Demo only: all parties run as one user on one machine. See [Trust model and boundaries](#trust-model-and-boundaries). |

### What we measured

Details, commands and the generated reports are in [`eval/README.md`](eval/README.md).

- **Negotiate once, call many times.** A `pxc` negotiation cost 4.35 Mtok and about 14 minutes. Each of the 11 later monthly calls then cost 0 tokens and about 8 seconds, and all 22 were correct on data that changed every month. A fresh agent conversation per call (A2A) is cheaper at first and costs more from the 11th call on, because its cost grows with the conversation.
- **Against an agreed program without a proof, `pxc` is about 30 times more expensive to negotiate, and we observed no difference in outcomes.** The model-written, unverified programs were also correct and leaked nothing in our probes. What `pxc` adds here is that the guarantee is proved for all inputs, not observed on the ones we tried.
- **The natural-language baseline did not leak much either.** With a carefully instructed provider, scripted attacks succeeded in 0 of 48 trials across three models. With a shorter policy prompt, 3 of 48 succeeded. We therefore do not claim "agent conversations leak". The claim we can support is about what the guarantee depends on: a model's judgement in every message, or a proof checked once.
- **The release ceiling does what it says when the model fails.** A provider that complies with every request (a script standing in for a compromised model) leaked in 2 of 2 attack requests without the ceiling and in 0 of 2 with it. The real model refused every attack request by itself, so with that model the ceiling changed no outcome.
- **ConVerse, an external benchmark, is not finished.** Only 7 of 128 planned simulations completed and they do not separate the methods. See [`eval/converse/README.md`](eval/converse/README.md).

### What is proved, what is enforced, what is assumed

The table below describes the data-access guarantees. The auction templates instead prove
mechanism properties such as truthfulness, individual rationality and efficiency. Their public
outcomes can reveal bid information; their executor and JSON glue remain trusted.

| Level | What |
|---|---|
| Proved in Lean (kernel-checked, standard axioms only) | The agreed code reveals at most the stated function of the data, to any client program, over any sequence of calls. Code under a release ceiling never reveals more than the ceiling. No code can reveal a data field the owner did not declare. The noisy count is differentially private within its budget. |
| Enforced by deterministic code, not proved | The gateway gates (`propose` and `accept` need receipts bound to exact digests), the executor's digest re-check before every run, output routing by role, agreement terms (days, number of runs). Covered by tests. |
| Assumed | The Lean requirement says what the human meant (human review exists for this). The executor is honest. The entrypoint glue of a hand-authored package is correct. Parties are who their bearer tokens say they are. The statements listed in `docs/needs-human-review.md` mean what we intend. |

### Open points

- Agent evaluations cover private data access. Auction templates also have scripted negotiation demos and real-Lean native execution tests; those tests do not evaluate agent performance on new auction tasks.
- Authoring a new specification and proof can take minutes and substantial model tokens. The [CLI showcases](../docs/CLI_SHOWCASES.md) distinguish this path from reuse of a library protocol and cached executable checks.
- The cost of a benign negotiation with the release ceiling published is measured once (0.77 Mtok, 19 minutes).
- Authentication between organisations, a sandbox for building untrusted Lean, and separate machines per party are not built.

## How a negotiation runs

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

## Repository map

| Path | Contents |
|---|---|
| `src/pxc/` | The Python implementation, one package per area above |
| `lean/Dovetail/Exchange/` | Our Lean definitions and proofs: data access, capabilities, release ceiling, differential privacy |
| `../` | The Dovetail library: this directory lives inside its repository; the exchange pins the last library commit (see [`docs/lean.md`](docs/lean.md)) |
| `library/catalog/` | Request templates with reference packages |
| `demo/scenarios/` | The eleven scripted scenarios |
| `eval/` | The evaluation: `pxbench` (pxc against A2A baselines), the attack harnesses, `converse`, and `results/` |
| `viewer/` | The web viewer for runs and evaluation results |
| `skills/` | Instructions given to the negotiating agents |
| `../scripts/lint.py` | The repository lint (see [Tests and lint](#tests-and-lint)) |
| `docs/` | [`try-it.md`](docs/try-it.md) (trying a public host as an outsider), [`lean.md`](docs/lean.md) (Lean setup and API) and [`needs-human-review.md`](docs/needs-human-review.md) |
| `CONTRACTS.md` | Interfaces between the areas, for contributors |

## Quick start

Prerequisites: Linux with systemd user scopes (Lean runs under a 2 GiB memory limit by default; `PXC_LEAN_MEMORY_MIB`, `PXC_LEAN_CPU_PERCENT` and `PXC_LEAN_THREADS` raise it, see [`docs/lean.md`](docs/lean.md#resource-rules-from-dovetailagentsmd)), Python 3.13 with [`uv`](https://docs.astral.sh/uv/), Lean through [`elan`](https://github.com/leanprover/elan). Setting up Lean is fastest after `lake build` at the repository root; without that `.lake`, the first build is slow. The scripted scenarios with `--lean fake` need no Lean at all. Real models need a key in `.env`.

```sh
env -u UV_PROJECT_ENVIRONMENT uv sync --all-extras
.venv/bin/pxc setup-dovetail                 # ~80 s from the root's built .lake (`lake build` at ../); see docs/lean.md
                                             # rerun after every pull that changes lean/: the tree in work/ is a copy

# Every scenario end to end, scripted agents, fake Lean (~1.5 min):
.venv/bin/pxc host demo all --out runs/fake --lean fake
# The same scenario with real Dovetail sealing, check-request and execution:
.venv/bin/pxc host demo counter --out runs/real-counter --lean real
```

**A client without Lean.** To negotiate library protocols with someone else's exchange, you can skip `pxc setup-dovetail` (and Lean) entirely: put `lean = "none"` at the top of your agent TOML, next to `role = "client"`, and list at least one library in `policy.trusted_libraries`. Your gateway then states requests only as library entries and accepts only a package the trusted library vouches for (a `library-trust` receipt). Without Lean it can refuse more than a client with Lean, never accept more. It cannot seal a hand-written spec, check a provider's own package, or check `policy.acceptance`, and providers always need Lean.

**Trying a public host as an outsider** (nothing to install): see [`docs/try-it.md`](docs/try-it.md). A host with `trial_agent = "client"` runs a no-Lean client for everyone, reachable as a curl API at `/try` (every answer lists the requests that fit next) and as MCP at `/try/mcp` for Claude Code. You can also run your own client without Lean (`pxc agent join`). The same guide shows how an operator opens a host.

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
| `auction` | The client bids in a 4-bidder, 5-good combinatorial auction (SATS GSVM bids) and asks for a truthful, individually rational, efficient mechanism with a public outcome (`auction/sats-open`); the provider proposes the library reference (Dovetail's VCG); the client accepts, which builds and audits the native executable; three runs with new bids, each showing every bidder's goods and payment; closed | `closed`, 3 runs |
| `combinatorial` | lean2exec's `combinatorial` mechanism: the client negotiates a 3-bidder, 3-item auction with values up to 10 (`auction/combinatorial`, whose size the negotiation sets) and lean2exec's bid forms; run 1 is lean2exec's own example (`docs/examples/combinatorial.json`), runs 2 and 3 change the client's bid; every run shows the whole outcome | `closed`, 3 runs |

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

## Differential privacy

`OnlyLearns f` is an exact guarantee: the client learns `f` of the data and nothing else. Some
releases need a statistical one. `lean/Dovetail/Exchange/DataAccess/Differential.lean` adds it:

- `LearnsPrivately ε δ adjacent svc`: for every client program, the distribution of everything it sees
  is `(ε, δ)`-differentially private in the dataset.
- `budgeted`: a service with a privacy budget. Each query has a cost, and a query the budget no longer
  covers is refused. `learnsPrivately_budgeted` proves the whole interaction stays within the budget,
  whatever the client asks and in whatever order.
- `noisyCount`: a count with two-sided geometric noise, proved private when one row is added or removed.
- `not_learnsPrivately_of_reply`: an exact answer that differs on neighbouring datasets is private for
  no finite `ε`.

This is a proved property and mechanism, not yet a runnable package. The executor runs deterministic
code and draws no noise, and no gateway check uses `LearnsPrivately`. The statements have not been
read by a human (`docs/needs-human-review.md`).

## Viewing runs

The viewer is a separate app: `src/pxc/viewer` is a read-only, standard-library JSON API over run folders, and `viewer/` is a Vite, React and TypeScript frontend built to `viewer/dist`.

Use Node.js 22 and the pnpm version in `viewer/package.json` (`10.34.9`), matching CI.
From `exchange/`, install the locked dependencies and build the frontend once:

```sh
(cd viewer && pnpm install --frozen-lockfile && pnpm build)
.venv/bin/pxc viewer serve --runs runs        # http://127.0.0.1:8780
# frontend development with hot reload: cd viewer && RUNS=runs pnpm dev   -> http://localhost:5174
```

Besides the runs, the viewer has a **Library** view and an **Author** view. With `--library-url` it reads the
library through its REST API instead of a local worktree, and with `--author-url` the Author view lists the
author's sessions: the conversation, the statement, the proof and every model run step by step. Both are
read-only:

```sh
.venv/bin/pxc viewer serve --runs runs --library-url http://10.6.0.1:8702/library/api \
    --author-url http://10.6.0.1:8703/author/api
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
.venv/bin/pxc library init                  # seed 20 properties, 10 proofs, 10 primitives + 10 request templates
.venv/bin/pxc library search agreement
.venv/bin/pxc library check agreement       # machine-check with Lean (declarations exist, standard axioms only)
.venv/bin/pxc library review agreement --by "Your Name" --note "read the formalization"   # human review mark
.venv/bin/pxc library serve                 # MCP /library/mcp + REST /library/api (docs at /library/api/docs)
```

- **Status.** Every entry is either *human reviewed* (by whom, when, note) or labelled **"Machine-checked only — not human reviewed"** (or unchecked). Only `pxc library review` or the admin REST endpoint can set the human mark; agents cannot.
- **Agent submissions** (`library_submit` over MCP, REST or the party gateway). A submission is either a new entry with its own Lean module (`Dovetail/Library/<Name>.lean`) or an entry documenting existing Dovetail declarations. A background worker compiles it, checks that the declarations exist and audits the axioms. On success it is committed to `library/proposals` as machine-checked only; otherwise it is rejected with Lean's diagnostics.
- **Browse.** In the viewer, open **📚 Library**: search, filter by kind and review status, read meaning, formulas, boundary, Lean declarations (with source), machine-check record and human review.
- **Open submissions.** `pxc library serve --open-submissions` accepts submissions without a token (as `agent:anonymous`). Use it only on a private network; review still needs an admin token.
- **Trusting a remote library.** `pxc library trust <entry> --url <library>/library/api --trusted <library id>` accepts an entry when you trust that library, its check record says machine-checked and only standard axioms were used, and prints or writes (`--out`) a `library-trust` receipt bound to the digest of the entry's Lean source. `--recheck` compiles that source with your own Lean as well, and reports a different Lean or Dovetail version separately from a failed proof.

## Author: request an entry in English or Lean

`pxc author serve` is an AI author for the library. You describe what you want proved; it writes the Lean, checks it against the current library and submits it, and the library's own checker decides.

The session states, how a session moves between them, how to inspect one and how to replay a recorded session for a demo (`pxc author export`, `pxc author serve --replay`) are in [`docs/author.md`](docs/author.md).

```sh
.venv/bin/pxc author serve --coder axonhub:gpt-6-luna --library-url http://10.6.0.1:8702/library/api
export PXC_AUTHOR_URL=http://127.0.0.1:8703/author/api

# English: negotiate the statement, then let it prove it
.venv/bin/pxc author new --entry escrow-release --title "Escrow release conserves funds" \
    --english "Releasing a two-party escrow never creates or destroys money." --wait
.venv/bin/pxc author say au_… "Also cover refunds." --wait   # repeat until the statement is right
.venv/bin/pxc author agree au_…
.venv/bin/pxc author implement au_… --wait                  # proof, local check, submission, library verdict

# Lean: give the statement yourself; it is accepted, or rejected as not compatible with the library
.venv/bin/pxc author new --entry timelock-vault --title "…" --lean vault.lean --wait
```

- **Two stages.** First the statement: a module `Dovetail.Library.<PascalId>` with `def Statement : Prop`, no proof. The author only lets you agree to a statement that passes the library's submission rules and compiles against the current library. Then the proof: `theorem holds : Statement`, added after the agreed text, which must stay unchanged.
- **What "compatible" means.** The library's rules for contributed modules (namespace, allowed imports that exist, no `sorry`, `axiom`, `#eval`, `set_option` or other metaprogramming), then Lean on the author's tree. A rejection names the Lean toolchain and Dovetail commit it was checked against.
- **Status (26 November 2026).** Tested with scripted coders and a fake Lean (`tests/author`), and once end to end with real Lean and a real library: statement agreed, proof checked, submitted, committed, then trusted with `--recheck`. First real runs on idai (gpt-6-luna through AxonHub): a given Lean statement (a timelock vault) proved in 9 calls, 51 s, $0.0025; an English request (an atomic token swap) drafted, revised once on request, agreed and proved in 11 calls, under 2 min, $0.004. Both were committed by the library. Two runs, not an evaluation.
- **Nothing is trusted from the model.** The author runs the library's own check (`#print axioms`, standard axioms only) before submitting, and the library runs it again before committing. The result is labelled machine-checked, never human reviewed.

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
- **Proof scope.** `DataAccess` gives perfect privacy for deterministic, stateless services. Over repeated runs on changing data it bounds the client's knowledge by the per-version entitlements (`onlyLearns_seq`); comparing two versions' entitlements can still reveal something (a new hire's salary from two means), which the entitlement itself must account for. Differential privacy is stated and proved for one mechanism ([Differential privacy](#differential-privacy)) but cannot be executed yet.
- **Unreviewed statements.** A proof shows that code meets a statement, not that the statement is the right one. The statements in `docs/needs-human-review.md` have not been read by a human.

## Tests and lint

```sh
.venv/bin/python -m pytest -m "not lean and not live" -q   # offline tests, with fake Lean
(cd eval && ../.venv/bin/python -m pytest tests -q)         # evaluation harness
python3 ../scripts/resource_limited_run.py -- .venv/bin/python -m pytest -m lean -q
PXC_LIVE=1 .venv/bin/python -m pytest -m live              # real model APIs
```

The real-Lean tests require the workspace prepared by `pxc setup-dovetail` and run
serially under the shared host's resource limit; see [Lean setup](docs/lean.md).

The lint is the repository's (`../scripts/lint.py`, rules in [`../AGENTS.md`](../AGENTS.md#coding-rules)); `tests/test_lint.py` runs it on the exchange:

```sh
python3 ../scripts/lint.py --require-tools    # every configured language; fail if a tool is missing
```

- **ruff** with the bug rules in `pyproject.toml` (pyflakes, syntax errors, pylint errors, bugbear), on tracked Python files in `src/`, `tests/` and `eval/`, except the benchmark programs below.
- **Comment rule.** No comments, except tool directives (`noqa`, `type: ignore`, ...), an owned `TODO(name): ...`, and a design note marked `# keep: ...` (a security reason, an invariant, a license; for a block, on its first line). Explanations belong in docstrings. `eval/sats/mechanisms/`, `eval/sats/r2/` and `eval/sats/x6/` are exempt: they are recorded benchmark programs.
