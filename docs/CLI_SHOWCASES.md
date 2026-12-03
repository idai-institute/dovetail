# Live terminal protocol showcases

## Interactive Codex in tmux (presentation path)

Use this path when the audience should see ordinary Codex terminals. A bootstrap
starts the exchange, library, executor and two authenticated gateways. Each stock
Codex process receives an owner prompt and chooses its own tool calls, including
`wait_for_update` while waiting for the peer. There is no `codex exec` turn loop,
event injection or scripted participant. The managed runner described below
remains available for unattended runs.

Install tmux, Bubblewrap and stock Codex on Linux, and authenticate with
`codex login`. Prepare the checking workspace as described below, then:

```sh
uv run --project exchange dovetail showcase init --mode library \
  --dir "$HOME/.local/share/dovetail/terminal-library" \
  --workspace "$HOME/.local/share/dovetail/showcase-checker/dovetail" \
  --accept-demo-assumptions
uv run --project exchange dovetail showcase terminals \
  --dir "$HOME/.local/share/dovetail/terminal-library"
uv run --project exchange dovetail showcase tmux \
  --dir "$HOME/.local/share/dovetail/terminal-library" --session dovetail-library
tmux attach-session -t dovetail-library
```

`terminals --codex /absolute/path/to/codex` selects an explicit installation.
Keep its companion binaries alongside it. The launcher mounts those binaries too.
The tmux session has `services`, `provider` and `client` windows. The services
window prints the localhost dashboard URL; `terminals --viewer-port 8780` fixes
its port instead of selecting an available one. Build the dashboard once with
`(cd exchange/viewer && pnpm install --frozen-lockfile && pnpm build)` using the
Node and pnpm versions in the exchange README. Switch with
Ctrl-B then 0, 1 or 2; detach with Ctrl-B then D. Stop this demo with
`tmux kill-session -t dovetail-library`; its persisted evidence survives.

You can instead arrange your own panes and run these three commands:

```sh
uv run --project exchange dovetail showcase services --dir /path/to/world
uv run --project exchange dovetail showcase terminal provider --dir /path/to/world
uv run --project exchange dovetail showcase terminal client --dir /path/to/world
```

Each participant starts the stock interactive CLI, with its normal shell and
editing tools, in a Bubblewrap filesystem sandbox. It sees OS tools, its own
workspace, a copy of the reference sources and skills, and its own Codex login.
It cannot see the other workspace, private datasets or the operator's exchange
tokens. The HTTP gateway checks the token's participant identity before accepting
any MCP request. The model submits Lean using `lean_write`; editing the reference
snapshot does not change the checked sources. Native proof work stays on the
host, under the resource limiter and shared checker lock.

The host operator, shared kernel, network and executor remain trusted. Network
access is shared so Codex can contact its model service and localhost gateway;
this is not isolation between mutually hostile machines. Each login copy is a
credential: keep the world directory private. Codex sessions do not use the
managed runner's `--max-turns` or `--turn-timeout` budget. The prompt asks agents
to stop after 30 minutes without progress, but only operator interruption or an
external supervisor enforces a spending/time limit.

The generated prompts live at `terminals/alice/workspace/PROMPT.md` and
`terminals/bob/workspace/PROMPT.md` inside the world. Review or edit them before
launching. The library client requests two real executions under one agreement:
first names and ages, then ages alone. Neither prompt contains expected rows.
The provider publishes its card, handles the request, supplies its own private
input through its gateway for each run, and waits for closure.

For fresh authoring, initialize another world with `--mode authored`. A useful
goal is:

> Benchmark salaries by department. For each department with at least five
> employees, release its headcount and mean salary rounded to the nearest 1,000.
> Reveal nothing else about individuals or smaller departments beyond what can
> be inferred from those published aggregates. Write a fresh Lean specification
> and a package proving it, execute a stats query, and return the actual output.

Pass that goal with `--task @goal.txt`. This is aggregate disclosure, not a
differential-privacy guarantee. Both agents may request operator review for a new
package; use `showcase review list/show/approve/reject --role client|provider`
in an operator terminal. Read the English, spec, package and assumptions before
deciding. Agents cannot record that decision through their gateway.

Restart the services with the same world after an interruption. Resume an agent
with `showcase terminal client --dir /path/to/world --resume` (or `provider`): this
uses stock `codex resume --last`. The gateway retains event cursors and the
exchange retains agreements. An existing tmux session is never overwritten.
Use a new world to show a fresh conversation. The normal Codex session history
under `terminals/<actor>/codex/sessions` and server databases contain the evidence;
`showcase status` records only the managed runner's phases, not terminal activity.

### Three live agents deploying on local Ethereum

The Ethereum terminal scenario uses three ordinary Codex sessions, separate
Dovetail nodes and wallets, and a persistent local Anvil chain (31337). The
bootstrap supplies transport and test balances. Agents own the proposal,
requirements signatures, independent builds, release approvals, ballots and
contract transactions. It never invokes the scripted `demo.advance` controller.

Prepare an existing source checkout once; this command serializes the native
and Ethereum backend builds under the normal 2 GiB / 200% CPU limits and installs
checksum-pinned Anvil, solc and Z3.

The cache fetch follows the backend and upstream audit imports; it does not
download all of Mathlib. Existing compiled files remain preparation artifacts,
not substitutes for each participant's independent proof replay.

```sh
uv run --project exchange dovetail showcase setup --ethereum --workspace "$PWD"
uv run --project exchange dovetail showcase init --mode ethereum \
  --workspace "$PWD" --dir "$HOME/.local/share/dovetail/terminal-ethereum" \
  --accept-demo-assumptions
uv run --project exchange dovetail showcase terminals \
  --dir "$HOME/.local/share/dovetail/terminal-ethereum" --viewer-port 8782
uv run --project exchange dovetail showcase tmux \
  --dir "$HOME/.local/share/dovetail/terminal-ethereum" --session dovetail-ethereum-live
tmux attach-session -t dovetail-ethereum-live
```

The windows are `services`, `alice`, `bob`, and `carol`. For separate panes, use
`showcase services` and `showcase terminal alice|bob|carol` with the same `--dir`.
Each participant exposes only its own authenticated Dovetail tools. It discovers
schemas, inspects the installed `ethereum-ballot-v2` profile, exchanges proposals
and approvals in a shared room, and checks its own candidate. Signed protocol
messages travel through the actual node HTTP endpoints using `node.sync`.

Alice coordinates contract creation after all three agents have built and
approved their own releases. Each independently binds the deployed bytecode,
signs a ballot, checks the complete off-chain certificate, submits its own
contract attestation and checks finalization. The owner authorizes these local
test-chain actions and their disclosed assumptions; agent signatures are not
human semantic review. Public networks and funded wallets are not used.

Independent proof replay runs serially and can take tens of minutes per
participant. The dashboard reports stages and module counts, then the actual
receipt. A full progress bar never substitutes for a successful receipt.
Prompts ask agents to wait for peers and proof jobs; model decisions and elapsed
times remain variable. Freeze the checkout while presenting.

A graceful services shutdown stops its nodes, requests cancellation of its
active jobs and saves Anvil state. Restart with the same directory and resume
each terminal with `--resume`. The chain retains its RPC port, genesis identity,
contracts and receipts; an occupied port or changed source must be resolved
before resuming. Use a new world directory for a fresh demo.

### Quick Ethereum with an explicitly trusted host cache

Prepare the Ethereum workspace as above, then warm the host cache once. Warming
runs the full independent verifier under the usual proof lock and 2 GiB limit;
it is preparation work, not the live demonstration.

```sh
export DOVETAIL_HOST_PROOF_CACHE="$HOME/.cache/dovetail/host-proof-cache"
uv run --project exchange dovetail showcase cache warm --workspace "$PWD"
uv run --project exchange dovetail showcase cache status --workspace "$PWD"
uv run --project exchange dovetail showcase init --mode ethereum \
  --verification trusted-host-cache --workspace "$PWD" \
  --dir "$HOME/.local/share/dovetail/terminal-ethereum-quick" --accept-demo-assumptions
uv run --project exchange dovetail showcase terminals \
  --dir "$HOME/.local/share/dovetail/terminal-ethereum-quick" --viewer-port 8783
uv run --project exchange dovetail showcase tmux \
  --dir "$HOME/.local/share/dovetail/terminal-ethereum-quick" --session dovetail-ethereum-quick
tmux attach-session -t dovetail-ethereum-quick
```

The separate `ethereum-ballot-cached-v1` profile requires the signed assumption
`trusted-host-proof-cache` and supports local chain 31337 only. Agents inspect
the cache provenance in their receipts. The dashboard explicitly labels the
proof source as a trusted host cache; it never presents reuse as independent
participant replay. The existing `ethereum-ballot-v2` profile always replays its
proofs, even when a host cache is present.

Reuse covers generic kernel proofs, the compiled-call audit and exact-bytecode
proofs. Each participant still runs native and EVM regressions, binds its exact
specification and candidate, approves its own release and transactions, checks
the deployed code and roster, exchanges signed ballots and checks finalization.
No protocol proposal, approval or ballot is created by cache preparation.

The owner-only cache authenticates its contents with a private host key. Its
identity includes source content, policy, dependency and foundation sources,
native inputs and actual Lean toolchain binaries; file timestamps are not evidence.
The original reports retain compiled-artifact hashes. Quick checks consume those
authenticated reports, not the mutable compiled proof imports; rebuilding an
unused `.olean` alone does not invalidate their mathematical result. Missing,
tampered or stale entries fail closed and direct the operator to warm the cache.
They never trigger a silent long replay or a profile downgrade. Keep the same
cache environment setting in the operator shell; the tmux launcher forwards it
to services. Do not copy another host's cache as independent proof evidence.

### Live observability

The dashboard starts with terminal services and refreshes every two seconds.
The native scenarios retain the Conversation, Specs, Code, Proposals & checks,
Gates and Overview views. All three scenarios include a selector for ordinary
Codex sessions, showing messages and tool calls without relying on managed
runner turn records. Login files, account metadata and hidden reasoning are
excluded; large transcripts are bounded and explicitly marked as truncated.
The automatically started audience view omits private input files and backend
configuration. The standalone operator viewer retains its existing detailed
views. Serve the dashboard on localhost and use an SSH tunnel to view it from
another PC.

The Ethereum view combines the shared conversation, per-participant proof jobs,
specification and release digests, local deployments, contract bindings and
submitted transaction hashes. Selecting a hash opens the built-in read-only
block explorer: recent blocks, transactions, receipts, runtime code hashes and
decoded `Attested`/`Finalized` events. It reads only the configured local chain;
there is no arbitrary RPC forwarding or transaction-submission endpoint.
Chain observations and recorded Dovetail evidence are displayed separately.
This explorer is part of the viewer, not a Blockscout installation.

The setup uses Codex's documented [interactive CLI options](https://developers.openai.com/codex/cli/reference/)
and [HTTP MCP bearer-token configuration](https://developers.openai.com/codex/config-reference/).

## Managed participants

`dovetail showcase` runs a provider and client as separate operating-system
processes, communicating over authenticated localhost HTTP. The provider also
hosts the exchange, catalog and trusted executor. Each participant has its own
gateway, credentials, inputs, transcript and durable state.

New showcases use **live Codex participants and real Lean by default**. Each agent
receives a goal, owns its gateway session, and chooses its tool calls, Lean
sources, proposals and execution inputs. The controller does not submit runs,
cast review decisions or compare model results to prerecorded answers.
`--backend claude` and `--backend axonhub` select the existing alternative
backends; install and authenticate the chosen backend before presenting.
Model calls use your configured account and may incur costs.

| Mode | Default goal | Verification path |
| --- | --- | --- |
| `authored` | Request department headcounts and rounded mean salaries with a minimum group size. The client writes requirements and the provider develops an implementation. | Fresh specification sealing, proof checks, explicit operator review, native compilation and compiled-code audit. |
| `library` | Repeatedly request only names and ages using a matching catalog protocol. | Configured library trust, exact reference-package matching, approval gates, native compilation and compiled-code audit. |

Use `--task "YOUR GOAL"` or `--task @goal.txt` to change the client's goal, and
`--provider-instructions @policy.txt` for provider instructions. These are owner
instructions, not additional proved properties or gateway-enforced restrictions.
Agents must express properties in the checked specification. The inputs remain
the example dataset installed for the chosen mode. Live authoring can fail or
need human guidance; a model response alone is never verification evidence.

Both participants run under one operator's account. This is not isolation from
that operator, the executor, or a malicious process with the same filesystem
access. The native compiler, Lean runtime and I/O implementation remain trusted.
The catalog fast path trusts the configured publisher's generic proof; it does
not claim independent client replay. See the
[exchange trust boundaries](../exchange/README.md#trust-model-and-boundaries).

`--backend scripted` explicitly selects the deterministic rehearsal, which uses
fixed sources, inputs and demonstration review decisions and spends no model
tokens. `--lean fake` independently disables real checking/execution; use it for
transport tests only. Events and status identify both backend and Lean mode.

## Prepare the checking workspace once

Use the Linux prerequisites in [development](DEVELOPMENT.md). From the repository:

```sh
uv sync --project exchange
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  showcase setup --workspace "$HOME/.local/share/dovetail/showcase-checker/dovetail"
```

This prepares a separate pinned library checkout and the data-access modules
these showcases require, without building unrelated exchange auction modules.
Setup submits the audit tools and protocol modules together so Lake traverses
their shared dependency graph once.
Allow several GiB for its private build cache. Both participants use this
checking workspace; the toolkit serializes proof work with its workspace lock
and runs Lean under the repository's process-tree resource limiter. Keep the
checkout and Python installation fixed while checking or presenting.

## Preflight and deployment

After initialization, check prerequisites before starting participants:

```sh
uv run --project exchange dovetail showcase doctor --dir "$HOME/.local/share/dovetail/showcase-authored"
```

This checks configured model runtimes, credential presence, remaining durable
turn budgets, private file permissions and the checking workspace. It makes no
model calls and does not validate account credit or prove anything. For Codex,
use your local login or `OPENAI_API_KEY`; `PXC_CODEX_BIN` selects an explicit
executable. Use `ANTHROPIC_API_KEY` for Claude or `AXONHUB_API_KEY` for AxonHub.
Keep API keys in the process environment or your secret manager.

Once the provider is running, append `--online`. Both participants authenticate
to the exchange and executor and verify the returned identities, without
opening runs or sharing inputs. Failed checks produce structured details and a
nonzero exit code. `showcase status` is explicitly **recorded state**, not a
liveness probe; a saved `serving` phase does not establish that a process is up.

Run the showcase under a dedicated operator account with a private persistent
directory on the presentation server. Keep both services bound to localhost;
use VPN SSH terminals to run participants and inspect reviews there. Stop a
participant with Ctrl-C and restart the same command to reuse durable state.
Freeze the checkout, Python environment, toolchain and library snapshot for the
presentation. Stop participants before upgrading those inputs, run preflight
again, and initialize a new showcase when demonstrating a fresh negotiation.
This is a supervised local demonstration deployment, not a multi-host security
boundary or an unattended high-availability service.

## The authored demonstration

Initialize once; this refuses to overwrite an existing nonempty directory:

```sh
uv run --project exchange dovetail showcase init --mode authored \
  --dir "$HOME/.local/share/dovetail/showcase-authored" \
  --workspace "$HOME/.local/share/dovetail/showcase-checker/dovetail" \
  --accept-demo-assumptions
```

Run the provider in terminal one:

```sh
uv run --project exchange dovetail showcase agent provider \
  --dir "$HOME/.local/share/dovetail/showcase-authored"
```

Run the client in terminal two:

```sh
uv run --project exchange dovetail showcase agent client \
  --dir "$HOME/.local/share/dovetail/showcase-authored"
```

For an authored request, watch for `review-required` and inspect the proposed
formal requirements and package in a third terminal:

```sh
uv run --project exchange dovetail showcase review list --dir "$HOME/.local/share/dovetail/showcase-authored"
uv run --project exchange dovetail showcase review show REVIEW_ID --dir "$HOME/.local/share/dovetail/showcase-authored"
uv run --project exchange dovetail showcase review approve REVIEW_ID --note "Reviewed this specification" \
  --dir "$HOME/.local/share/dovetail/showcase-authored"
```

Use `reject` with an explanation if the specification needs changing. For the
salary example, consider whether groups of three leak information; you can ask
for a minimum of five. No automatic decision is made in live mode. Add
`--role provider` to inspect that participant's queue. These review commands are
operator controls, not tools exposed to the model gateway.

Each terminal emits JSON events for turns, negotiation phases, transcript paths,
usage where supplied by the backend, and progress.
The live client exits once the agents close an agreement with a completed execution.
This reports protocol execution, not independent validation of the English goal. The provider stays available
until Ctrl-C or its timeout. `--timeout` defaults to 3,600 seconds. Repeating a
completed live client command displays the retained execution; initialize a
new directory to demonstrate a fresh negotiation and check.
The retained result is explicitly labeled and keeps its original elapsed time;
restarting a client does not turn an old execution into a new timing measurement.

`init --max-turns 40 --turn-timeout 600` sets per-participant model limits. Turn
counts survive process restarts and count failed attempts. These are call/time
limits, not a monetary cap. `agent --timeout` also cancels an active model turn;
private transcripts and agreement state remain available. Restarting cannot
reset an exhausted turn budget.

## The library demonstration

Initialize another directory, then launch its provider in terminal one:

```sh
uv run --project exchange dovetail showcase init --mode library \
  --dir "$HOME/.local/share/dovetail/showcase-library" \
  --workspace "$HOME/.local/share/dovetail/showcase-checker/dovetail" \
  --accept-demo-assumptions
uv run --project exchange dovetail showcase agent provider \
  --dir "$HOME/.local/share/dovetail/showcase-library"
```

Launch the client normally for a live negotiation. The agents select the
catalog entry and execution inputs themselves. Existing native build caches
still apply; model latency is additional and cannot be inferred from the
rehearsal timings below.

### Deterministic cold/warm rehearsal

The fixed `--prepare` sequence is available only in scripted mode. Initialize a
separate directory with `--backend scripted --mode library`, start its provider,
then run its client before presenting (substitute that directory below):

```sh
uv run --project exchange dovetail showcase agent client \
  --dir "$HOME/.local/share/dovetail/showcase-library" --prepare
```

This agrees the protocol and prepares its executable without submitting private
inputs for execution. At presentation time run the same client command without
`--prepare`. Every invocation executes two fresh runs with fresh input submission
under the retained agreement. It does not replay recorded outputs. Both
participant processes may be restarted between preparation and presentation.
An interrupted batch resumes its existing runs before opening new ones.

```sh
uv run --project exchange dovetail showcase agent client \
  --dir "$HOME/.local/share/dovetail/showcase-library"
uv run --project exchange dovetail showcase status \
  --dir "$HOME/.local/share/dovetail/showcase-library"
```

The status separates preparation and execution time, reports whether the native
build was reused, and retains the actual outputs. Show the cold preparation cost
alongside the warm result when comparing the two modes. Private state and bearer
tokens stay in the showcase directory; do not commit or publish it.

## Observed scripted-rehearsal timings

These measurements predate live-model support and exclude model latency.
On the shared aarch64 development host on 1 December 2026, with a prepared Lean
workspace and the 2 GiB / 200% CPU / no-swap limit:

| Client command | Wall time | Work performed |
| --- | --- | --- |
| Fresh authored showcase | 359 s | Two specification versions, failed draft, proof checks, scripted reviews, native build/audit and two live runs. |
| First library `--prepare` | 70.6 s | A fresh catalog agreement and native build/audit; no private-input execution. |
| Prepared library after restarting both processes | 10.0–10.5 s | Validate retained evidence and execute two fresh runs, including CLI startup. |

The final warm runs spent 2.7–2.8 seconds preparing and 5.9–6.3 seconds executing
both requests. The executor revalidates persistent evidence immediately before
each execution; an already prepared package avoids an additional prefetch check.
All three restarts reused the same audited binary and produced new run numbers.
The two modes exercise different protocols and include different preparation
work. Dependency setup is separate, and timings will vary by host and cache state.

## What makes the warm path faster

Lake already reuses unchanged compiled dependencies. The executor now also
retains a locally authenticated record of a successful native build and audit
across process restarts. A cache hit requires the exact package, current library
and dependency sources and pins, installed Python verifier code, audit binary,
compiler configuration, Lean/Lake binaries and shared runtime libraries, host
architecture and executable bytes to match. Unsupported external Lean search
paths, toolchain overrides or path dependencies disable reuse.
Source changes during a build prevent publication of cache evidence.

The record is authenticated with a private local key. Copying an unsigned
receipt from another participant does not grant verification or approval.
This protects against accidental or external cache-record substitution; the
host operator, who owns the key and binaries, remains trusted. The cached
executable uses its previously audited compiled code, not today's `.olean`
files. A changed input triggers the normal build and audit path. On a cache
miss, the generated executable is removed before building so Lake cannot retain
a modified output merely because its source inputs are unchanged.

Agreement validity, participant authorization, exact package binding, input
ownership, run limits and the binary hash remain checked for live operations.
A cache hit does not authorize a new agreement. Negotiation-specific Lean names
are part of package identity, so a newly initialized negotiation is not promised
a native cache hit merely because it selects the same library entry. The source
inventory is deliberately conservative: adding unrelated protocol files to the
shared checking workspace also invalidates it. Prepare the library demonstration
after the authored run, or give each showcase a separate checking workspace when
preparing both before a presentation.

For this showcase, the largest speedup comes from negotiating once and calling
the approved program repeatedly. Fresh authored requests still need their own
proof checks. A future portable cache would need an explicit policy for accepting
signed publisher evidence or local proof replay; accepting a peer's success
claim would change the trust model. These optimizations do not change the
independent proof-replay policy of the [voting and Ethereum demos](LIVE_DEMOS.md).

## Pipeline evidence

The exchange workflow runs offline tests on pull requests, including both CLI
processes, live-controller behavior, time/turn limits, and authenticated
preflight. The agent workflow separately compiles the authored certificate
templates and exercises independent deployments with real Lean. Neither check
calls a model or establishes that a model can finish every new authoring task.

The exchange workflow also offers a `live_showcase` manual input on `main`.
Configure the `live-demo` environment with `LIVE_DEMO_OPENAI_API_KEY`, and set
`LIVE_DEMO_CODEX_BIN` to Codex CLI 0.172.0 on the runner; the job checks that version. Set
`LIVE_DEMO_MODEL` to pin the model used for the presentation. This optional job
permits one model turn, capped at 120 seconds, and verifies a real MCP call and
the resulting provider registration. It uses fake Lean and establishes only
model-to-tool connectivity. Pull requests cannot trigger the paid job. Uploaded
artifacts contain test reports, not participant homes, credentials or model
transcripts. Runner provisioning and these credentials must be configured by
the deployment operator; adding the workflow does not provision them.

Locally, opt in with `PXC_LIVE_SHOWCASE=1` and run
`exchange/tests/host/test_showcase_model_smoke.py`. Tests do not borrow your
local login automatically: set `PXC_LIVE_CODEX_AUTH_JSON` to its path or supply
`OPENAI_API_KEY`. Real authoring and a complete model-driven verified deployment
still need a separate rehearsal against the actual presentation goal.
