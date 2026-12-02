# Two-terminal protocol showcases

`dovetail showcase` runs a provider and client as separate operating-system
processes, communicating over authenticated localhost HTTP. The provider also
hosts the exchange, catalog and trusted executor. Each participant has its own
gateway, credentials, inputs, transcript and durable state.

The reproducible showcase uses scripted agents and real Lean by default. It
does not spend model tokens: the scripts supply authored Lean source through
the normal gateway tools. The authored case demonstrates checking newly
submitted specifications and programs, rather than a model inventing them live.
`--lean fake` is available only for rehearsing transport and presentation; its
output explicitly says that no real program was executed.

| Mode | Story | Verification path |
| --- | --- | --- |
| `authored` | A client requests department headcounts and rounded mean salaries. A scripted operator rejects groups smaller than five; the agents revise the request, prove a custom implementation, and execute it twice. | Fresh specification sealing, request checks, approval gates, native compilation and compiled-code audit. |
| `library` | The provider serves the catalog's projection protocol. The client requests names and ages, tries a salary query, then requests ages only. | Configured library trust, exact reference-package matching, approval gates, native compilation and compiled-code audit. The salary query produces empty records. |

Both participants run under one operator's account. This is not isolation from
that operator or the executor. Scripted review decisions are demonstration
approvals, not independent human review of the formal statements. The native
compiler, Lean runtime and I/O implementation remain trusted. The catalog fast
path trusts the configured publisher's generic proof; it does not pretend that
the client independently replayed that proof. See the
[exchange trust boundaries](../exchange/README.md#trust-model-and-boundaries).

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

Each terminal emits JSON events for turns, negotiation phases and progress.
The client exits after checking both live outputs. The provider stays available
until Ctrl-C or its timeout. `--timeout` defaults to 3,600 seconds. Repeating a
completed authored client command displays its retained result; initialize a
new directory to demonstrate a fresh negotiation and check.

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

For a cold demonstration, launch its client normally. It negotiates the
catalog protocol, builds and audits the executable, then performs two runs.

For a prepared demonstration, run the client before presenting:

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

## Observed timings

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
