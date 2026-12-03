# Live Dovetail demos

For separate client/provider terminals and a comparison between authored and
catalog protocols, see the [CLI showcases](CLI_SHOWCASES.md).

The demo runner operates three real Dovetail nodes through the same typed tools
an agent uses. Each participant has a separate identity, store, proof job and
release. The operator can run the complete story or cast ballots individually
while a read-only browser viewer shows progress.

By default these are three participants controlled by one operator on one host. They are
useful demonstrations of independent verification and signed protocol messages,
but do not simulate isolation from a malicious host administrator. For mutually
distrusting operators, use separate machines or OS accounts and the
[participant workflow](AGENT_WORKFLOW.md#three-independently-operated-voting-nodes).
The [three-host pilot](#three-host-pilot) runs the same tools on separate Linux
machines over authenticated SSH, with each host retaining its own signing keys.

## Prepare once

Use a Linux checkout with the pinned Lean dependencies, Python environment,
systemd user session and Bubblewrap described in [development](DEVELOPMENT.md).
Keep the checkout and installed Python package fixed while the demo runs.

```sh
uv sync --project exchange
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo doctor
```

The Ethereum story also needs the checksum-pinned contract tools. Discovery
describes the supported platforms and exact schema:

```sh
uv run --project exchange dovetail tools describe toolchain.install
uv run --project exchange dovetail call toolchain.install --json '{"tool":"solc"}'
uv run --project exchange dovetail call toolchain.install --json '{"tool":"z3"}'
uv run --project exchange dovetail call toolchain.install --json '{"tool":"anvil"}'
```

The first voting verification may need several minutes per participant. The strict
Ethereum demo independently replays the EVM proof modules three times, serially;
allow about an hour on this development host, and longer with cold caches. Preflight the
complete scenario before presenting it. Builds use the normal independent
verification path; there is no demo bypass or fabricated successful evidence.
Only one demo per operator home may be active, and its three builds run serially.

## Present signed voting

The three participants choose the next research priority: robustness (0), latency
(1) or privacy (2). First prepare the nodes and pause at voting:

```sh
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/demo demo run voting-live --manual
```

In another terminal, start the read-only viewer at `http://127.0.0.1:8720`:

```sh
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo \
  demo serve voting-live --port 8720
```

The runner explicitly acts as the operator of all three demo identities. It
accepts the installed profile's disclosed assumptions and signs the demo
requirements and deployment plans on their behalf. These approvals are protocol
actions for this simulation; they do not record a human semantic review.

Cast two ballots, leaving the last participant silent:

```sh
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo demo cast voting-live alice 0
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo demo cast voting-live bob 1
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo demo status voting-live
```

No certificate exists yet. Casting a conflicting second ballot is rejected by
the participant's persisted signing lock. Complete the vote and run the remaining
attestation and certification steps:

```sh
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo demo cast voting-live carol 1
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/demo demo run voting-live
```

All nodes must independently accept the same certificate. Latency wins this
example. Without `--manual`, the runner casts these scripted ballots itself,
then completes the story. The viewer labels the result, certificate, individual
releases and the time of the last recorded step. It is a presentation of recorded
evidence, not an independent verifier or a node-health monitor.

## Present voting recorded on Ethereum

Stop the previous demo first, then use a fresh name:

```sh
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo demo stop voting-live
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/demo demo run ethereum-live --scenario ethereum --manual
```

Point the viewer at `ethereum-live` and use the same ballot commands with that
name. Resume with `demo run ethereum-live --scenario ethereum`. Each participant
checks the exact deployed contract, signs its off-chain ballot, certifies the
result and submits its contract attestation. All three independently check the
contract's finalized result.

This story deliberately uses a disposable **local EVM, chain ID 31337**, with
test balances of no value. It does not require a faucet, wallet funding or a
public RPC provider, and it is not a Sepolia deployment. The runner uses
`ethereum-ballot-v2` on the Amsterdam local fork. Each participant independently
checks the exact EVM bytecode proof before deployment. The viewer shows proof
stages, module replay counts, receipt and proof-report digests, the runtime code
hash, checked axes and accepted trust assumptions. Even 100% module progress
does not authorize deployment: the final checked report and receipt must pass.
The checked claim and fork lists come from `ethereum.assurance`; see the
[Ethereum workflow](ETHEREUM_VERIFICATION.md) for precise guarantees and limits.

Existing demo state without a pinned profile retains `ethereum-ballot-v1` and
its Solidity-toolchain trust boundary. It is never upgraded silently. As with
any source change, stop an old demo using its pinned checkout and create a fresh
name with the new checkout to use v2; approvals cannot carry across versions.
Stopping the EVM discards its chain;
retained evidence describes the historical run. Use the separate Ethereum
workflow for a funded Sepolia deployment.

## Agent tools and recovery

| Tool | Purpose |
| --- | --- |
| `demo.create` | Create a named scenario with `accept_demo_assumptions: true` |
| `demo.advance` | Perform one durable step or poll the current proof job; `autoplay` defaults to false |
| `demo.cast` | Cast a chosen demo participant's signed ballot |
| `demo.network` | Simulate dropped relay messages; `blocked: []` heals the partition |
| `demo.node` | Stop or restart one owned node while retaining signing locks |
| `demo.status` | Read the last saved progress and evidence |
| `demo.inspect` | Call an allowlisted read-only tool against one participant |
| `demo.stop` | Cancel builds and stop only the demo's nodes and EVM |

For example, inspect Alice's project entirely through Dovetail:

```sh
uv run --project exchange dovetail --home ~/.local/share/dovetail/demo call demo.inspect \
  --json '{"demo":"voting-live","participant":"alice","tool":"project.show","arguments":{"project":"vote"}}'
```

Use `jobs.show`, `jobs.log` or `evidence.show` through `demo.inspect` to diagnose
a participant's failed check. A failed build never becomes a successful release.
The CLI emits JSON progress records and a final versioned response. Agent clients
should normally use the individual tools and poll `demo.advance`; no long-running
MCP request is necessary.

Progress survives CLI restarts. Normal node restarts retain signing locks;
advancing the demo restarts its owned node processes if needed. An interrupted
proof attempt can be recovered within the original attempt budget. Changing the
installed sources invalidates the demo: stop it and create a fresh name. A lost
local chain requires a fresh Ethereum demo. The runner does not silently reset a
chain beneath an agreed specification.

`demo.stop` retains private homes and all evidence. While a cancelled worker
exits, the tool returns `stopping`; poll it until `stopped`. The CLI does this for
you. A stopped name cannot be reused for a new protocol instance. Use a fresh
name, and never copy demo signing keys into a production deployment.

## Simulate the network on one machine

No additional server is needed to exercise the protocol failure scenarios:

```sh
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/simulation demo run network-sim --simulate-network --manual
```

This explicitly creates a **single-machine simulation**, using three separate
CLI participant environments and real running HTTP nodes, each with its own
keys, durable store and independent proof build. The controller transports only
public signed messages between their loopback endpoints. Use `demo.network` to
drop selected participants' relay messages, `demo.node` to stop and restart a
node, and `demo.cast` to exercise withholding and conflicting second ballots.
Resume with `demo run network-sim --simulate-network` after manual voting.

The adversarial integration test also sends a forged signature through an actual
node endpoint, checks that restarting a signer preserves its signing lock, and
tries an old release after revised requirements receive fresh approvals. The
simulation reports one shared host; it never fabricates distinct host identities
or establishes isolation from a malicious administrator. It does exercise the
same public-message relay as the three-host pilot below.

## Three-host pilot

Prepare the same fixed checkout and Python dependencies on three Linux hosts.
Each needs the proof prerequisites above, its own systemd user session and a
working Bubblewrap sandbox. Test `dovetail doctor` and a sandbox invocation on
each host before the pilot. Establish SSH aliases and verify their host keys
out of band; the runner uses batch authentication and strict host-key checking.
It neither installs administrator packages nor disables host safeguards.

Create an operator-private `targets.json` with absolute paths appropriate to
each machine. `ssh: null` uses the controller host; the other entries name SSH
aliases from its existing configuration:

```json
{
  "alice": {"ssh": null, "repository": "/srv/dovetail", "python": "/srv/dovetail/exchange/.venv/bin/python", "home": "/srv/pilot-state"},
  "bob": {"ssh": "dovetail-remote", "repository": "/home/sam/dovetail", "python": "/home/sam/dovetail/exchange/.venv/bin/python", "home": "/home/sam/pilot-state"},
  "carol": {"ssh": "dovetail-third", "repository": "/home/operator/dovetail", "python": "/home/operator/dovetail/exchange/.venv/bin/python", "home": "/home/operator/pilot-state"}
}
```

```sh
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/pilot demo run three-hosts --targets targets.json --manual
```

Use the same target file when resuming. The runner allocates fresh participant
homes beneath each target's `home/dovetail-pilots/` and pins their placement.
Preflight rejects mismatched source inventories, missing dependencies and
duplicate Linux kernel boot identities. These are checks of self-reported host
state, not remote attestation; a malicious host can lie about them. Native
executable hashes can differ across architectures; each release must be built
and checked on its deployment architecture.

The controller invokes Dovetail's typed CLI over SSH. `node.exchange` reads or
delivers public messages through the running participant's loopback HTTP node.
Each receiver validates signatures and session bindings. No private signing keys
travel to the controller, and the participants need no public peer ports.
The SSH operator can direct all three identities, so this is a multi-host pilot,
not evidence of independently administered participants. Independent operators
should follow the participant workflow and retain their own approval authority.

Exercise withholding by leaving Carol's ballot uncast. A certificate cannot
complete. After casting all ballots, simulate a relay partition and heal it:

```sh
dovetail --home ~/.local/share/dovetail/pilot call demo.network --json '{"demo":"three-hosts","blocked":["carol"]}'
dovetail --home ~/.local/share/dovetail/pilot call demo.advance --json '{"demo":"three-hosts"}'
dovetail --home ~/.local/share/dovetail/pilot call demo.network --json '{"demo":"three-hosts","blocked":[]}'
dovetail --home ~/.local/share/dovetail/pilot call demo.node --json '{"demo":"three-hosts","participant":"bob","action":"stop"}'
dovetail --home ~/.local/share/dovetail/pilot call demo.node --json '{"demo":"three-hosts","participant":"bob","action":"start"}'
```

Partitions drop messages in the demo relay; they do not alter host networking.
An intentional stop remains stopped until explicitly restarted. Conflicting
second ballots remain rejected across restarts. A lost SSH connection returns a
structured retryable error; reconnect and advance again, retaining the same
homes and keys. Do not copy homes to another host to recover a pilot.

Run the integration test against the three prepared hosts to additionally
exercise forged signatures, actual node shutdown, conflicting ballots and stale
release rejection. It creates fresh homes and stops only its own processes:

```sh
DOVETAIL_E2E=1 DOVETAIL_PILOT_TARGETS="$PWD/targets.json" \
  python3 scripts/resource_limited_run.py -- exchange/.venv/bin/python -m pytest -q \
  'exchange/tests/dovetail/test_demo.py::test_live_runner_verifies_each_node_then_certifies_and_stops[remote]'
```

## Research to deployment to library

```sh
python3 scripts/resource_limited_run.py -- uv run --project exchange dovetail \
  --home ~/.local/share/dovetail/research-demo demo run three-labs --scenario research
```

Three laboratories choose their next shared experiment: replication, latency or
privacy. The researcher initially proposes two signatures from three laboratories,
assuming at most one faulty signer. The finite explorer finds two conflicting
certificates whose intersection contains only that faulty signer. The runner
records the trace, revises the specification to three signatures and explicitly
approves the new specification. `research.compare` retains both revisions.

The revised finite search exhausts all certificate pairs. Separate authored Lean
proofs then check the sealed quorum inequality and conditional agreement theorem:
one signer who never signs different roots makes unanimous certificates agree.
This establishes neither liveness nor a complete new consensus implementation.

All three participants next approve a **separate** `voting-unanimous-v1` project,
independently build it, deploy and certify a public plurality tally. Unanimity
means unanimous certification of the complete tally, not identical ballot choices.
The research receipt cannot authorize this deployment.

Finally `library.submit` and `library.prepare` create an unchecked proposal and
patch in an isolated worktree. The proposed module translates the research claims
into a library namespace and therefore needs another proof check, the repository
axiom audit, regression checks and human semantic review. `demo.inspect` exposes
the research jobs, comparison, authored source and proposal through the same
Dovetail tools. It does not publish or mark the proposal accepted. Inspect the
patch with `library.export` and explicitly call `library.publish` to open a draft
PR when ready, using the prepared commit and intended repository.

## Private hosting, with an optional public viewer

Run the runner under a dedicated unprivileged account on the deployment server.
Give it a real systemd user session, the pinned checkout and dependencies, and a
private Dovetail home. Keep the three peer nodes and the EVM bound to loopback.
Run the viewer as a separate process so the operator can restart it without
affecting the protocol.

For the proposed server's WireGuard interface, expose only the viewer on the VPN:

```sh
dovetail --home ~/.local/share/dovetail/demo demo serve voting-live \
  --host 10.6.0.1 --port 8720
```

VPN clients can then visit `http://10.6.0.1:8720`. Alternatively keep the default
loopback binding and use an SSH tunnel. The viewer serves static assets and one
read-only snapshot endpoint. It has no signing, approval, transaction, arbitrary
tool, file browsing or key access routes. No external CDN is needed.

To open the presentation publicly later, put an HTTPS reverse proxy in front of
the same loopback viewer, or explicitly change its bind address and configure the
host's network policy. The public endpoint should point only to the viewer.
The operator interface, participant homes, proof workers and EVM do not need to
be exposed. A service manager can keep the viewer available; it should not
automatically create new identities or start a new voting session after a reboot.
