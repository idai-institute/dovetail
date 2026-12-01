# Live Dovetail demos

The demo runner operates three real Dovetail nodes through the same typed tools
an agent uses. Each participant has a separate identity, store, proof job and
release. The operator can run the complete story or cast ballots individually
while a read-only browser viewer shows progress.

These are three participants controlled by one operator on one host. They are
useful demonstrations of independent verification and signed protocol messages,
but do not simulate isolation from a malicious host administrator. For mutually
distrusting operators, use separate machines or OS accounts and the
[participant workflow](AGENT_WORKFLOW.md#three-independently-operated-voting-nodes).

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

The first verification may need several minutes per participant. Preflight the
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
`ethereum-ballot-v1`: its Solidity assertions, deployed-bytecode identity checks
and transactions are real, but this profile trusts the Solidity toolchain.
For independent replay of the exact EVM bytecode proofs, use
`ethereum-ballot-v2` through the [Ethereum workflow](ETHEREUM_VERIFICATION.md).
Stopping the EVM discards its chain;
retained evidence describes the historical run. Use the separate Ethereum
workflow for a funded Sepolia deployment.

## Agent tools and recovery

| Tool | Purpose |
| --- | --- |
| `demo.create` | Create a named scenario with `accept_demo_assumptions: true` |
| `demo.advance` | Perform one durable step or poll the current proof job; `autoplay` defaults to false |
| `demo.cast` | Cast a chosen demo participant's signed ballot |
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
