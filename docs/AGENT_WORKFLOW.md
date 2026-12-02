# Agent protocol workflow

Dovetail's `dovetail` command exposes the same typed operations as its MCP server
and authenticated HTTP API. A participant keeps its own identity, state and
verification results. Another participant's signature or claimed software
version never substitutes for local verification.

This workflow is implemented in `exchange/src/pxc/dovetail/`. The existing `pxc`
commands remain available for the earlier exchange workflows.

For a ready-to-present three-node voting or local-Ethereum scenario, use the
[live demo runner](LIVE_DEMOS.md). To contribute a new protocol through the same
tool interface, follow [library submissions](LIBRARY_CONTRIBUTIONS.md#submit-through-dovetail).
For separate terminal participants demonstrating a custom executable and a fast
catalog protocol, use the [CLI showcases](CLI_SHOWCASES.md).

## Setup and discovery

Install the Python package from `exchange/` and the repository's pinned Lean
toolchain. The current verification and node tooling requires Linux, a systemd
user session and Bubblewrap; managed contract tools support x86_64 and aarch64.
On the shared Linux development host, use the resource limiter in
[DEVELOPMENT.md](DEVELOPMENT.md#build-resource-limits) for every proof job.
Authored Lean runs in a Bubblewrap sandbox with no network or node keys.
Use the source checkout for `uv run --project exchange`. An installed wheel can
download and prepare a pinned library with `dovetail library install
dovetail/certified-public-ballot --prepare`; see the
[default registry and local sources](LIBRARY_REGISTRY.md). The wheel does not
contain Lean or Mathlib. Set `PXC_DOVETAIL_SOURCE` when selecting an existing
development checkout as the explicit `local` source.

```sh
uv sync --project exchange
uv run --project exchange dovetail tools
uv run --project exchange dovetail tools search voting
uv run --project exchange dovetail tools describe project.create
uv run --project exchange dovetail --home ~/.local/share/dovetail/alice --identity alice \
  call identity.create --json '{"identity":"alice"}'
```

Run `dovetail` for a short command guide or `man dovetail` for the CLI manual.
Tool discovery works from any directory,
including before creating a node or identity. In a terminal, `dovetail tools`
groups operations by name. Pipe the output or use `dovetail tools --format json`
for the versioned response and full input schemas. Use `--format text` to pipe
the human-readable view through a pager.

These examples keep signing keys and private data outside the source checkout.
The home directory must be private (0700). Identity creation returns a public
Ed25519 key; it never returns the signing key. Authenticate peers' public keys
independently before approving a roster. Never clone a live signing identity's
home into independently writable instances: persistent vote locks assume a
single durable history for each key.
Use separate machines or OS accounts for mutually distrusting participants.
Distinct homes under the same Unix account remain readable by that account's
processes; the integration tests use them to simulate independent participants.

Start an agent's MCP connection with:

```sh
dovetail --home ~/.local/share/dovetail/alice --identity alice mcp
```

Each tool returns a versioned JSON envelope containing `ok` and either `result`
or a structured `error`. Errors include a stable code, details and, where
available, suggested next actions. Tool discovery supplies the exact argument
schemas; it does not require an agent to infer shell syntax or edit internal
files.

`dovetail doctor` checks local prerequisites. `dovetail init --json -` accepts a
project specification on standard input; `dovetail status PROJECT` returns its
phase and next actions. `dovetail verify PROJECT --idempotency-key REQUEST` and
`dovetail build PROJECT --idempotency-key REQUEST` start durable jobs. The same
operations are available as `system.doctor`, `project.create`, `project.show`,
`candidate.verify` and `candidate.build` in MCP and HTTP.

Use `jobs.show` and `jobs.log` to follow work. `jobs.cancel` requests cancellation;
`jobs.recover` makes an interrupted invocation eligible to start again without
granting it successful evidence. `jobs.retry` creates a fresh attempt for an
incomplete job with a new idempotency key. Attempts share the candidate's approved
budget, and each home launches at most one proof worker at a time.
The default per-command output budget is 4 MiB, including the Solidity compiler's
SMT query messages. Smaller explicitly approved budgets are enforced and can
make a verification job fail; changing a budget requires a new approved revision.
Lean compiled-module exports have a separate fixed 32 MiB bound, described below.
A successful verification-only job returns a `candidate.build` next action for
deployable profiles. Verification alone does not select or authorize a release.

## Three independently operated voting nodes

The `voting-unanimous-v1` profile selects one public proposal. Three participants
cast Ed25519-signed ballots; plurality wins, with the first configured choice
winning ties. Every participant independently checks the entire ballot set and
signs its digest and tally. A result certificate requires all three signatures.

1. Each participant creates its own identity and home. Exchange public keys.
2. Inspect `profiles.show`, including guarantees, assumptions and boundaries.
   Create a project with `project.create`, the authenticated roster, choices and
   explicitly accepted assumptions.
3. Exchange `project.export` through `project.import`. Each participant calls
   `requirements.approve` on the exact specification digest. Collect approvals
   with `requirements.import-approval` and redistribute the approved export.
4. Create a reference candidate with `candidate.create` and distribute it through
   the same export/import operations.
5. On **each node**, start `candidate.build`. Poll `jobs.show` until it
   succeeds. A queued or running job is not evidence. Each successful result
   contains the exact candidate, verification receipt and locally signed release.
   Optionally exchange `release.export` reports through `release.inspect` to
   authenticate peers' claims and compare runtime hashes. Inspecting a report
   never gives the recipient authority to deploy it.
6. Use `deploy.plan`, inspect the effects and exact release, then
   `deploy.approve` and `deploy.apply`. Start the local node with `node.start`.
7. Open the same named instance using `voting.open`; all nodes should derive the
   same context digest. Cast each ballot with `voting.cast`, exchange signed
   messages with `node.sync`, and call `voting.attest` after all ballots arrive.
   Synchronize again and call `voting.certify`.

Untrusted peers may run arbitrary software. They cannot forge another roster
member's signature under the accepted signature assumption. One honest member
that preserves its signing lock prevents two different unanimously certified
results. Any member can block completion by withholding a ballot or attestation.
This is an agreement protocol with explicit cooperation requirements, not a
claim of Byzantine fault-tolerant liveness.

`voting.status` reports received public messages, missing participants and the
certificate. Vote and attestation retries preserve the original signed value.
Signing locks are committed before signatures are released and are retained
across node restarts, deployment pauses and upgrades.

## Consensus research

The `consensus-research-v1` profile makes the researcher the owner of a versioned
design. Parameters describe committee size, fault bound and certificate quorum.
An `experiment` job explores possible conflicting certificate pairs and returns
concrete signer sets and a trace when the overlap can consist entirely of faulty
participants. A state budget produces an incomplete result, never an exhaustive
claim.

Use `project.revise` for a new design, approve that revision, create a candidate,
and compare experiments. `source.read` and `source.write` manage immutable Lean
candidate files. Verification compiles authored sources in isolation and replays
their declarations with the independent kernel checker and standard-axiom audit.

For a requirement whose exact meaning must be enforced, supply its
`formal_statement`, optional library `imports`, and candidate theorem
`declaration` in the project specification. For example:

```json
{
  "id": "quorum",
  "description": "The quorum overlap exceeds the faulty-set bound.",
  "formal_statement": "2 * 3 > 4 + 1",
  "declaration": "Dovetail.Generated.Candidate.quorum"
}
```

The worker elaborates these requirements before loading candidate code and
mounts their compiled module read-only. A candidate imports
`Dovetail.Generated.Requirements` and proves the corresponding proposition
`r0`, `r1`, and so on, indexed by the requirement's position. The trusted checker
compares theorem types against those sealed constants and independently replays
the proofs. A theorem about `True` cannot replace a requested quorum claim.
Read the `requirements` evidence axis to distinguish sealed claims from
unmapped prose. `research.compare` compares completed experiments across
immutable revisions, including counterexample traces.

Compilation uses a 128 MiB temporary filesystem and exports only a compiled
module of at most 32 MiB. Compiler side effects do not become persistent files
in the project home. The compiler cannot see node keys or access the network.

Quorum intersection is one component of consensus. It does not establish a full
protocol's liveness, view changes, recovery or network refinement. Research
evidence does not authorize deployment through this profile.

## Ethereum ballot

`ethereum-ballot-v1` and `ethereum-ballot-v2` add a fixed-membership Solidity contract to the same local
ballot flow. The contract stores one result root and choice; only the three
configured Ethereum accounts can attest, and finalization requires all three.
There is no asset transfer. Transaction plans have explicit gas and fee caps.

Choose `ethereum-ballot-v2` for independently proof-checked bytecode. Its normal
build job replays the installed refinement claims and requires that evidence before a
release can be deployed. `ethereum.assurance` reports the exact claim set and covered
forks. Strict deployment supports fresh local chains and Sepolia when its checked
fork schedule and RPC observations match the installed proof scope; unknown forks
fail closed. The v1 profile retains its compiler/solver trust assumptions.
See [Ethereum verification boundaries](ETHEREUM_VERIFICATION.md) for the exact
guarantees and remaining assumptions.

Use `toolchain.install` for the pinned `anvil` binary; v1 also needs `solc` and `z3`. Downloads
are checksum-verified and the installed binaries are checked when resolved. Each
participant creates its Ethereum account with `wallet.create`. The account is
separate from its Ed25519 node identity, and both are bound into approved
requirements.

For a disposable local chain, use `evm.start`, put its RPC URL and chain ID 31337
in the project, then `evm.fund` for the registered test accounts. For v2, pass
`{"fork":"amsterdam"}` to `evm.start` and approve the same `fork` in the project
parameters. An already running EVM with different rules is rejected; it is not
silently restarted or reconfigured. Local chain
funding and mining tools only operate on Dovetail's managed development chain.

After all nodes independently build and deploy:

1. The first identity in canonical roster order calls `ethereum.plan-deploy`.
   Inspect the exact bytecode, chain, nonce and maximum fee, approve that plan,
   and submit it with `ethereum.submit`.
2. Poll `ethereum.transaction` for the required confirmation depth. Every node
   calls `ethereum.bind` on the creation transaction. Binding checks the
   constructor inputs, sender, receipt, block identity, bytecode and contract
   configuration against that node's own verification artifacts.
3. Run the local ballot. The session includes the checked contract and chain
   identity, preventing a certificate from silently moving between contracts.
4. Each participant uses `ethereum.plan-attest`, `ethereum.approve` and
   `ethereum.submit`. Each node independently checks the full off-chain
   certificate before signing its transaction.
5. Inspect `ethereum.status`. Contract finalization and Ethereum consensus
   finality are distinct; the former says all three accounts attested.

Signed transaction bytes and nonce reservations are durably recorded before
broadcast. Retrying the same plan reuses the same transaction hash. An uncertain
RPC response is reported as uncertain, with a status operation to reconcile it.

Both profiles support Sepolia, chain ID 11155111. Use `profiles.show` for the
installed parameters and `chain.probe` to inspect the RPC connection. Strict v2
also checks genesis, a fresh head and the pinned fork schedule during deployment.
A live deployment requires testnet gas in the participant accounts and explicit
transaction-plan approvals. RPC integrity is an assumption: these checks are not
Ethereum light-client proofs. The automated integration tests use local EVM execution.

## Private projection between two agents

`data-access-v1` assigns one participant the `provider` role and the other the
`client` role. The provider acts as the trusted executor. Agree on
`allowed_fields` and `max_rows`, exchange approvals, and independently build
and deploy on both participants using the same lifecycle tools.

The provider calls `data.load` with rows represented as ordered field/value
pairs. Dovetail keeps the input in a private local file and returns an opaque
dataset identifier. Input values and their content hash do not enter the public
artifact store, project export or event log. Start the provider's node and give
the client its URL and dataset identifier. The client must authenticate that
HTTPS origin independently along with the provider's public key: a signature
authenticates a request or response but does not encrypt it or prevent relay.

The client calls `data.query` with that identifier and requested fields. Remote
connections require HTTPS; loopback HTTP supports local tests. Dovetail signs
the exact request, the provider validates the client and deployment, and the
native core returns only the requested fields that are allowed. The provider
signs the exact reply and the client verifies its scope and field ceiling.
Queries for disallowed fields return no such fields, while preserving row count.

`data.forget` explicitly deletes the provider's retained file. It cannot erase
previously disclosed answers or external backups. A specification or candidate
change requires explicitly loading the dataset under the new approval before it
can be queried again.

The provider can see the entire input. This profile supplies an exact
information-flow boundary for answer values, with authenticated transport and
an explicit trusted executor. It does not supply differential privacy, hidden
row counts, protection from timing observations or a zero-knowledge proof of
remote execution.

## Evidence and approval boundaries

Evidence records separate kernel checking, implementation linkage, protocol
regressions, Solidity assertion checking and EVM execution. A deployment requires
every axis named by its runtime profile. The receipt binds the specification,
candidate, profile meaning, source inventory and executable digest.
Use `artifacts.read` to inspect referenced generated code, solver queries, solver
answers and command logs. Only defined evidence references are traversable;
arbitrary digest strings in source text or descriptions do not grant access.

The Lean kernel checks mathematical claims. The Lean compiler, native runtime,
cryptography, JSON adapters, durable storage and host operating system remain
trusted components. The Solidity compiler's SMT encoding and the pinned solver
have their own explicit trust boundary. Regression tests supplement these
boundaries; they are not universal theorems.

Approvals sign exact digests. Revising requirements invalidates old approvals;
changing implementation inputs invalidates old release authority. Deploying an
upgrade requires naming the release being replaced and approving the new plan.
Revoked and superseded deployments cannot resume. Recovery never turns partial
output from an interrupted worker into successful evidence.

To adopt a peer's revision, use `project.adopt` with the exported proposal and the
exact specification and candidate digests currently installed locally. This is
an explicit replacement; ordinary `project.import` refuses to overwrite a
different revision. Collect fresh approvals, build independently, and include
`previous_release` in the upgrade's deployment plan. Old sessions remain readable
through `voting.status`, but cannot sign under a new deployment. `deploy.state`
pauses, resumes or revokes a deployment without deleting its signing history.

Managed nodes retain their selected library checkout and bind address. Source
inventories cover both that checkout and the installed Python package and contract
sources, including when the package uses a separate library checkout. Running
HTTP and MCP sessions reject further operations if this inventory changes.
Stop and restart the node, and reconnect MCP, after updating
Dovetail itself. Then inspect `implementation.show` and use
`candidate.refresh` with the reviewed source digest. Existing receipts cannot
silently authorize changed adapters or verifier code.

For authenticated HTTP tools, issue an expiring `read` or `operate` capability
locally using `auth.issue`. An operate capability can approve and sign as the
node's fixed identity, so give it only to an agent authorized to make those
decisions. Remote tool clients require HTTPS; loopback HTTP supports local
development. Public peer endpoints accept only independently verified protocol
messages and never expose node signing keys.

## Integration validation

Offline contracts, transport and adversarial protocol tests live in
`exchange/tests/dovetail/`. The opt-in integration tests independently build on
three homes, start actual HTTP nodes, exchange ballots, preserve signing locks
across restart, and exercise the Ethereum transaction flow.

```sh
python3 scripts/resource_limited_run.py -- env DOVETAIL_E2E=1 \
  exchange/.venv/bin/python -m pytest -q exchange/tests/dovetail/test_end_to_end.py
```

Run these serially. Set `DOVETAIL_TOOLCHAIN_DIR` if the pinned Ethereum tools were
installed outside the default cache. Do not edit verifier inputs while jobs are
running; receipts intentionally reject a source inventory that changes mid-job.
The combined local test builds before starting all three transports and stops
them before an upgrade build, so simulated independent hosts fit within the same
2 GiB process-tree budget. Node shutdown preserves deployments and signing locks.
