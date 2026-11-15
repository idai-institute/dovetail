# Cross-domain protocol examples

These thirteen examples extend the durable sealed-auction pipeline with mechanism
design, resource allocation, information elicitation, voting, survey privacy and quorum
protocols. Each supplies a protocol, actual execution semantics, explicit requirements,
a Lean certificate and a CLI manifest. The agent remains responsible for choosing the
model and writing the proofs.

```sh
python3 scripts/dovetail.py check protocols/use-cases/sponsored-search.json --json
lake exe use-cases-demo
python3 scripts/validate.py
```

The JSON report lists the requirement names reduced from the actual Lean bundle,
`requirement_count`, the source digest, proof-audit evidence and declared assumptions.
The full validator discovers every JSON manifest recursively under `protocols/` and
writes the checked reports to `review/protocol-output.json`.
The executable runs the same reference transition functions; its deterministic fixtures
include both successful protocols and attacks. It enumerates the survey's four random
seeds rather than pretending to provide a deployed random-number generator.

## Mechanism design and games

| Case / manifest basename | Protocol and proved guarantees | Checked boundary |
|---|---|---|
| `procurement` | Three suppliers, costs 0..4; reverse second-price allocation, buyer reserve 4. Dominant truthful cost reporting, supplier IR, minimum admitted cost, funded accounting identity, arbitrary-memory unilateral incentives. | A bidding ring suppresses an offer and raises the winner's payment from 1 to 4. |
| `public-project` | Three values 0..4, project cost 4; Clarke-pivot charges. Truthfulness, IR, efficient provision and an accounting identity including sponsor escrow. | Values 2,2,2 generate no resident tax: the sponsor pays all 4. |
| `facility-location` | Three residents, five sites; median with fixed default on silence. Truthfulness, minimum total distance and the two-resident interval bound. | The same median does not minimize squared travel distance. No zero-outside-option IR claim. |
| `bilateral-trade` | Buyer and seller values/costs 0..4; escrowed item exchange at posted price 2. Dominant truthful acceptance, both-side IR, voluntary exchange, derived money/item accounting. | Midpoint pricing is manipulable; fixed pricing can miss positive gains from trade. |
| `housing` | Three residents and houses, all six strict rankings; fixed-priority serial dictatorship. Strategyproofness, no duplicate allocation and Pareto efficiency. | Priority can create envy. All residents are enrolled; silence uses a default ranking. |
| `sponsored-search` | Three advertisers, values 0..4, click weights 2 and 1; VCG externality payments. Truthfulness, IR, efficient distinct-slot allocation (including alternatives with unused slots), funded accounting identity. | Under GSP payments, the highest-value advertiser profits by shading from 4 to 2. |
| `congestion-routing` | Three traffic demands; road A latency equals load, B latency 3; A toll equals load minus one. A prescribed Nash equilibrium and optimality of every pure equilibrium of the priced game. | Untolled all-A routing is Nash with total latency 9; the optimum is 7. Strict unilateral improvement dynamics now has a proved potential-based convergence bound; arbitrary stalling is excluded. |
| `bandwidth-market` | Two clients, unit value 3, bids 0..2; proportional bandwidth and pay-your-bid charges. Capacity, funded accounting identity, unique pure equilibrium at bids 1,1 and positive equilibrium surplus. | Raising both bids preserves shares but burns surplus. Bids are strategic expenditures, not truthful value reports. |
| `plurality` | Three voters and candidates; authenticated single ballots, abstention and fixed candidate tie priority. Maximum tally, majority correctness and at most three votes. | Actual arena executions show a unilateral strategic ballot changing utility from 0 to 1. |
| `peer-prediction` | Two observers see the same uniformly random bit; matching submitted reports earn one unit each. Truthful best responses on that prior's support, including arbitrary private-memory deviations; a sponsor-inclusive accounting identity. | Constant reports also form an equilibrium and earn the maximum payment. Agreement alone does not elicit information uniquely; perfect correlation is explicit. |

These accounting equations use balances derived from abstract settlement outcomes.
They do not establish materialized account updates or deployed transfers.

The ten sealed examples share seven checked obligations: binding admission, terminal
finality, independently evaluated participant programs, service-interpreter agreement,
settlement under arbitrary-memory coalition attacks, execution-derived honest utility,
and adaptive coalition privacy **before settlement**. Their application-specific
incentive proofs include absence as a report-stage deviation. A single enabled admission
round is followed by one enabled settlement round. Malformed messages, aborts, silence
and abstention decode to absence; each application defines what absence means.

This common service is trusted to authenticate identities, conceal admitted reports
and settle atomically. It is a reference semantics, without the durable auction's
storage implementation or a deployment adapter. The public outcome at settlement can
reveal information. These certificates do not assert privacy after that release.

`Mechanisms/Sealed.lean` connects report-level claims to real controller executions.
`Equilibrium.lean` weakens the sufficient premise from dominance to Nash best responses
when appropriate; `Supported.lean` further distinguishes claims restricted to prior
support. `Privacy.lean` couples actual adaptive coalition runs and retained memory.
`Execution.lean` executes fixed adversarial reports, allowing a counterexample to be
stated as a fact about an actual arena distribution.

## Consensus and randomized survey privacy

| Case | Operational guarantees | Explicit limitation |
|---|---|---|
| `quorum-commit` | Four validators, at most one equivocating. The interpreter checks height, deduplicated signers and actual issued-vote provenance. Persistent honest vote locks imply agreement for arbitrary commands, arena runs and randomized private-memory attacks with the configured faulty identities. The original cross-time agreement property holds on every supported coalition path. Common honest votes plus delivery suffice to decide. | Two Byzantine validators fork; split honest votes can stall. The authenticated public vote board is ideal. This is a finality primitive, without a view-change or leader-election protocol. |
| `committee-handover` | Old committee 0,1,2 and new committee 1,2,3 use two-vote majorities. A joint certificate installs a local checkpoint; later new commits must match it. Decisions persist, and actual arena runs and all command sequences preserve agreement. The original cross-time property holds for arbitrary private-memory request policies through the guarded interface. A delivered handover completes. | Naively switching independent majorities forks even with no Byzantine voters. This particular protocol permits omission/crashes but assumes persistent honest locks and no Byzantine equivocation. |
| `randomized-response` | A client reports its binary signal on three of four private uniform seeds. Its actual DSL collector transcript has pure differential privacy with epsilon log(3), accuracy 3/4, and additive privacy composition for two releases. Its one-round arena law agrees with the sampler. | Raw signal release has no finite-epsilon pure-DP guarantee. Seeds and other side channels must remain private; no physical RNG realization is supplied. |

The consensus models execute honest vote-once guards; uniqueness is an invariant
proved from code. The ideal authentication board records what was issued and rejects
invented signer lists. It is not a cryptographic signature implementation. The fault
configuration determines which senders can bypass the honest guard. Scheduler choices
remain arbitrary for safety. Positive termination statements identify their required
vote/delivery scripts; they do not assume unconditional asynchronous termination. Handover
covers one height and its old/new decision makers; repeated membership changes and
state transfer across a chain of heights require an additional model.

## What this exercise changed

- Replaced repeated per-example admission/payoff plumbing with a reusable sealed
  mechanism and actual private-memory attack bridge.
- Added Nash and prior-support incentive variants so applications need not claim
  dominant strategies or incentives at impossible type profiles.
- Added generic privacy before settlement and concrete-deviation execution laws.
- Added deterministic command-script and intermediate-state certificate theorems for
  stateful clients, while preserving the DSL's original execution semantics.
- Added certificate-list constructors that avoid normalizing long execution propositions
  merely to select their proofs.
- Added checked guards for duplicate signers, stale heights and committee handover.
- Connected snapshot agreement and persistent decisions to the original cross-time
  agreement property on actual private-memory execution paths. In the handover case,
  arbitrary coordinated requests still pass through non-equivocating vote guards.
- Made full validation discover all manifests and made requirement lists available as
  structured CLI output, reduced from Lean rather than copied from documentation.
- Separated expensive finite proof modules from certificate wrappers where useful;
  a reusable three-player report normalization avoids enumerating overwritten reports.
  Procurement uses a structural payment-threshold incentive proof, and handover uses
  checked intermediate-state trace certificates to avoid repeated deep reduction.

## How far the evidence extends

The economic domains are deliberately small and explicit. Finite proofs establish
universal claims **within those domains**, including ties, boundary values and missing
messages. They do not establish arbitrary-population or continuous-type versions of
the mechanisms. The earlier auction's symbolic theorems separately cover arbitrary
finite bidder counts and natural currency amounts. `Mechanisms/Groves` additionally proves
report-stage Clarke truthfulness for arbitrary finite outcome/population types and
unbounded rational reports; `Consensus/GeneralQuorum` proves parameterized agreement.
These separate results do not silently enlarge the fixtures or their operational bridges.

Private-memory incentive transport quantifies over arbitrary memory types and PMFs,
even when the mechanism's report domain is finite. Those are unilateral results;
coalitions, sybils, bribery, external benefits and execution costs require additional
claims. A Nash equilibrium does not establish uniqueness unless separately proved,
and existence of a truthful equilibrium does not establish truthful implementation.

The source declares actual allocation/payment functions and derives utilities from
them. Conservation includes every modeled funder. A proof of monetary conservation
cannot establish physical delivery of a house, item, project or click. Such realization
obligations remain visible in each manifest rather than being counted as proved.


The routing manifest now points to `RoutingDynamics.dynamicBundle`, retaining the original
requirements and adding potential decrease and convergence. Two further manifests outside
`use-cases/` exercise the concurrent mailbox and typed theoretical assumption packages.
See [theory extensions](../theory/THEORY_EXTENSIONS.md) and [assumption audit](../reference/ASSUMPTIONS.md) for scope.
