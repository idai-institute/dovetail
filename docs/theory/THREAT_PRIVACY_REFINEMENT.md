# Threat contexts, executable code, refinement and reviewed privacy

This document describes the extensions implemented after the properties/primitives
audit. These are verification building blocks for a requester-defined protocol
search. The agent still supplies the protocol, semantic arguments and Lean proofs.

| Audit topic | Implemented contract | Checked boundary |
| --- | --- | --- |
| 4: shared threats | A common execution context; fixed-interface requests; operational adaptive corruption and rushing | A timing change changes attack outcomes; corruption budgets are enforced by transitions |
| 5: refinement | Every concrete port is simulated; full call/reply traces; ranked and fair stuttering; infinite-law and expected-cost transport | A secret debug port cannot refine a secret-free service; retry forever preserves safety but fails progress |
| 6: executable fragment | Native finite bit-tape interpreter, explicit random tape, finite table services, DSL lowering, and charged-work bound | Complete configuration equality includes faults and fuel exhaustion; no claim of extraction for arbitrary Lean continuations |
| 8: privacy packages | Reviewed release/secret scopes, meaningful alternatives, symmetric adjacency, and a fixed computational attacker class | A constant projection can hide a leak; directed DP can lack the reverse bound; a machine reads and distinguishes a leaked bit |

## Fixing the request and execution scope

[`FixedInterfaceRequest`](../../Dovetail/ThreatContext.lean) fixes the arena,
operational context and substrate. Only the candidate honest profile varies. The
sealed requirement requires equality with that fixed model and satisfaction of
the request on the candidate profile. A candidate therefore cannot substitute
an easier observation interface, utility, environment family or transition law.
Use this adapter with the existing `Specification` sealer and `check-request`.
Sealing still needs an independently retained digest and semantic review.

The [`binary survey request`](../../Dovetail/Requests/BinarySurvey.lean) demonstrates
this path using an existing protocol. It requests the actual collector output
law, proves that every satisfying candidate has epsilon `log 3` privacy and
three-quarters accuracy, and supplies a satisfying candidate certificate. Its
reviewed adjacency compares distinct binary records in both directions. To check
its [candidate manifest](../examples/binary-survey-request.json) against a seal:

```sh
python3 scripts/resource_limited_run.py -- python3 scripts/specification.py \
  Dovetail.Requests.BinarySurvey Dovetail.Requests.BinarySurvey.specification \
  /tmp/binary-survey-request.json
# Retain the returned SHA-256 independently; substitute it below.
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check-request \
  docs/examples/binary-survey-request.json --model-only \
  --specification /tmp/binary-survey-request.json \
  --specification-sha256 REQUESTER_RETAINED_SHA256
```

The sealer refuses to overwrite an existing request. The fixture reuses the
existing survey protocol; it is not counted as an additional protocol.

`ThreatContext M` fixes admissible private inputs, admissible coalitions,
activation and idle actions. `M.context` already fixes environments, utilities,
prior and horizon. `Safety`, `Byzantine`, `BoundedConfidentiality` and `Incentive` use
these same choices. Incentives include every participant's singleton deviation,
arbitrary private memory, nonnegative error, and an actual-payoff summability
obligation. `Incentive` requires enabled deviations, matching `Model.Incentive`.
An explicit `ScheduledPayoffBound` remains available for other schedules; it does
not alone prove equilibrium against an enabled honest benchmark. The transcript includes every prefix of every coalition member's
local view, own inputs and retained memory. It does not reveal raw global history.

Restriction proofs preserve the experiment while shrinking admitted inputs or
coalitions. Changing activation or idle behavior is not treated as mere set
inclusion. Nonempty executions are proved from PMF support; fairness is separate.
The older lower-level APIs remain available for existing proofs. Introducing the
new adapter does not silently strengthen those existing certificates.

## Adaptive corruption and rushing

[`AdaptiveThreat`](../../Dovetail/Protocol/AdaptiveThreat.lean) supplies a distinct
operational machine. The machine declares honest local views, public output,
corruption exposure and a rushing signal. An attacker receives those ports and
its memory, rather than the global state. A world records physical state, the
permanent corruption set, attacker memory and an observation log.

A round samples the environment action, accepts a corruption request if the
cumulative union fits the budget, samples honest actions, gives a rushing
attacker the declared signal, obtains adversarial actions, and executes the
physical transition. An excessive corruption request is rejected as a whole.
Corrupted identities never become uncorrupted. In simultaneous timing the
rushing signal is absent. Inactive rounds submit idle actions and retain memory;
their observations are still logged. `run_budget` proves the budget for every
supported world, and `next_records_observation` prevents silent loss of a round's
observation.

`Machine.Request` fixes the input/environment scope and horizon for safety,
confidentiality and actual-execution payoff bounds. A payoff bound's benchmark
is an explicit request parameter; calling it a payoff bound does not establish
that an arbitrary benchmark is an honest equilibrium payoff.

[`StaticEmbedding.run`](../../Dovetail/Protocol/StaticEmbedding.lean) proves exact
physical-history/private-memory laws for the existing always-enabled,
simultaneous, fixed-coalition runtime embedded in this machine. Static code
requests no new corruption. `blind_run_timing` shows that code ignoring the
rushing signal has the same physical state/corruption/memory law across timings;
the rushing signal log itself is intentionally not equated.

The [operational examples](../../Dovetail/Examples/AuditExtensions/Adaptive.lean)
prove that an echo attack wins when it can react to an honest participant's
private-bit action, and fails on one input in simultaneous timing. A separate
vault announces which participant holds a secret. Adaptive corruption then
selects that participant within a budget of one. Erasure before exposure blocks
that attack; erasure afterward leaves the copied secret in attacker memory.
A fixed corruption of the wrong participant sees no secret. These are separating
attack examples, not a full adaptive-confidentiality theorem for the vault:
corrupting the correct holder before erasure can still expose the secret.

The corruption model is cumulative and permanent, with corruption at the
specified round stage. It does not yet describe mobile compromise/recovery or
arbitrary instruction-level interruption. Authors must justify that declared
exposure/public ports include the intended local memory and side channels.

## Refinement, progress and probability

[`OpenRefinement`](../../Dovetail/Protocol/OpenRefinement.lean) maps each concrete
call, including extra calls, to an abstract program and proves one-call law
equality. This yields equality for every concrete client, with all its retained
results. `Program.traced` additionally retains every concrete call and reply,
including rejections. An independently supplied concrete observer needs its own
factorization proof; declaring a state projection does not erase extra output.

The [port examples](../../Dovetail/Examples/AuditExtensions/Ports.lean) simulate a
batching counter over a simpler interface and prove that **no** simulator can
implement a secret-returning debug port over an abstraction with no secret.
Observable timing, traffic, faults and scheduler behavior must be represented as
ports/state/transcript data to be covered. The theorem does not discover them.

[`StutteringSimulation`](../../Dovetail/Refinement/Stuttering.lean) allows internal
steps with unchanged abstract state. Safety tolerates unlimited stuttering.
Liveness needs progress: each concrete time must be followed by an abstract
transition, with the projection unchanged before that transition. A natural
rank derives this condition when every internal step decreases the rank.
The construction produces a strictly increasing, unbounded sequence of selected
concrete times and an actual infinite abstract execution. Eventuality and
leads-to properties transport through this execution.

[`FairService`](../../Dovetail/Refinement/FairService.lean) allows arbitrarily long
finite crashes/pauses between ranked service steps. Its fairness premise promises
recurring **service steps**, which may merely reduce a retry counter; it does not
assume that commits themselves recur. A rank proves the eventual abstract
advance. The [retry example](../../Dovetail/Examples/AuditExtensions/Retry.lean)
separates durable safety, rank-bounded retry costs, fair completion and a valid
forever-retrying execution with no completion.

[`MarkovRefinement`](../../Dovetail/Refinement/PathLaw.lean) derives complete finite
prefix laws from initial/one-step PMF simulations, then derives equality of the
actual countable-state infinite-path measures. Equality of single-time marginals
would not suffice. Measurable event probabilities, almost-sure properties and
integrable expected costs transport through this measure equality.

[`PathTransport`](../../Dovetail/Refinement/MeasuredStuttering.lean) handles a supplied
measurable path correspondence, including time changes. Its expected-cost theorem
also needs a separate physical-cost bound and integrability. A fixed positive
clock factor has a proved measure correspondence and concrete completion time
`factor * abstract_time`. For an arbitrary random stopping-time schedule, the
caller must still prove its path-law correspondence; a support-path rank or
fairness statement alone is insufficient. These APIs do not claim automatic
probabilistic refinement for every scheduler.

## Executable fragment and costs

[`Executable`](../../Dovetail/Protocol/Executable.lean) accepts finite
[`Resources`](../../Dovetail/Resources.lean) bit-tape code, a finite oracle response
table, fuel and an explicit tape of bits. Port zero supplies a fair random bit
in the mathematical experiment; other ports use the finite table. The native
`runTape` function is computable; [the runnable example](../examples/ExecutableFragment.lean)
prints both random-bit outcomes and an unfinished zero-fuel execution. Supplying short native tapes pads with zero;
the probability correspondence uses a fresh uniformly distributed tape of the
full fuel length. Unused random bits may be discarded.

`lower` translates this bounded interpreter into the semantic protocol DSL.
Randomness is a `.sample` node; nonrandom queries are `.call` nodes; local machine
instructions determine the continuations. A stopped machine makes no service
calls. For every code/table/fuel/configuration:

$$
\operatorname{Law}(\operatorname{runTape}(U_{\mathrm{fuel}}))
=\operatorname{Resources.execute}
=\operatorname{DSL.eval}(\operatorname{lower}) .
$$

The DSL side pairs the configuration with the table service's unit state.
Equality covers the full configuration: tapes, result, faults, work and queries.
A fuel cutoff with no answer remains visibly unfinished. Termination must be
proved separately before claiming polynomial-time successful computation.

[`Cost`](../../Dovetail/Protocol/Executable/Cost.lean) proves, for all native seeds
and all supported semantic runs:

$$
W_{\rm final}\le W_{\rm initial}
+f\left(1+q_{\rm initial}+f+r_{\max}\right).
$$

Here `f` is fuel, `q` is serialized query-tape length and `r_max` bounds table
replies and the random-bit reply. Serialization and returned bytes are charged.
The table/oracle implementation's own CPU work remains a separate resource
contract, as in `Resources`; this is not a bound on Lean runtime wall-clock time.
The code does not extract arbitrary higher-order Lean continuations, sample
arbitrary PMFs, prove an OS random source, or certify deployed cryptography.

## Reviewed privacy and computational observers

[`ReleasePolicy`](../../Dovetail/Privacy/Specification.lean) fixes time-indexed public
release, a secret function and advertised coalition/time scopes. Every advertised
scope requires two admitted inputs with the same release and coalition-owned
inputs but different secrets. Confidentiality compares the full shared-context
observation law. The witness prevents a wholly empty promise; it does not decide
whether the selected secrets/domain are the ones the application needs.

[`AdaptiveReleasePolicy`](../../Dovetail/Privacy/AdaptiveSpecification.lean) fixes
initial attacker knowledge by comparing actual initial observation laws. Later
corruption remains within the adversarial experiment. A newly exposed secret
cannot be excused by redefining input equivalence after the attack.

A reviewed `Adjacency` contains its domain, symmetry proof, endpoint membership
and a distinct neighboring-input witness. Constructors cover replacement of one
complete fixed-roster record and insertion/removal of one list record. Its DP
contract is:

$$
\Pr[L(x)\in B]\le e^\varepsilon\Pr[L(y)\in B]+\delta
\quad\text{for every neighboring }x,y\text{ and every event }B.
$$

Symmetry derives the reverse inequality. `DirectedPrivacy` explicitly retains
one-direction contracts. The [privacy counterexamples](../../Dovetail/Examples/AuditExtensions/Privacy.lean)
prove a directed bound whose reverse fails, and compare a private constant
projection with a leaking complete observation.

[`Encoding.Indistinguishable`](../../Dovetail/Privacy/Computational.lean) fixes an
injective bit encoding, a polynomial encoded-length bound and a canonical
random-bit oracle. It quantifies over **all** uniform finite bit-tape programs
with proved polynomial successful-termination/work bounds in that environment.
It does not accept an arbitrary `admissible` predicate. Its semantic adapter and
connection to `Resources.experiment` are proved. The definition requires
negligible distinguishing advantage:

$$
\forall D\;\forall c\in\mathbb N\;\exists N\;\forall n\ge N,\quad
\left|\Pr[D(p_n)=1]-\Pr[D(q_n)=1]\right|\le (n+1)^{-c}.
$$

A two-instruction execution reads a leaked first input bit and has advantage one;
this proves the leaked-bit experiment fails the new computational contract.
A protocol application must still show that its encoded law is its complete
observable experiment. For bounded transcripts this can use an observation type
carrying the length bound. The supplied instance has a random-bit port and empty
replies on other ports; additional cryptographic or interactive oracle models
need explicit contracts, not an unreviewed restriction of distinguishers.

## Validation

All production modules are included in the audited umbrella. The extension
regressions cover bad refinements, directed adjacency, corruption/erasure/timing,
requester model constraints, executable semantics and work bounds. See
[`AUDIT_EXTENSION_VALIDATION.md`](../audits/AUDIT_EXTENSION_VALIDATION.md) for the exact
validation scope and commands from this implementation run.
