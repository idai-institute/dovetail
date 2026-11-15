# Connected finite mining and delivered work

The mining development now proves a conditional chain-work growth theorem
about the existing validating nodes. It does not yet prove common prefix, chain
quality, or merchant settlement. The separate IID catch-up race remains separate.

## The execution being proved

[`MiningExecution`](../../Dovetail/Consensus/Bitcoin/MiningExecution.lean) defines
`discover`: extend a selected node's actual chain only when `connect` accepts
the candidate block. Acceptance therefore checks the existing header, target,
proof-of-work, transaction and coinbase rules, using the supplied `Primitives`.
No success flag is supplied by the controller.

There are `nodes + 1` validating nodes, so the population is nonempty.
[`MiningGrowth`](../../Dovetail/Consensus/Bitcoin/MiningGrowth.lean) executes these
steps in each epoch:

1. A controller chooses a plan from the current node views and arbitrary memory.
2. Its preliminary messages are processed using the existing `Network.deliver`.
3. A fresh uniform sample from a finite, nonempty `Seed` selects a candidate for
   the chosen node's resulting tip. `discover` validates it.
4. A rushing response can inspect the sample and discovery result and deliver
   arbitrary branches. Invalid branches still pass through the node verifier.
5. Every node receives the discovered branch, if any, before the next epoch.
   The controller also updates its memory.

The memory can encode private histories and previous samples. Responses can
include duplicates, invalid candidates and heavier competing branches. Their
construction is not charged to an adversarial hash-query budget in this model.
The controller sees all modeled node views; no restriction on that knowledge is
needed for the growth result. There is one sampled candidate attempt per epoch,
but that is not an implementation-level bound on hash computations.

## Deterministic result

Work here is the verifier's cumulative integer score; the theorem does not
measure actual hashing cost or energy. Let `W₀` be the minimum initial work
among the nodes, and let
`w = minimumBlockWork = blockWork powLimit`. The proof establishes `w > 0`.
The deterministic bridge permits changing difficulty: admitted targets remain
bounded by `powLimit`. Every accepted block contributes at least `w`; replaying the extended branch
reconstructs the accepted state. Delivering a valid branch makes a recipient's
selected work at least that branch's work, even if it keeps a different branch.

Consequently, if an outcome has `S` successful discoveries, then every node `i`
in that outcome satisfies

\[
W_i \ge W_0 + wS.
\]

This is `experiment_growth`. `experiment_invariant` proves that all node views
remain replay-validated and `S ≤ trials`; `experiment_supply` proves the existing
supply cap for every supported outcome. The initial state may contain different
valid chains. Equal work need not imply equal tips.

## Probability result and its premise

[`AdaptiveMining`](../../Dovetail/Consensus/Bitcoin/AdaptiveMining.lean) derives the
probability argument for an adaptive state transition. For each pre-terminal
reachable state, `failure_fraction` identifies the failure probability as

\[
\frac{\#\{\text{seeds whose candidate is rejected}\}}{\#\mathrm{Seed}}.
\]

`QueryCoverage … δ T s` requires this fraction to be at most `δ` at every state
reachable before the chosen horizon `T`, starting at `s`. It says nothing about
times after that horizon. This matters for the fixed admission clock and finite
header limits of the existing node verifier. The premise is local candidate
coverage, not an assumed chain-growth conclusion.

For any `0 < z ≤ 1`, `chainwork_lower_tail` proves

\[
\Pr[\exists i,\ W_i < W_0 + wk]
\le \frac{\bigl(z+(1-z)\delta\bigr)^T}{z^k}.
\]

Fresh seeds are independent. The success indicators need not be independent:
the plan and candidate family may depend on all past state and memory. The proof
bounds the generating function of the actual success count recursively, applies
a lower-tail inequality, and transfers it through the deterministic work theorem.

`quarter_rate` specializes to `δ = z = 1/2` and `T = 4r`:

\[
\Pr[\exists i,\ W_i < W_0 + wr] \le (81/128)^r.
\]

The half-success assumption is an illustrative parameter, not Bitcoin's actual
hash success probability. Establishing useful coverage for concrete SHA256d
candidates requires additional analysis or a cryptographic model. A controller
that always constructs invalid blocks does not satisfy positive coverage.

## Checks and remaining obligations

[`BitcoinMiningRegressions`](../../tests/BitcoinMiningRegressions.lean) checks a
four-attempt positive-coverage witness with the explicitly synthetic `Scenarios`
backend. It also checks rejection of an overpaid coinbase, an unchanged peer
under selective delivery, a finite fair-sample example, and two different tied tips after
complete publication. That last witness rules out inferring branch agreement
from this work-growth theorem. These are regression fixtures, not concrete SHA
mining claims.

Five named requirements expose experiment validity, deterministic work growth,
the general probability bound, its numerical specialization and supply safety.
All three production modules are imported by the audited umbrella. Validation
evidence is recorded in the [scoped report](../../review/bitcoin-mining-validation.md).

The epoch boundary enforces complete dissemination before the next attempt.
It is not a wall-clock deadline and does not allow overlapping honest attempts
during propagation. A consistent random oracle, honest/adversarial query budgets,
reachable private block trees and bounded-delay concurrent mining are still
needed for the broader network-security argument. Work growth alone supplies
neither chain-length growth nor an ownership bound on selected blocks. Common
prefix, chain quality, merchant observations and the connection to the isolated
infinite catch-up theorem remain in the [open obligations](BITCOIN_OPEN_OBLIGATIONS.md).
