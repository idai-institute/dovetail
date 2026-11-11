# Example gallery

Each development below is a complete protocol model with a certified manifest.
The **main distinction** column names the boundary the development is careful
about; read it before reusing a result. Guides are part of the developer
documentation and include theorem names and exact assumptions.

## Worked introduction

| Development | Manifest | What it shows |
| --- | --- | --- |
| [Retrying transfer](../developers/guides/RETRY_PAYMENT_WALKTHROUGH.md) | tutorial source | End-to-end mathematics, DSL and Lean proofs of conservation and duplicate suppression |

## Mechanisms and markets

| Development | Manifest | Main distinction |
| --- | --- | --- |
| [Sealed auction](../developers/guides/AUCTION_PIPELINE.md) | `sealed-auction.json` | Truthful unilateral reporting versus collusion; permitted disclosure |
| [Combinatorial allocation](../developers/guides/COMBINATORIAL_AUCTION.md) | `combinatorial-auction.json` | Exact optimization and truthfulness versus coalition failure |
| [Shared infrastructure](../developers/guides/SHARED_INFRASTRUCTURE.md) | `shared-infrastructure.json` | Fixed-value coalition resistance; explicit transfer and insurance boundaries |
| [Stablecoins](../developers/guides/STABLECOINS.md) | `stablecoin.json` | Rational Terra run, reserve safety, endogenous demand risk, minimum collateral |

## Distributed systems and consensus

| Development | Manifest | Main distinction |
| --- | --- | --- |
| [Reliable broadcast](../developers/guides/RELIABLE_BROADCAST.md) | `reliable-broadcast.json` | Safety under arbitrary schedules versus liveness under fairness |
| [Bitcoin](../developers/bitcoin/BITCOIN_GUIDE.md) | `bitcoin-consensus.json` | UTXO and supply safety, valid fork choice, conditional mining risk; network consensus incomplete |

## Privacy

| Development | Manifest | Main distinction |
| --- | --- | --- |
| [Private selection](../developers/guides/PRIVATE_SELECTION.md) | `private-selection.json` | Full-transcript differential privacy with an enforced query budget |

## Research developments

These are open or partially resolved research questions. Their results are
precisely scoped; none claims to settle the underlying problem.

| Development | Manifest | Status |
| --- | --- | --- |
| [Fragment funding](../developers/research/FRAGMENT_FUNDING.md) | `fragment-funding.json` | Coalition resistance under alias fragmentation; novelty unestablished |
| [Multi-unit auctions](../developers/research/MULTI_UNIT_AUCTIONS.md) | none | Fixed-range lower bound and a tight baseline; the research target is unresolved |
| [Participatory budgeting](../developers/research/PARTICIPATORY_BUDGETING.md) | `participatory-budgeting.json` | Exact proportional representation and replay-safe settlement; manipulation is possible |

## Collections

| Collection | Contents |
| --- | --- |
| [Cross-domain use cases](../developers/guides/USE_CASES.md) | Smaller mechanisms and quorum protocols under `protocols/use-cases/` |
| [Stress tests](../developers/guides/STRESS_TESTS.md) | Primitives, semantic edge cases and checked counterexamples |
| [Protocol catalog](../developers/reference/PROTOCOL_CATALOG.md) | Every manifest and every certified requirement name (generated) |

## Running one

```sh
python3 scripts/dovetail.py check protocols/reliable-broadcast.json --model-only
lake exe reliable-broadcast-demo
```

The available demos are the `lean_exe` targets in `lakefile.lean`.
