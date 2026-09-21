# Bitcoin completion work

The active objective is to close all gaps described in the Bitcoin audit: transaction
authorization, contextual resource counting, correspondence of algorithms and wire
formats, historical consensus, a connected mining/network security experiment,
mining incentives, and operational node refinement. Component completion does not
mean the full objective is complete.

Work began 2026-09-21 at 13:28 UTC. The requested cutoff for starting additional
work is 15:30 UTC; remaining work must be paused at 16:00 UTC.

| Obligation | Evidence needed | Initial state |
| --- | --- | --- |
| Script and signatures | Concrete interpreter, signature-message algorithms and verifiers; semantic and authorization proofs | Script callback; no complete interpreter |
| Resource counting | Concrete contextual counts against pinned consensus rules; connected block enforcement | Supplied sigop counter |
| Parsing and algorithms | General transaction/block completeness and specification correspondence | Header inverse and checked byte integrity; finite fixtures |
| History | Complete activation/exception rules and historical replay correspondence | Selected heights, simplified BIP30 checks |
| Network consensus | Resource-bounded adaptive mining, private trees and delivery in one experiment; settlement/security proofs | Node safety and separate IID race |
| Incentives | Actual mining utilities, strategy space and equilibrium/coalition analysis | No substantive Bitcoin game |
| Operational execution | Storage/undo, clock, recovery and networking refinements | Full replay and fixed admission clock |

All changes must retain the existing proved monetary invariants and explicitly
state unresolved correspondence obligations. No cryptographic hardness or network
security conclusion may be introduced as a correctness axiom.

## Contextual resource-counting increment

Implemented a concrete instruction decoder and legacy/P2SH/witness-v0 counter,
with explicit mainnet flag exceptions. The old arbitrary sigop callback is removed.
Proofs establish sufficient decoding/counting fuel, exact instruction-counting
semantics, agreement with accepted UTXO transitions, and block-limit enforcement.
The bundle now checks 43 requirements. Focused tests, full repository validation and the independent kernel recheck pass
(215 modules, 345 requirements, 8,881 safe declarations); this work does not complete Script or Taproot execution
budgets, and it does not discharge C++ correspondence.


Implementation commit: `594181b`. Evidence: `review/bitcoin-sigops-validation.txt`
and `review/bitcoin-sigops-kernel.txt`. The [open-obligations guide](BITCOIN_OPEN_OBLIGATIONS.md)
explains the remaining scope. The full objective is still active.


## General parser-completeness increment

`WireRoundtrip` proves transaction and block prefix parsing for representable
candidates, exact-decoder roundtrips under the byte cap, encoding injectivity,
and identical serialized/structured submission behavior. The bounds contain no
parser-success premise. The Bitcoin bundle now checks 50 requirements. The
independent Core byte/hash fixtures remain relevant correspondence tests; this
does not establish full C++ equivalence. Focused build, 54 Bitcoin regression theorems (69 audited declarations), independent
Core byte fixtures, node/race policy tests and the imported-proof kernel recheck
all pass. The kernel audit covers 8,979 safe production declarations. Evidence
is recorded in `review/bitcoin-parser-{kernel,regressions,integration,wire-tests}.txt`.
The previous complete all-protocol workflow record remains the sigop checkpoint;
the full workflow will be refreshed after the remaining implementation work.
