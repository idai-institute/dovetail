# Bitcoin proof increment — 29 September 2026

This increment adds six certified requirements, taking Bitcoin's bundle from
59 to 65. The two new production modules contain 26 named theorems, including
supporting lemmas; theorem counts and requirement counts are different measures.

- `ScriptNumberRoundtrip`: integer-to-bytes-to-integer roundtrips for arbitrary
  integers; the reverse roundtrip for minimal byte strings; encoder minimality
  and injectivity; uniqueness of minimal representations; exact length-limited
  numeric acceptance of encoder outputs.
- `TransactionAuthorization`: every accepted transaction input was checked
  against a mature original coin at the actual input index. With a unique UTXO,
  active witness/Taproot flags, a native 32-byte v1 program and a key-path witness,
  acceptance entails an empty unlocking script and the concrete Schnorr check
  on that transaction's signature hash and ordered spent outputs. Both optional
  annex cases are covered. The signature's hash type controls field commitments.

These proofs establish properties of the executable Lean definitions. They do
not establish cryptographic unforgeability, all-input agreement with Bitcoin
Core, or network settlement. The source implementations of Script numbers,
Script execution, signature hashing and transaction execution were not changed.

Lean-input fingerprint:
`046e9c694f2361010acfdbc08a8b6eb4d35c634fd3f80391a8d9120f8310bf35`.
The certificate report also records the manifest digest. The model certificate
retains zero external-premise dependencies; the two existing deployment packages
remain separately checked.

Every proof invocation used `scripts/resource_limited_run.py` with the default
2 GiB process-tree memory limit, no swap, two-core CPU quota and one Lean worker.
Checks ran sequentially. The pre-existing full validation job was allowed to
finish before any new proof check or change to its source inputs. Drafting during
that job used an isolated worktree, removed after integration.

| Check | Result / evidence |
| --- | --- |
| Production umbrella | All 264 production modules imported, including both new modules |
| `lake build` | Passed, including both new modules, Bitcoin's certificate, its assumption module and the umbrella; only existing unrelated linter warnings |
| `lake env lean -t0 -j1 Audit.lean` | Passed for 11,404 safe declarations; [axiom log](bitcoin-proof-axioms.txt) |
| `tests/BitcoinExecutionRegressions.lean` | Passed; nine new boundary regressions, 44 safe regression declarations audited; both new main theorems' logical dependencies printed |
| `tests/BitcoinRegressions.lean` and `tests/BitcoinScriptRegressions.lean` | Passed, including their 69- and 42-declaration recursive audits; [integration log](bitcoin-proof-integration.txt) |
| `tests/test_bitcoin.py` | Passed independent SHA/genesis vectors, mature conflicting spends/reorganization, both package acceptances and both banned-premise rejections; [integration log](bitcoin-proof-integration.txt) |
| Fresh kernel replay of both new production modules | Passed for 44 and 28 module-owned roots respectively; [module reports](bitcoin-proof-kernel.json) |
| `scripts/dovetail.py check protocols/bitcoin-consensus.json --json` | Verified all 65 requirements and replayed 1,361 dependency declarations; [certificate report](bitcoin-proof-certificate.json) |
| Source provenance | Recomputed fingerprint matches the verified certificate after the integration checks |
| Source review | No unfinished proof, native-decision proof, added axiom, unsafe or partial implementation introduced; whitespace checked |
| `docs/ORIGINAL_FORMALIZATION.md` | Preserved unchanged |

The module replays cover all 72 new module-owned roots, including helpers not
selected by the certificate. Their dependency counts overlap and are not unique
theorem counts. Axiom auditing and independent proof-body replay are separate
checks, both performed here.

The preceding full repository workflow passed for its 262-module, 422-requirement
snapshot and was recorded in commit `dd7a467`. After this focused increment, the
complete workflow was run again against the expanded tree: all 264 modules passed
raw kernel replay, all 25 manifests passed with 428 named requirements, and the
recursive axiom audit accepted 11,404 safe declarations. The current global reports,
catalog and validation record contain that source-matched result.
