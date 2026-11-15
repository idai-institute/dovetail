# Connected Bitcoin mining growth — 29 September 2026

All scoped checks below passed. This records a Bitcoin proof increment, not a
claim that the remaining Bitcoin network-security obligations are closed.

This increment adds five requirements to Bitcoin's bundle, taking it from 65 to
70. It connects finite candidate sampling to the existing `connect`, branch
replay and network delivery definitions. The [model guide](../docs/bitcoin/BITCOIN_MINING.md)
states the precise transition, probability bound and limitations.

The proved growth statement concerns cumulative integer work in finite epochs.
It assumes replay-validated initial nodes, complete dissemination of each
discovery before the next attempt, independent uniform finite seeds, and a bound
on the actual rejected-candidate fraction at each pre-terminal reachable state.
It does not assume independent block winners or the desired network inequality.
It does not establish concrete SHA256 sampling coverage, a hash-query budget,
concurrent bounded-delay mining, common prefix, chain quality or settlement.

Lean-input fingerprint:
`b99b582925b225fee4b812214f51958d8df8dd5dee5dbd67c8f565a0ed573b10`.
Manifest fingerprint:
`3d71471306efb652c7f920c341cc8942b00932b5fa456a4ad1b3cd3911ca4099`.

Draft proof checks ran on isolated GitHub runners while the pre-existing local
full validation continued with its original inputs. That full validation finished
successfully before any local proof check for this increment began: 25 manifests,
428 requirements and 11,404 safe declarations at its preceding source snapshot.
The isolated drafting worktree preserved the main checkout and unrelated edits.

The final scoped checks then ran sequentially on the shared Linux host through
one `resource_limited_run.py` invocation, with the default 2 GiB process-tree cap,
no swap, 200% CPU quota and one Lean worker. No resource limit was increased.
The complete library built successfully using the existing dependency cache.

| Check | Result / evidence |
| --- | --- |
| Umbrella imports | All 267 production modules covered |
| `lake build` | Passed for the complete library, including the new modules, expanded certificate, assumption module and umbrella; [build log](bitcoin-mining-build.txt) |
| Audit backend and Bitcoin executable | Built successfully; [tool build log](bitcoin-mining-tools.txt) |
| `Audit.lean` | Passed for 11,526 safe Dovetail declarations; [axiom log](bitcoin-mining-axioms.txt) |
| Mining regressions | Passed; 21 safe regression declarations audited; [regression log](bitcoin-mining-regressions.txt) |
| Bitcoin integration and assumption-policy tests | Passed independent SHA/genesis vectors, mature conflicting spends, reorganization, both allowed packages and both banned-premise rejections; [integration log](bitcoin-mining-integration.txt) |
| Fresh kernel replay of all three new modules | Passed for 25, 35 and 57 module-owned roots respectively; [module reports](bitcoin-mining-kernel.json) |
| Expanded certificate | Verified all 70 requirements, with strict assumption-policy inspection and fresh replay of 1,434 dependency declarations; [certificate report](bitcoin-mining-certificate.json) |
| Provenance | Source fingerprint recomputed before and after the checks and matched the verified certificate |
| Source review | No added axiom, unfinished proof, native-decision proof, unsafe or partial implementation; whitespace checked |

Module replay covers all 117 new module-owned declarations, including helpers
not selected by the certificate. Their dependency counts overlap and are not
unique theorem counts. Kernel replay and logical-axiom auditing are separate
checks, both performed here. The closed model certificate retains zero
external-premise dependencies; the growth propositions have the explicit local
coverage premise described above, and make no deployment-conformance claim.

The scoped commands were `lake build`, `lake build dovetail-audit bitcoin-demo`,
`lake env lean -t0 -j1 Audit.lean`,
`lake env lean -t0 -j1 tests/BitcoinMiningRegressions.lean`,
`python3 tests/test_bitcoin.py`, one
`lake env ./.lake/build/bin/dovetail-audit --module MODULE` per new module, and
`python3 scripts/dovetail.py check protocols/bitcoin-consensus.json --json --strict-assumptions`.
On the shared host each command must be under the resource wrapper, either
individually or in a sequential parent invocation as in this run.

The replay launcher now inherits its caller's resource limits instead of
creating nested systemd user scopes. On the shared Linux host the documented
outer `resource_limited_run.py` invocation remains mandatory and retains the
default 2 GiB process-tree cap. CI can run the portable replay script directly.
The temporary focused CI commands have been removed. The normal workflow again
runs the entire `scripts/validate.py`, now including the mining regressions.
Compiled artifacts are cached, Lean uses one worker, and the job timeout is
three hours: the preserved full local validation alone took over 90 minutes.

`docs/ORIGINAL_FORMALIZATION.md` is unchanged. Existing global validation reports
and the generated protocol catalog retain their recorded snapshots. This scoped
record must not be represented as another complete `scripts/validate.py` run.
