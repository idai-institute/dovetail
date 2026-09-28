# Bitcoin Core differential audit

This optional suite compares Dovetail's compiled Script evaluator with the actual
`VerifyScript` function from pinned Bitcoin Core v30, commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. It compiles a small reference executable;
it does not run a node or use Dovetail to generate expected acceptance results.
The runner fingerprints the entire upstream `src/` tree, including headers and
the bundled secp256k1 library, before building it.

With an unmodified source checkout or extracted GitHub archive of that commit:

```sh
python3 scripts/resource_limited_run.py -- \
  python3 tests/bitcoin_core_differential/run.py \
  /path/to/bitcoin-d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3 \
  /tmp/dovetail-core-comparison
```

CMake, a C++20 compiler, and the repository's Lean toolchain are required. The
build directory must be outside the upstream source tree. `--suite script` or
`--suite taproot` selects one suite. The full run takes several minutes, chiefly
because Lean computes the Taproot elliptic-curve commitments. Build files and
JSON reports are written only to the supplied build directory. This optional
upstream-source dependency is not part of the portable `scripts/validate.py` run.

The deterministic suites cover:

- 6,945 legacy/witness-v0 cases: every opcode with several initial stacks and
  flags, seeded short scripts, inactive branches, numeric and stack boundaries,
  transaction versions and sequences, and the independent DER edge fixtures.
- 1,016 Taproot cases: every opcode, success-opcode policy, seeded scripts,
  annexes, public-key lengths, signature budgets, witness limits, future leaf
  versions, malformed pushes, and invalid control blocks. Core constructs the
  valid output commitments independently before both evaluators receive them.

The report records acceptance disagreements with their complete Lean requests.
Both suites passed during the 28 September 2026 audit (1,195 and 410 accepted
cases, respectively). They compare acceptance, not exact error codes. They do
not prove universal equivalence, exercise all valid signatures, or check full
chain validation. The permanent transaction/signature fixtures and Lean proofs
provide separate coverage.
