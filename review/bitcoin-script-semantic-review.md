# Concrete Bitcoin Script review — 2026-09-21

Scope: the executable definitions added in `38a1dca`, their UTXO/block wiring in
`5427511`, and the semantic proofs and API correction in subsequent commits.
The reference is the pinned Bitcoin Core v30 commit recorded in the fixture README.
This is a source review and proof-boundary record, not a universal Core equivalence
certificate.

| Area reviewed | Finding and evidence | Remaining boundary |
| --- | --- | --- |
| Block context | `connect` passes the candidate header hash through `executeTransactions`; the concrete checker uses height/hash flags and the pre-transaction UTXO. `spentOutputs` constructs the entire input-ordered output vector. | Historical BIP30 overwrite exceptions and full historical replay are still absent. |
| Script execution | The fuel-free `Evaluation` relation requires actual decoding and actual instruction transitions. Decoder progress supplies sufficient fuel. The stack-bound theorem requires the initial bound. | These theorems relate two descriptions of the Lean evaluator, not every C++ execution. |
| Upgrade behavior | OP_SUCCESS scanning precedes initial stack limits. Future key types retain their consensus upgrade behavior but pay the signature budget. | A claim that every accepted witness obeys ordinary execution stack limits would be false for upgrade paths; no such claim is made. |
| Recognized tapscript keys | A successful nonempty check with a 32-byte key entails the concrete Schnorr check and an exact 50-unit budget cost. The theorem is symbolic in the transaction, script, key and state. | It does not make a fresh valid signature impossible. Empty signatures and future key types have different specified behavior. |
| UTXO pruning | `verify_unspendable` rejects any unlocking data for leading-OP_RETURN or oversized locking scripts. The transaction accounting already separates pruned value from fees. | Retained outputs need not be satisfiable; pruning is not a general satisfiability decision procedure. |
| Legacy SINGLE API | The main signature-hash wrapper already returned constant one correctly. The exposed preimage helper previously constructed an artificial message for the exceptional case. It now returns `none`; a regression connects this to the unchanged constant digest. | This does not claim constant one is outside SHA256d's mathematical image. The algorithm simply hashes no message in this branch. |
| Signature arithmetic | The verifier uses explicit residues, public-key/range/curve checks and concrete ECDSA/Schnorr operations. Binary modular exponentiation is proved equal to mathematical modular exponentiation for every modulus. | Group laws, executable group correspondence, unforgeability and side-channel properties are not established by these results. The later bounded-certificate increment separately proves primality of both moduli. |
| Independent computation | Pinned Core/BIP vectors and OpenSSL/hashlib-generated fixtures exercise signatures and sighashes. Concrete UTXO integration checks amount/output mutations, fees and replay rejection. | Finite comparisons are not all-input correspondence proofs. Fixtures supply UTXOs; they do not establish historical chain acceptance. |
| Monetary safety | The generic proofs remain parametric; a theorem specializes them to every adaptive byte-level client of `Concrete.primitives`. | Monetary conservation does not establish ownership, settlement finality, network progress or mining incentives. |
| Logical trust | Every production module is explicitly imported by the umbrella. Recursive axiom auditing covers safe declarations and dependencies, including private helpers by defining module. | Native fixture execution additionally uses the compiler/runtime; cryptographic security is not a consequence of a successful computation. |

The model still exposes arbitrary `Primitives` for alternative realizations. This
does not make the concrete realization a callback or axiom: `Concrete.primitives`
selects executable definitions without correctness proof fields. Conversely, a
monetary theorem quantified over arbitrary primitives must not be advertised as
proving authorization for all of them.

The full workflow and independent imported-proof kernel recheck are recorded
separately in `bitcoin-concrete-validation.txt` and `bitcoin-concrete-kernel.txt`.
Their completion and declaration counts are reported in the root validation record.
All local proof work uses the 2 GiB process-tree limiter with no swap. The earlier
unverified prime experiments remain outside the production import graph.


Subsequent in-flight certificate work closed the primality gap using a proved
bounded modular evaluator. The standalone imported-proof kernel audit is in
`bitcoin-bounded-primes-kernel.txt`; `SecpPrimes` connects the certificates to the
actual `Secp256k1.p` and `Secp256k1.n` constants. This does not establish curve
cardinality or generator order from primality alone.
