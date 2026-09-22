# secp256k1 primality certificates

The factorization certificates and Lucas-primality proof structure in
`Dovetail/Consensus/Bitcoin/SecpPrimes.lean` are adapted from
[KeyAIGit/ecdlp-lean-verification](https://github.com/KeyAIGit/ecdlp-lean-verification),
commit `abd3fa3a82d8e97b1e777aafa3b7374f6fe776fe`, files
`Ecdlp/Proved/Secp256k1PrimeP.lean` and `Ecdlp/Proved/Secp256k1PrimeN.lean`.
The upstream repository is licensed under Apache License 2.0, reproduced here.

Modifications: narrow imports for the pinned Lean 4.19/mathlib toolchain,
Dovetail namespaces, standalone numeral conclusions, and replacement of every
native-decision step with reconstructed `reduce_mod_char`/`norm_num` proofs.
The production proofs retain the attributed certificate data and proof structure
but use Dovetail's proved tail-recursive
modular-power evaluator (`ModularCertificate`) and `decide +kernel` reconstruction.
Both modulus proofs pass with imported-proof trust disabled inside a 2 GiB scope.
No upstream compiler-trusted certificate is imported.
