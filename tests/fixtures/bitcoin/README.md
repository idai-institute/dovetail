These files are unmodified Bitcoin Core v30.0 test fixtures at commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`:

- [tx_valid.json](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/test/data/tx_valid.json)
- [blockfilters.json](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/test/data/blockfilters.json)

They are distributed under Core's MIT license; the original COPYING is included.
The tests check transaction parsing/re-encoding and block parsing/hash/Merkle
computations. They do not establish Script validation or full chain acceptance.
The block fixtures are testnet data; they are not replayed under mainnet rules.


Signature fixtures added 2026-09-21:

- `sighash.json` is the unmodified 500-case Core v30 fixture at the same pinned
  commit, from `src/test/data/sighash.json` (MIT, existing COPYING).
- `bip340-test-vectors.csv` and `bip341-wallet-test-vectors.json` are unmodified
  files from `bitcoin/bips` commit
  `200f9b26fe0a2f235a2af8b30c4be9f12f6bc9cb`, paths
  `bip-0340/test-vectors.csv` and `bip-0341/wallet-test-vectors.json`.
  BIP340 is BSD-2-Clause and BIP341 is BSD-3-Clause; see their respective
  `BIP340-LICENSE` and `BIP341-LICENSE` files.
- `bip143-examples.json` transcribes the first native and wrapped P2WPKH
  signature-hash examples in BIP143, including transaction, scriptCode, amount,
  input index and expected hash. BIP143 is public domain. Serialization length prefixes are excluded
  from the stored raw scriptCode.
- `ecdsa-openssl.json` contains public test-key signatures generated and verified
  independently with the cryptography/OpenSSL versions named in the file.
  Private scalars 1 through 8 are intentionally public test data. Both S forms
  and compressed/uncompressed keys are checked, plus changed-message failures.
  No Python package is needed to consume these frozen fixtures.

These tests establish finite executable agreement. They do not prove group laws,
primality, all-input implementation equivalence, or signature unforgeability.


`script_tests.json` and `tx_invalid.json` are unmodified Core v30 files from
`src/test/data/` at the same pinned Core commit. `script-opcodes.json` transcribes
the opcode enum from that commit's `src/script/script.h`. The fixture translator
uses Core's `src/test/util/transaction_utils.cpp` credit/spend transaction layout.
`script-taproot-generated.json` freezes the four auto-generated Taproot controls
and outputs, using independent OpenSSL public-key derivation with Core's public
test scalar 1. The source fixture's expected results remain unchanged. The
Script suite compares all 1,212 acceptance/rejection outcomes, not error codes.
