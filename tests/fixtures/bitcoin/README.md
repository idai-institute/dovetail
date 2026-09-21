These files are unmodified Bitcoin Core v30.0 test fixtures at commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`:

- [tx_valid.json](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/test/data/tx_valid.json)
- [blockfilters.json](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/test/data/blockfilters.json)

They are distributed under Core's MIT license; the original COPYING is included.
The tests check transaction parsing/re-encoding and block parsing/hash/Merkle
computations. They do not establish Script validation or full chain acceptance.
The block fixtures are testnet data; they are not replayed under mainnet rules.
