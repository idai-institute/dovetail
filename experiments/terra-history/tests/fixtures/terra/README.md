# Data attribution and provenance

`may2022.json` is a derived subset of **Jiageng Liu, Igor Makarov and Antoinette
Schoar, Anatomy of a Run: The Terra Luna Crash**, replication package version 2,
27 July 2026, [DOI 10.17632/j5d8n7hzdy.2](https://data.mendeley.com/datasets/j5d8n7hzdy/2).
The publisher labels the data and generated exhibits
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Credit the authors and the underlying providers: Terra Classic public node
records, **Kaiko** exchange prices, **Flipside** Curve/native-swap extracts and
**Nansen** data used in constructing the source concentration series. The source
package acknowledges provider terms; this small derivative does not grant rights
to their full commercial databases. See the original package's `Datasets.md`.

Changes: filtered to the May 2022 window; aggregated hourly/daily; calculated
gross mint and hypothetical same-minute price marks; grouped flows by pre-run
aUST size; removed wallet identifiers. Missing prices remain missing. The source
floats have not been promoted to exact on-chain integer evidence. The cohort
ranking includes all positive pre-run accounts in the shipped size table, without
Jump's exclusions for intermediaries/TFL. It is not a replication of Jump's
small/medium/large classifications or a claim about beneficial-owner identities.

The archive SHA-256 and every used parquet member's SHA-256 are embedded in the
JSON. Reproduce it with `scripts/import_terra_history.py` in this package.
Raw archive download:
[replication archive](https://data.mendeley.com/public-files/datasets/j5d8n7hzdy/files/8c372276-69cb-4952-b045-6ddebc3b331b/file_downloaded).

`code-sources.json` contains references and hashes of the Terra Core and SDK files
used to specify the executable projection. It contains no vendored source code.
