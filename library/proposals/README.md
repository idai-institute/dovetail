# Incomplete library proposals

These two data-access templates are preserved from `library/proposals` at
`4489faa61`, but are excluded from the active catalog. Their generated sources
import modules that are absent from this repository:

- `Dovetail.Exchange.DataAccess`
- `Dovetail.Exchange.Reference.Projection`
- `Dovetail.Exchange.DataAccess.Exec`

The old `validated` flags have been cleared. Neither the prose promises nor the
embedded certificate references establish a checked data-access protocol here.
The original JSON and history remain available for future implementation work.

Before promoting either proposal to `library/entries/templates/`, supply and
audit its dependencies, instantiate its specification and candidate, and check
its certificate and executor against the current pinned toolchain. A check of
the generic `Specification` or `PerfectPrivacy` declaration is insufficient.
