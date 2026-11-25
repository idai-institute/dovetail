# Security policy

## Reporting

Use [GitHub private vulnerability reporting](https://github.com/idai-institute/dovetail/security/advisories/new)
to report a vulnerability privately. Maintainers can coordinate a fix in a draft
repository security advisory and publish the advisory after a fix is available.
Do not put undisclosed vulnerabilities or credentials in public issues or PRs.

This reporting route must be enabled when the repository becomes public.
GitHub provides repository advisories and private reporting for public
repositories; while Dovetail is private, existing collaborators should use their
established private maintainer channel. A private issue or PR is not a durable
confidential channel if its repository will later become public.

Include the affected commit/toolchain, a minimal reproduction, expected versus
observed behavior, and the claim or trust boundary affected. Reports about a
checker accepting an invalid certificate, incomplete provenance checks, or a
formal statement that fails to express an advertised guarantee are in scope.
Explain the stated assumptions when reporting a counterexample to a model.

## Supported scope

Dovetail is experimental. Maintainers investigate reports against `main` and
identify affected tagged versions when available. There is no promise of
backports to every historical research snapshot or of a fixed response time.
Reference runtimes and demos are not production network services.

See [verification boundaries](docs/audits/VERIFICATION.md) and
[validation evidence](VALIDATION.md). A successful proof check does not establish
the truth of external assumptions, cryptographic implementations or deployment
security. Reports should distinguish these boundaries from checker defects.
