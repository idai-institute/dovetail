# Library registry and local development

Dovetail discovers published protocols through a default signed registry at
`github://idai-institute/dovetail`. GitHub Releases stores the catalog, source
bundles and TUF metadata; a database or continuously running registry server is
not required. The authoritative sources and contribution reviews remain in this
repository. [`dovetail library submit`, `prepare`, `export` and
`publish`](LIBRARY_CONTRIBUTIONS.md) prepare a contribution and open a draft pull
request; maintainers use `dovetail registry publish` to distribute reviewed source
versions separately.

The registry uses the repository's existing visibility. While it is private,
authenticate `gh` with read access or set `DOVETAIL_GITHUB_TOKEN` in the
operator's environment. `GH_TOKEN` and `GITHUB_TOKEN` are also recognized.
Credentials are sent only to GitHub's API and are stripped from download redirects.

## Discover and use a release

All these commands have corresponding typed tools through Dovetail's CLI, MCP
and authenticated HTTP interface. Source installation, trust configuration and
publication require a local operator session; a remote peer cannot select code
to execute on another node.

```sh
dovetail library
dovetail library search ballot
dovetail library show dovetail/certified-public-ballot
dovetail library install dovetail/certified-public-ballot --version 0.1.0 --prepare
dovetail init --from dovetail/certified-public-ballot --version 0.1.0 --json - < project.json
dovetail library lock my-project
```

`project.json` supplies the usual project name, goal, authenticated participants,
parameters and explicitly accepted assumptions. Inspect `profiles.show` and
`tools describe library.instantiate` for the precise contract. Protocol selection
does not approve assumptions or participant keys.

First discovery fetches authenticated metadata. Later discovery uses the cached
catalog and reports its expiry. `dovetail library update` explicitly refreshes it.
Use `--offline` on search, show or install to require cached content. An expired
catalog remains readable with `stale: true`; it cannot authorize a new download.
Already installed, pinned projects remain usable offline. Losing a registry
connection never silently selects a local checkout or a different version.

Installation downloads sources without executing their Lake files. Optional
`--prepare` builds the common audit and native runtime tools under the local
2 GiB process-tree limit, one invocation at a time. It can reuse a compatible
local dependency cache while keeping mutable build files private. A cold install
needs network access to obtain the pinned Lean dependencies. Preparation runs
the selected library's Lake configuration with the caller's permissions, so its
build sources must be trusted. Authored candidate proofs subsequently run in a
separate sandbox. The Linux systemd
user session, Elan/Lean and Bubblewrap prerequisites still apply. The Python
wheel includes the registry client, public trust root and resource limiter;
it does not include Lean or Mathlib. Preparing the Ethereum entry also prepares
its separate proof backend; independent replay remains part of project
verification. Contract tools remain managed through
`toolchain.install`.

Preparation is not project verification. Continue through requirements approval,
candidate creation, independent build, deployment planning and deployment approval
in the [agent workflow](AGENT_WORKFLOW.md). Every participant installs the same
locked source release locally before checking an imported project.

## Combine published and local sources

Use a published release for a stable project and a named local checkout for
research. Dovetail snapshots both into immutable, content-addressed sources.
A local source can include uncommitted changes; its content digest distinguishes
those changes even if the Git commit remains the same.

```sh
dovetail registry list
dovetail registry add-local lab /absolute/path/to/dovetail
dovetail library search ballot --source lab
dovetail library install lab/certified-public-ballot --prepare
dovetail init --from lab/certified-public-ballot --json - < experiment.json
```

`local` names the configured development checkout
(`PXC_DOVETAIL_SOURCE` can select it). `dovetail` always names the bundled default
registry. Unqualified entry names use `dovetail`. Local entries never shadow
published entries. Named local source paths may differ between machines; the
source name and exact snapshot hashes must match.

A project pins one library snapshot. Its authored candidate modules can extend
that published library. To change the library itself, work in a named checkout
and explicitly select its snapshot. Dovetail does not merge conflicting Lean
module trees through search-path precedence.

Each project's signed specification includes the source authority, entry and
version, source commit, archive and inventory hashes, catalog-entry hash, Lean
toolchain and compatible runtime-profile hashes. Export/import carries that lock.
A peer's lock does not cause automatic downloads or register a new trust root.

Updating the index leaves every project unchanged. To adopt a newer published
release or current local edits:

```sh
dovetail library update
dovetail library upgrade dovetail/certified-public-ballot --version 0.2.0 \
  --project my-project --expected-spec-digest CURRENT_SPEC_DIGEST
```

This is a specification revision: previous approvals, candidates and release
authority cannot authorize it. Inspect the result, obtain fresh approvals and
rebuild. An already installed local version can be selected explicitly after the
working checkout changes.

Existing projects created against a checkout without a library lock keep their
previous behavior. Use an explicit upgrade to adopt managed source pinning.
With no source checkout, creating a supported runtime project selects the default
registry; research-only projects must select their base library explicitly.

## Authentication and evidence

The bundled TUF root authenticates signed metadata and target hashes. The client
checks signatures, expiry, version rollback, metadata consistency and downloaded
lengths before extracting a bounded archive. Root rotation requires signatures
from the old and new root keys. Source changes after installation block further
verification or deployment from that snapshot.

Publisher authentication establishes who supplied these exact bytes. It does
not establish semantic correctness, human review, successful local proof replay
or permission to deploy. Discovery reports those statuses separately. Historical
machine checks remain historical evidence. Project verification and locally
bound deployment receipts retain their existing trust boundaries.

Cached compiled dependencies can speed setup. Local evidence remains bound to
the selected source and installed checker. Changing a version, source, checker,
profile or project specification cannot inherit an old deployment authorization.
The registry does not make a publisher's cached receipt equivalent to an
independent participant check.

## Additional registries

Register a publisher's public root obtained through a trusted channel:

```sh
dovetail registry add research https://registry.example.org \
  --trust-root research-root.json
dovetail library update --source research
dovetail library search consensus --source research
```

A source name cannot silently change origin or root. Use a new name when choosing
another authority. Static HTTPS registries serve `metadata/` and `targets/`
directories from the release builder. Explicit local `file://` and loopback HTTP
registries are supported for integration tests.
Static hosts must retain previous content-addressed targets when replacing
metadata; a publication mirror downloads metadata, not every historical bundle.

## Maintainer publication

Keep signing keys outside the repository. The public bootstrap root belongs in
the installed client. Initial setup creates distinct Ed25519 keys for root,
targets, snapshot and timestamp roles:

```sh
dovetail registry initialize --signing-directory /private/registry-keys \
  --root-path /private/new-registry-root.json
```

For the default registry, use the existing key set matching the bundled root;
initialization does not replace that root. Keep the root private key offline.
Do not put private keys into Git, source bundles, logs or pull requests.

After source review and validation, commit and push the source revision. Prepare
assets from a clean checkout, then inspect the output before publishing:

```sh
dovetail registry mirror --output /private/previous-publication
dovetail registry release --signing-directory /private/registry-keys \
  --previous /private/previous-publication --version 0.2.0 \
  --output /private/new-publication
dovetail registry publish --output /private/new-publication \
  --expected-repository idai-institute/dovetail --expected-commit FULL_COMMIT
```

Omit mirror and `--previous` for the first publication. A release contains a
deterministic source bundle, catalog and signed TUF metadata. Publication uploads
a draft first and publishes only after all assets are uploaded. An interrupted
upload leaves a draft for inspection. Version identifiers and source commits
cannot replace an existing release. Clients also authenticate the content rather
than relying on mutable GitHub tags.

Timestamp metadata expires after seven days; targets and snapshot metadata expire
after ninety days. Renew metadata without changing any source version:

```sh
dovetail registry mirror --output /private/previous-publication
dovetail registry refresh --signing-directory /private/online-keys \
  --previous /private/previous-publication --output /private/refreshed-publication
dovetail registry publish --output /private/refreshed-publication \
  --expected-repository idai-institute/dovetail --expected-commit FULL_COMMIT
```

Renewal needs only the public root and the three online role keys. The checked-in
`.github/workflows/library-registry.yml` performs this daily when merged into
`main`, with repository variable `DOVETAIL_REGISTRY_ENABLED=true` and secrets
`DOVETAIL_REGISTRY_TARGETS_KEY`, `DOVETAIL_REGISTRY_SNAPSHOT_KEY` and
`DOVETAIL_REGISTRY_TIMESTAMP_KEY`. The root private key is never needed by that
workflow. Monitor renewal failures: expired metadata intentionally blocks fresh
downloads until a valid renewal is published.
