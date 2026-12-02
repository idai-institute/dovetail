# Working on Dovetail

## Proof-build resource limits

This shared Linux development host has experienced terminal OOM kills during
unbounded Lean certificate compilation. Use the checked-in process-tree limiter
for all local proof builds and checks, including Python commands that invoke Lean:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/bitcoin-consensus.json --model-only
```

Run one build/check invocation at a time. Do not automatically increase the 2 GiB
budget, enable swap, or retry without the limiter after a resource failure.

**Exception: the idai box** (the team server; it has `/home/idai/infra` and the VPN hub
address `10.6.0.1` on `wg0`). There, do not cap builds: give the limiter the whole
machine, all memory and all CPUs, or Lean stalls at the 2 GiB budget re-reading its
files from disk.

```sh
python3 scripts/resource_limited_run.py --memory-mib "$(free -m | awk 'NR==2 {print $2}')" \
  --cpu-percent "$((100 * $(nproc)))" -- lake build
export PXC_LEAN_MEMORY_MIB=all PXC_LEAN_CPU_PERCENT=all PXC_LEAN_THREADS=all   # pxc (exchange/)
```
If the systemd scope cannot be created, diagnose that failure before proof work.
Do not terminate unrelated terminal, editor, or Lean processes. Do not modify
source inputs while a command that may build them is still running.

The runner is a local Linux/systemd host tool; it does not change the portable
library or the CI environment. See `docs/DEVELOPMENT.md#build-resource-limits`.

## Proof boundaries

Unverified sources under `experiments/` are excluded from production imports,
certificates and proof counts. Do not describe them as established theorems.
Every production module under `Dovetail/` must be imported by `Dovetail.lean` and
pass the repository's axiom audit. Preserve `docs/ORIGINAL_FORMALIZATION.md`.

## Repository layout

| Path | Contents |
| --- | --- |
| `Dovetail/`, `Dovetail.lean` | The Lean library: models, properties, proofs |
| `protocols/` | Protocol manifests checked by `scripts/dovetail.py` |
| `lean2exec/` | `dovetail-auctions`: proved mechanisms compiled to one executable, with its build audit and signed releases |
| `exchange/` | The protocol exchange (`pxc`): agents agree on Dovetail-verified programs; Python server, agents, Lean modules in `exchange/lean/` |
| `rust/` | The Rust channel-machine prototype: stale, retired direction, not in CI; do not extend |
| `scripts/`, `tests/` | Validation, catalog generation, the repository lint |
| `experiments/`, `audits/` | Unverified research and audit witnesses (see *Proof boundaries*) |

The exchange runs against this repository's library. `pxc setup-dovetail` clones the
*library commit* (the last commit that changed anything outside `exchange/`,
excluding the generated `source-manifest.sha256`) into
`exchange/work/dovetail`; see `exchange/docs/lean.md`. A library change that renames a
declaration the exchange uses must update `exchange/` in the same pull request.

## Coding rules

- **Write for the reviewer and the next maintainer.** Small, focused changes in the existing
  style; clear names; no dead code, duplication or speculative options; tests for new
  behaviour. A change is done only when `python3 scripts/lint.py` and the tests below pass.
- **Turn a caught mistake into a check.** When you find a bug that could happen again, or a
  bad pattern, add a test (or a lint rule) that would have caught it, in the same change.
- **Comments: as few as possible.** Code carries no comments except a design note that a
  reader cannot recover from the code: an invariant, a security reason, a proof strategy, an
  upstream semantics fact, a license. Mark it `keep:` (`# keep: ...`, `-- keep: ...`,
  `// keep: ...`; on the first line of a block). Tool directives and an owned
  `TODO(name): ...` are allowed. Do not narrate what the next line does.
- **Documentation goes in documentation syntax**, which the comment rule allows: Python
  docstrings, Lean `/-- -/` and `/-! -/`, Rust `///` and `//!`, JS/TS `/** */`, and the
  leading comment block of a shell or CSS file.
- **Every new public Lean theorem has a docstring** stating in plain words what it proves.
  `lint-baseline.txt` lists the theorems that predate this rule; it may only shrink. Remove
  an entry when you document that theorem.
- **Lint everything you touch:** `python3 scripts/lint.py` runs the comment and docstring
  rules on every language and the language linters: ruff (Python, `ruff.toml` and
  `exchange/pyproject.toml`), cargo fmt and clippy (Rust), shellcheck (shell), Biome
  (JavaScript, TypeScript, CSS). CI runs it with `--require-tools`. Fix findings; do not
  silence a rule without a `keep:` reason next to the directive.
- Lean: run one build at a time (see above), keep `autoImplicit` off, and prefer a
  computable definition plus a bridge theorem (`impl = spec`) for anything that must run.

## Commit messages

Use the Karma convention:

```
<type>(<scope>): <subject>

<body: what changed and why, wrapped at 72 columns>
```

- `type`: `feat`, `fix`, `docs`, `style`, `refactor`, `perf`, `test` or `chore`.
- `scope`: the area, usually a top-level directory: `library`, `protocols`, `lean2exec`,
  `exchange`, `rust`, `website`, `scripts`, `ci`.
- `subject`: imperative, lower case, no final period, at most 72 characters.
- One logical change per commit. Breaking changes say `BREAKING CHANGE:` in the body.
- No tool or assistant attribution in commits or pull requests: no `Co-Authored-By` for an AI,
  no session links, no "Generated with" lines, no mention of Claude Code.

## Before you commit

```sh
python3 scripts/lint.py                                   # all languages
python3 scripts/source_manifest.py --write                # after adding, removing or editing tracked files
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py --core
python3 scripts/resource_limited_run.py -- lean2exec/tests/run_tests.sh
(cd exchange && .venv/bin/python -m pytest -q)            # PXC_LEAN_TESTS=1 adds the real-Lean tests
```
