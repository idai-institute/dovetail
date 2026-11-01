# Installation

Dovetail is a Lean 4 library with a Python checker. Everything is pinned in the
repository: you install the toolchain manager and let it select the exact
versions.

## Requirements

| Tool | Why |
| --- | --- |
| Git | Clone the repository and fetch pinned Lake dependencies |
| [elan](https://github.com/leanprover/elan) | Selects Lean from `lean-toolchain`; Lake comes with Lean |
| Python 3 | The checker and validation scripts (standard library only) |
| Node.js | Only for the full validation workflow |
| C/C++ compiler and `make` | Proof-automation dependencies, when prebuilt artifacts are unavailable |

Allow several GB of free disk space for Lean, mathlib and compiled artifacts.
No `pip` or `npm` install is needed to use the library or the checker.

## Set up

```sh
git clone https://github.com/idai-institute/dovetail.git
cd dovetail
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get      # pinned sources and precompiled mathlib
lake build Duper        # proof automation used by some developments
lake build              # the complete Dovetail library
```

!!! warning "Keep the pinned dependencies"
    Do not run `lake update` as a setup step. `lake-manifest.json` pins every
    dependency; changing it changes the inputs of every recorded result.

## Limiting memory on shared machines

Compiling large proof certificates can use a lot of memory. On a Linux host with
a systemd user manager, the repository provides a process-tree limiter
(2 GiB RAM, no swap, two cores, one Lean worker):

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only
```

Run one build or check at a time. A memory-limit failure is a failed check, never
evidence that a proof passed. Other environments can run the underlying commands
directly.

## Editor support

An editor is optional. The Lean 4 extension for VS Code picks up the pinned
toolchain automatically when you open the repository folder.

## Next

Continue with the [Quickstart](quickstart.md). For the complete development
workflow, see [Development and reproducibility](../developers/DEVELOPMENT.md).
