# Lean area: Dovetail workspace, toolkit and data-access specifications

The lean area is the only part of the Cooperation Machine that runs Lean. It provides:

- `pxc setup-dovetail`, which builds the shared checking tree `work/dovetail` (`src/pxc/lean/workspace.py`);
- `pxc.lean.LeanToolkit`, the real implementation of `pxc.core.lean_api.LeanToolkit` (`src/pxc/lean/toolkit.py`);
- the Lean library `Dovetail.Exchange.*` (sources in `lean/`, mirrored into the workspace);
- the catalog entries `library/catalog/data-access-projection.json` and `data-access-row-filter.json`.

## Setup

```sh
env -u UV_PROJECT_ENVIRONMENT uv run pxc setup-dovetail            # clone, copy .lake, sync, build
env -u UV_PROJECT_ENVIRONMENT uv run pxc setup-dovetail --sync-only  # after editing lean/
```

The command runs these steps. Each one is idempotent.

1. **Clone.** It clones the repository at its *library commit* into `work/dovetail`: the last commit that changed anything outside `exchange/`, excluding the generated `source-manifest.sha256` (`git log -1 -- . ':(exclude)exchange' ':(exclude)source-manifest.sha256'`). Commits that only touch the exchange keep the same pin, so the tree stays valid across them. It uses `git clone --shared --no-checkout` and then checks out a detached HEAD. The repository checkout is never modified. If `work/dovetail` already exists at a different commit, the command refuses to continue: move it aside and rerun after a library change.
2. **`.lake`.** If the repository root has a built `.lake` (`lake build` at the root), and its `lake-manifest.json`, `lean-toolchain` and `lakefile.lean` are byte-identical to the pinned ones, the command resolves the `.lake` directory and copies its contents with `cp -a`. A symlink at the donor path is followed before copying, so it cannot silently share the donor cache. An existing workspace cache that aliases the donor is rejected. This is a plain copy, not hard links. The copy goes into `.lake.partial` and is then renamed, so a half-finished copy is never mistaken for a complete one. If the pins differ or the root has no `.lake`, the command runs `lake exe cache get` through the limiter instead. That only provides mathlib oleans, so the first `dovetail-audit` link then has to compile everything natively, which is slow.
   - Lake reuses unchanged artifacts and rebuilds modules whose source or dependencies differ from the donor checkout.
3. **Sync.** It mirrors `lean/Dovetail/Exchange/**` into `work/dovetail/Dovetail/Exchange/`. Files are compared by content and replaced atomically.
   - `.pxc-sync.json` records the files that were synced. Only those files are deleted when they disappear from `lean/`.
   - The party areas `Requests/*` and `Candidates/*` are never touched, and `lean/` may not contain them.
4. **Build.** It builds `dovetail-audit` and `Dovetail.Protocol.Verification` (one `lake build`), then our modules (`EXCHANGE_MODULES` in `workspace.py`, fixtures included). Both go through `scripts/resource_limited_run.py` while holding the workspace lock.

Environment overrides:
- `PXC_DOVETAIL_SOURCE`: the pinned checkout.
- `PXC_DOVETAIL_WORKSPACE`: the tree.
- `PXC_DOVETAIL_LAKE_SOURCE`: the `.lake` donor. Flag: `--lake-from`.

The step timings are written to `work/receipts/setup/last-setup.json`.

### Historical workspace timings

These measurements used an earlier workspace and its 10-test Lean suite, with a
2 GiB limiter and `LEAN_NUM_THREADS=1`. They are not benchmarks of the current
workspace or its expanded test suite.

| Step | Time |
|---|---|
| clone pinned commit (`--shared`) | 0.2 s |
| copy sibling `.lake` (8.5 GB, `cp -a`) | 38–45 s |
| `lake build dovetail-audit Dovetail.Protocol.Verification …`: everything replayed from the copy, nothing rebuilt | 10 s |
| build our modules from scratch (`Basic`, `DataAccess`, `Exec`, `Reference.Projection`, 3 fixtures) | 27–31 s |
| **`pxc setup-dovetail` from scratch** (clone, copy, sync, both builds) | **79 s** |
| `pxc setup-dovetail` on an already set-up tree (sync and two up-to-date builds) | 8 s |
| compile a catalog spec instance (`lake build <spec module>`) | 3–8 s (25 s for the first build after a sync) |
| seal (`scripts/specification.py`; closure of 29 local modules) | 17–25 s |
| compile the reference candidate | 2.5–8 s |
| `check-request --json --model-only` on the reference candidate (144 kernel-replayed declarations) | 22–35 s |
| `check-request` rejecting ModelSwap / Leaky | 12 s / 18 s |
| run the Exec entrypoint (`lake build` of its imports, then `lake env lean --run`) | 4.5–5 s (15 s when the imports must be built first) |
| full `tests/lean -m lean` suite | about 230 s (10 tests) |

## Resource rules (from `dovetail/AGENTS.md`)

- Every `lake`/`lean` command, including `specification.py` and `dovetail.py`, runs as `python3 scripts/resource_limited_run.py -- …` with the workspace as cwd. That means a systemd user scope with 2 GiB, no swap, 200 % CPU and `LEAN_NUM_THREADS=1`.
- A host that can give Lean more sets the limits in the environment (`src/pxc/lean/runner.py`). Each takes a positive integer or `all` (the whole machine); unset keeps the default above. The limiter creates a scope or reuses a compatible enclosing Dovetail scope. An invalid value raises `LimitError` before anything runs.

  | Variable | Limiter setting | `all` |
  |---|---|---|
  | `PXC_LEAN_MEMORY_MIB` | `--memory-mib` (scope `MemoryMax`) | physical RAM |
  | `PXC_LEAN_CPU_PERCENT` | `--cpu-percent` (scope `CPUQuota`) | 100 × cores |
  | `PXC_LEAN_THREADS` | `LEAN_NUM_THREADS` inside the scope (`env LEAN_NUM_THREADS=N` before the command) | number of cores |
- When the Python driver is already inside a Dovetail scope, its Lean commands share that process-tree budget. Keep the toolkit's memory and CPU ceilings consistent with the outer wrapper. A stricter nested request fails closed.
- If the scope cannot be created or its enclosing limits cannot be verified, the run fails closed.
- The toolkit never raises the budget on its own (only these variables do) and never retries without the limiter.
- One job at a time. Every toolkit call that runs Lean or writes sources holds an exclusive `fcntl` lock on `work/dovetail/.pxc-lean.lock`:
  - the lock is re-entrant within a thread;
  - other threads queue on an `RLock`, and other processes on the `flock`;
  - `materialize`, the package writes in `check_request`, and `sync_exchange` take the same lock, so no source changes while a build may read it.
- On timeout, the whole process group (limiter, systemd-run, lake, lean) gets SIGTERM, then SIGKILL after 15 s. Commands start with `start_new_session=True`.

## Toolkit (`pxc.lean.LeanToolkit(workspace=None, receipts_dir=None, clock=None)`)

The defaults are `work/dovetail`, `work/receipts` and `SystemClock`. Logs go to `<receipts>/logs/`, seal receipts to `<receipts>/seals/` and checks to `<receipts>/checks/<stamp>-<pkg12>/`, which holds `manifest.json`, `check-request.log` and `receipt.json`.

### `materialize(agent, area, files)`

- Uses the same allowlist as `FakeLeanToolkit`: `.lean` files strictly under `Dovetail/Exchange/<area>/<agent>/`, with no `..` and no absolute paths.
- Additionally refuses symlink escapes.
- Validates every path before writing anything, and writes atomically under the lock.

### `compile(module)`

- Runs **`lake build <module>`**, not `lake env lean <file>`, for two reasons:
  - Dependents (the candidate, `specification.py`, `check-request` and entrypoints) import the module's `.olean` in `.lake/build`. `scripts/specification.py checked_local_modules` requires exactly `.lake/build/lib/lean/<Module>.olean`.
  - A party's module may import its own helper modules, which `lake env lean` would not build.
- `ok` is false if the build fails or the output contains `declaration uses 'sorry'`, which matches the fake.
- `diagnostics` is Lake's output with upstream replay warnings and `LEAN_PATH` traces removed.

### `seal_spec(module, declaration, out_path)`

- Wraps `scripts/specification.py`.
- Refuses an existing `out_path`.
- Verifies that the file's sha256 equals the printed digest.
- `local_modules` lists the sealed closure.

### `check_request(package, package_sha256, seal, spec_source_sha256, timeout_s=3600)`

Before running Lean, the call checks all of the following:
- `digest(package) == package_sha256`;
- the seal file's sha256 equals `seal.sha256`;
- every package file is a `.lean` file under `Dovetail/Exchange/Candidates/<agent>/`;
- the manifest has a supported schema and Lean names;
- **the manifest module is one of the package files**, so a package cannot point at some other verified module in the tree;
- the entrypoint, if any, is one of the package files.

Then, under the lock, it:
- writes the package files and `manifest.json`;
- runs `scripts/dovetail.py check-request MANIFEST --specification SEAL --specification-sha256 H --json --model-only`;
- re-checks that the package files and the seal are unchanged.

The receipt has `ok = request_satisfied = True` only when the report has all of these:
- `status: verified`;
- `request_satisfied: true`;
- `specification_status: matched`;
- `proof_body_status: kernel-replayed`;
- `specification_sha256` equal to the seal digest;
- `specification` equal to the sealed declaration;
- module, bundle and certificate equal to the manifest.

The report is stored verbatim, including failures (`{"status": "failed", "error": …}`). A timeout or any precheck failure produces an `ok=False` receipt with `error` set.

### `run_entrypoint(entrypoint, stdin, timeout_s=600, env=None)`

- Builds the local `Dovetail.*` modules that the entrypoint imports, then runs `lake env lean --run <entrypoint>`, feeding `stdin`.
- `env` holds extra environment variables.
- Stdin carries private inputs and is never written to a log.

### `build_executable(package, package_sha256, timeout_s=3600)` and `run_executable(build, stdin, timeout_s=600, env=None)`

The executor runs agreed packages as native executables, built the way `lean2exec` builds `dovetail-auctions` (`src/pxc/lean/native.py`).

- **Project.** Each package gets its own Lake package in `work/exec/<workspace-path-sha256>/<package_sha256>/`, outside the workspace, so Dovetail's source fingerprint never sees it. Different checking workspaces never share mutable native projects. Its `lakefile.lean` requires the workspace as a path dependency and shares `work/dovetail/.lake/packages`. Its `lake-manifest.json` inherits the workspace's pins, and `PxcExec/Main.lean` is the package's entrypoint, byte for byte.
- **Build.** Under the workspace lock, the toolkit writes the package files, then runs `lake build pxc-exec` through the limiter. Mathlib and the Dovetail objects that `dovetail-audit` already compiled are reused. On a set-up workspace, the SATS reference takes about 40 s.
- **Audit.** The toolkit first checks that `PxcExec.Main` resolves on `LEAN_PATH` to this package's own `.olean`: a dependency's module with the same name would be audited instead (Duper ships a `Main`). Then `lake env dovetail-audit --code PxcExec.Main main` loads the compiled module as data and walks its IR from `main` (`Dovetail.Protocol.ExecutableAudit`, the walk behind lean2exec's `AuditGuarantees`). It fails on:
  - `@[extern]`, `implemented_by` or `unsafe` code outside the Lean core;
  - core-named modules not loaded from the toolchain;
  - reachable non-core code without compiled code.

  The build is `ok` only if the report is `verified`, its roots are `["main"]` and its axioms are within `propext`, `Classical.choice` and `Quot.sound`. The result records the binary's sha256 and its ELF architecture.
- **Reuse.** Successful builds have private HMAC-authenticated local records. The toolkit rechecks the exact package, source/dependency inventory, verifier, audit binary, configuration, architecture and binary digest before reusing one, including after an executor restart. Changed inputs cause a build and audit; unsupported external Lean paths disable caching. This is local evidence reuse, not a transferable certificate or an approval. See [CLI showcases](../../docs/CLI_SHOWCASES.md#what-makes-the-warm-path-faster).
- **Run.** `run_executable` checks the binary's sha256 again, then runs it through the limiter, feeding `stdin`. It does not take the workspace lock, so runs do not wait for checks. The SATS reference answers in about 0.2 s, against 4.5–15 s for `run_entrypoint`.
- The owner's acceptance cases (J3) still run through `run_entrypoint` in the client's gateway.

## Party areas and module names

Specs go in `Dovetail/Exchange/Requests/<client>/N<12hex>V<version>.lean` (module `Dovetail.Exchange.Requests.<client>.N…V<v>`). Candidates go in `Dovetail/Exchange/Candidates/<provider>/N<12hex>R<round>.lean`. Use `core.lean_api` (`spec_module`, `candidate_module`, `module_path`, `relative_dir`) for these names.

- **Lake.** Lake treats every `Dovetail.*` module as local to the `Dovetail` library through its root prefix, so these modules build without editing `Dovetail.lean`.
- **Fingerprint.** Dovetail's `check-request` fingerprints the root library, custom local Lean modules, manifests, verifier scripts and dependency configuration. Top-level `audits/`, `experiments/`, `lean2exec/` and `exchange/`, plus Lake caches, are excluded. Root certificates cannot import excluded modules; a directory alias exposing their Lean files is still fingerprinted. Generated request modules in the checking workspace remain inputs. A write to a fingerprinted input while a check runs makes it fail ("Source or dependency lock changed"), and the toolkit's lock prevents that for toolkit writes.
  - Coding agents that edit `mine/` natively bypass the lock. A check that collides with them fails closed and can be retried.
- **Seal invalidation.** A seal pins the source and `.olean` digests of the spec's whole local closure, which includes `Dovetail.Exchange.DataAccess(.Basic)`. **Changing those files invalidates existing seals**, as Dovetail intends: a changed foundation needs a new reviewed seal.
- **Shared names.** Agent ids become Lean name components. Ids that are Lean keywords (`def`, `end`, `open`, …) would break the generated `namespace` lines.

## `Dovetail.Exchange.DataAccess` API

`DataAccess/Basic.lean` is computable and uses Lean core only:
- `Row := List (String × String)`, `Dataset := List Row`, `Query := List String` (field names) and `Reply := List Row`;
- `Code := Dataset → Query → Reply`;
- `RowFilter` = `all | reject | eq field value | ne field value`, with `RowFilter.keep` and `RowFilter.parse op field value`. The parse fails closed: an unknown op becomes `reject`;
- `Params := {allowed : List String, filter : RowFilter := .all}`;
- `project fields row`;
- `visible p data := (data.filter p.filter.keep).map (project p.allowed)`, which is exactly what the subject may learn.

`DataAccess.lean` holds the specification. It imports `Protocol.Verification`, `Protocol.OpenRefinement` and `Properties.Privacy`, and has a closure of 29 local modules.

Generic definitions, for any `Interface` and any private input type:
- `view svc client D := (client.traced.run (svc D)).map Prod.snd`: the client's result **and** its complete ordered call/reply transcript.
- `OnlyLearns f svc := ∀ X (client : Program I X), PerfectPrivacy (view svc client) (fun D D' => f D = f D')`.
- `Delivers f svc := ∃ client : Program I K, ∀ D, (client.run (svc D)).map Prod.snd = PMF.pure (f D)`.
- `NonVacuous f := ∃ D D', f D ≠ f D'`.

Generic theorems:
- `learns_exactly`: `OnlyLearns ∧ Delivers` imply that two inputs are indistinguishable to every client iff `f` agrees on them.
- `onlyLearns_of_congr`, `traced_result` and `pure_injective`.

The fixed interface:
- `interface := ⟨Query, fun _ => Reply⟩`;
- `service code data`, a stateless service whose dataset is the parameter;
- `ask q`;
- `onlyLearns_of_factor f code g (h : ∀ D q, code D q = g (f D) q)`;
- `delivers_of_query f code q`;
- `not_onlyLearns_of_reply` (a concrete leak refutes `OnlyLearns`);
- `visible_nonVacuous p (h : p.filter ≠ .reject)`.

The fixed model:
- `arena : Arena 1`: one provider role whose private type is the dataset, whose view is the pending query and whose action is the reply. The environment is the subject choosing queries from the public log, and the arena is pipelined.
- `context` (no utilities) and `substrate`.
- `model code : Model 1`, which equals `⟨arena, context, profile code, substrate⟩`. `model_injective` holds.

The specification:
- **`specification (p : Params) : Verification.Specification 1`**, with these requirements:
  - `data-access/fixed-model`: `∃ code, M = model code`. This blocks model swaps, like `FixedInterfaceRequest`.
  - `data-access/only-learns-visible`: `∀ code, M = model code → OnlyLearns (visible p) (service code)`.
  - `data-access/delivers-visible`: the same with `Delivers`.
- **`certificate_of p code only delivers : Certificate ((specification p).bundle (model code))`**: how any candidate discharges the request.
- `guarantees` unpacks a satisfied request.

`Reference/Projection.lean`:
- `answer p : Code` keeps the filtered rows and, in each, the requested fields that are also allowed;
- `answer_factors`, `only_learns p`, `delivers p`;
- **`certificate p`**, generic in `p`, so one proof covers every instance.

`DataAccess/Policy.lean`, the provider owner's release ceiling:
- `Within f g := ∀ D D', g D = g D' → f D = f D'` (`f` reveals no more than `g`), with `within_refl`, `within_trans` and `within_of_factor`;
- `onlyLearns_of_within`, `not_within_of_witness` (a counterexample refutes `Within`) and `within_of_delivers` (a package that delivers `f` and respects `g` has `Within f g`, so a request above the ceiling can never be served);
- `RespectsCeiling g code := OnlyLearns g (service code)`, `respectsCeiling_of_onlyLearns`, `respectsCeiling_of_factor`, `RespectsCeiling.seq` (every later call, every dataset version) and `RespectsCeiling.normalized` (schema normalization).

`DataAccess/Policies/GroupMean.lean` is a reviewable ceiling: `groupMeans k deptField salaryField`, one row per department with at least `k` usable rows (non-empty department, all-digits salary), alphabetical, with `count` and `avg_<salaryField>` rounded half-up to 1,000. It is structurally recursive; `groupMeans_benchmark` is proved by `decide` on the 18-row benchmark dataset, and `allRows_not_within`, `smallerGroups_not_within` are witnesses of requests above the ceiling. A stricter-threshold lemma (`k' ≤ k → Within (groupMeans k) (groupMeans k')`) is not proved: it needs the injectivity of `Nat.repr`.

`DataAccess/Differential.lean`, differential privacy for agreements (standard axioms only):
- `LearnsPrivately ε δ adjacent svc`: for every client program, the law of its result and transcript is `(ε, δ)`-differentially private in the dataset (`Properties.DifferentialPrivacy` of `view svc client`), with `LearnsPrivately.mono`;
- `learnsPrivately_of_onlyLearns` (an exact guarantee is a `(0, 0)` guarantee for any adjacency the entitlement cannot see) and `not_learnsPrivately_of_reply` (a deterministic service whose reply differs on two adjacent datasets has no finite `ε`);
- `RandCode := Dataset → Query → PMF Reply` and `budgeted budget cost code`, a service that answers a query while the remaining budget covers its cost and refuses afterwards;
- **`learnsPrivately_budgeted`**: if every answer to `q` is `cost q`-private, the budgeted service is `budget`-private against every client, for any number of adaptive queries;
- `noisy ε c` (an integer plus two-sided geometric noise) and **`noisy_private`**: `Δ * ε`-private when adjacent inputs move the statistic by at most `Δ`;
- `Neighbours` (one row added or removed), `noisyCount ε keep : RandCode` and `learnsPrivately_noisyCount`.

It is a property and a proved mechanism, not yet a runnable package: `RandCode` is a law, the executor runs deterministic `Code` and draws no noise, and no gateway check uses `LearnsPrivately`.

`DataAccess/Exec.lean` is trusted IO glue:
- `serve (code : Code) : IO UInt32` reads `{"dataset": [{field: value}], "queries": [[field…]]}` from stdin and prints `{"answers": [[{field: value}…]…]}`.
- Non-string JSON values are read as their compact JSON text, and object keys are read in sorted order.

### Writing a data-access candidate (what the catalog reference does)

```lean
import <spec module>
import Dovetail.Exchange.DataAccess        -- plus your helpers
noncomputable section
namespace <candidate module>
def code : Dovetail.Exchange.DataAccess.Code := …            -- computable
def bundle : Dovetail.Verification.Bundle 1 :=
  Dovetail.Verification.Specification.bundle <spec module>.specification (Dovetail.Exchange.DataAccess.model code)
theorem certificate : Dovetail.Verification.Certificate bundle :=
  Dovetail.Exchange.DataAccess.certificate_of <spec module>.params code (only : OnlyLearns …) (delivers : Delivers …)
end <candidate module>
```

The entrypoint is `…R<round>Exec.lean`. It imports the candidate and `Dovetail.Exchange.DataAccess.Exec`, checks `example : C.bundle = spec.bundle (model C.code) := rfl`, and defines `def main : IO UInt32 := Dovetail.Exchange.DataAccess.Exec.serve C.code`.

## Catalog entries

| Entry | Params | Validated by |
|---|---|---|
| `data-access/projection` | `allowed_fields: [string]` | `test_projection_reference_verified_and_runs` |
| `data-access/row-filter` | `allowed_fields`, `filter_field`, `filter_op ∈ {eq, ne}`, `filter_value` | `test_row_filter_reference_verified_and_runs` |

Each entry has these parts:
- **Spec template.** A thin wrapper defining `params` from `@@param.*@@` literals and `specification := DataAccess.specification params` at `@@spec_path@@`.
- **Reference.** A wrapper at `@@candidate_path@@`. It defines `code := Reference.Projection.answer params`, `bundle` and `certificate := Reference.Projection.certificate params`.
- **Entrypoint.** `@@candidate_dir@@/@@neg@@R@@round@@Exec.lean`.
- **Manifest.** Schema `dovetail-verification-v1`.
- **IO.** `{"inputs": {"dataset": "provider", "queries": "client"}, "outputs": {"answers": "client"}}`.

`validated: true` means that the entry was rendered with the library renderer, and that the result was compiled, sealed, check-requested (`request_satisfied: true`) and run, with the output checked to contain only allowed fields.

## Tests

```sh
env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean                 # fast unit tests, no Lean
env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean -m lean -s      # real Lean, serial (minutes)
```

The slow tests use the party areas `Requests/pxctest_client` and `Candidates/pxctest_provider` with fixed negotiation ids, and they seal into temporary directories. They cover:
- the BinarySurvey smoke test (seal, check, wrong digest, substitution);
- the projection and row-filter reference instances (verified and run);
- Leaky, which is rejected: `sorryAx` in the axiom audit, plus a compile error for `sorry`;
- ModelSwap, which is rejected: "candidate requirements do not match the trusted specification";
- compile diagnostics.

The negative fixtures live in `Dovetail/Exchange/Fixtures/`, and nothing in production imports them. The tests re-home their text under a candidate module before checking them.

## Known limits

- **The entrypoint is outside `check-request`.** Dovetail verifies the manifest's bundle and certificate, not the IO glue.
  - The catalog entrypoint closes the gap by `rfl`: the code it runs is the certified model's code. That only holds if the entrypoint *is* that standard glue.
  - For live-authored packages, a gateway or a reviewer must check the entrypoint text. For data access, require it to equal the library's rendering for the same placement.
- **Only perfect privacy is executable.** The served model is a deterministic, stateless responder. `DataAccess/Differential.lean` states and proves differential privacy for a randomized, budgeted service, but there is no specification template, package or executor support for it yet.
- **What the subject learns includes the visible row count and order.** With a row filter, the subject learns how many rows match, but not how many rows exist.
- **Values are strings.** The executor glue turns other JSON values into their JSON text, and output objects come back with sorted keys.
- **No sandbox.** Building candidate Lean is not sandboxed: Lean metaprograms run with the caller's permissions. The limiter bounds memory and CPU, not file-system access.
- **Lock coverage.** The workspace lock covers only toolkit calls, so editors working directly in the tree can make a concurrent check fail. Such a check fails closed.
- **One shared tree.** For the demo, the shared `work/dovetail` holds every party's area. Seals and receipts are per-party files, under the receipts directory that the party passes in.
