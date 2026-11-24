# Use Dovetail from another Lake project

This example pins the Dovetail commit whose full hosted validation is recorded
in [VALIDATION.md](../../VALIDATION.md). It builds the existing
[quota service tutorial](../../docs/examples/Quota.lean) as a separate consumer
package, importing only `Dovetail.Protocol.Language`. The tutorial proves an exact
client result and quota conservation for every terminating client, including
randomized clients. The consumer does not import every protocol example.

With elan installed, run from the Dovetail checkout:

```sh
mkdir ../dovetail-consumer-example
cp examples/consumer/lakefile.toml examples/consumer/lean-toolchain ../dovetail-consumer-example/
cp docs/examples/Quota.lean ../dovetail-consumer-example/Consumer.lean
cd ../dovetail-consumer-example
lake update
lake exe cache get
lake build
```

The dependency commit is immutable. The first `lake update` resolves the new
consumer's manifest; retain that generated `lake-manifest.json` in your own
project. Later upgrades should deliberately change the Dovetail revision and
toolchain together and rerun your consumer proofs. While Dovetail is private,
fetching it requires repository access. Its API is experimental.

On the shared Linux development host, use the checked-in limiter for the entire
setup/build from the repository root:

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 python3 scripts/check_downstream.py --check-only --out /tmp/dovetail-consumer-example
```

For contributors, `--local` checks the current checkout instead of the published
pin. Fetch its pinned Lake dependencies first. This mode uses local dependency
overrides and existing package caches; it checks downstream compilation, not
remote authentication or the availability of downloaded artifacts:

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 python3 scripts/check_downstream.py --local --check-only --out /tmp/dovetail-consumer-candidate
```

The output directory must be new and outside the source checkout. It keeps the
consumer source, Lake configuration and lockfile for inspection. The tutorial
source is copied from its single maintained location rather than duplicated here.
`--check-only` builds the imported library first, then compiles the consumer with
Lean directly so Lake's build planner does not compete for the 2 GiB budget.
CI uses the ordinary `lake build` path on its hosted runner.

Useful starting imports are `Dovetail.Protocol.Language` for typed services and
`Dovetail.Properties.Trace` for trace properties. Use the
[module index](../../docs/reference/MODULE_INDEX.md) to select other dependencies.
`import Dovetail` remains the complete production umbrella used by the audit;
every production module must still be included there.
