# lean2exec change log

One entry per commit on branch `x86-emanuele`: what changed, why, and how it was
validated. The plan is [`PLAN.md`](PLAN.md); the requirements are
[`writing-block.md`](writing-block.md).

## Plan and step 0 results

**What.** Added the requirements (`writing-block.md`), the plan (`PLAN.md`, revision
4) and this log. No code, no Lean change, nothing outside `lean2exec/` except the
regenerated `source-manifest.sha256`.

**Why.** It records the agreed design, the user's decisions (plan section 1a) and the
feasibility results (plan section 12a) before implementation starts.

**Validation (step 0, run locally under `scripts/resource_limited_run.py`, 2 GiB).**
- A separate Lake package in `lean2exec/` resolves against the root package and the
  shared dependency checkout, offline, without changing any dependency.
- All ten mechanisms compile and run in a throwaway probe (not committed).
- `auction-demo` builds in 20 min with a 1.33 GiB peak.
- Builds are byte-reproducible across absolute paths: same executable SHA-256 from a
  fresh `git archive` tree, identical generated C, identical dependency objects.
- A build from scratch takes about 16 min of awake time with a 1.26 GiB peak.
