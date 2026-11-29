#!/usr/bin/env bash
# Determinism check: a second, fresh build at another path must give a
# byte-identical artifact manifest (same C files, commands, toolchain inputs,
# dependency artifacts and executable).
#
# Usage (from the repository root; this builds Lean, so on shared hosts run it
# under the resource limiter):
#   python3 scripts/resource_limited_run.py -- lean2exec/tests/determinism.sh WORKDIR
#
# - WORKDIR must be on a disk with about 10 GB free (not tmpfs: the copy of the
#   prebuilt dependencies is about 8 GB). A new directory is created inside it
#   and removed at the end.
# - The reference is the current build in this checkout: run `lake build` in
#   lean2exec/ first.
# - The fresh tree is `git archive HEAD` plus the working-tree copies of
#   lean2exec/scripts and lean2exec/tests, with a copy of the prebuilt dependency
#   packages from which every compiled object (*.c.o.export) is deleted. Dovetail
#   and lean2exec are rebuilt from source and every object is recompiled.
# Takes about 20 minutes of awake time.
set -euo pipefail

if [ $# -ne 1 ] || [ ! -d "$1" ]; then
  echo "usage: $0 WORKDIR" >&2
  exit 2
fi
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=$(mktemp -d "$(cd "$1" && pwd)/dovetail-determinism.XXXXXX")
chmod 700 "$WORK"
trap 'rm -rf "$WORK"' EXIT
export TMPDIR="$WORK/tmp"
mkdir "$TMPDIR"

echo "== reference manifest ($ROOT)"
python3 "$ROOT/lean2exec/scripts/c_manifest.py" --out "$WORK/reference.json"

echo "== fresh tree ($WORK/dovetail)"
mkdir "$WORK/dovetail"
git -C "$ROOT" archive HEAD | tar -x -C "$WORK/dovetail"
rm -rf "$WORK/dovetail/lean2exec/scripts" "$WORK/dovetail/lean2exec/tests"
cp -a "$ROOT/lean2exec/scripts" "$ROOT/lean2exec/tests" "$WORK/dovetail/lean2exec/"
mkdir "$WORK/dovetail/.lake"
cp -a "$ROOT/.lake/packages" "$WORK/dovetail/.lake/packages"
find "$WORK/dovetail/.lake/packages" -name '*.c.o.export*' -delete
echo "objects left in the dependency copy: $(find "$WORK/dovetail/.lake/packages" -name '*.o.export' | wc -l)"

echo "== fresh build"
start=$(date +%s)
status=0
(cd "$WORK/dovetail/lean2exec" && lake build > "$WORK/build.log" 2>&1) || status=$?
grep -E '^error|Whole program|Build completed|build failed' "$WORK/build.log" || true
if [ "$status" -ne 0 ]; then
  echo "fresh build failed (exit $status); last lines:"; tail -20 "$WORK/build.log"; exit 1
fi
echo "build took $(( $(date +%s) - start )) s"

echo "== fresh manifest"
python3 "$WORK/dovetail/lean2exec/scripts/c_manifest.py" --out "$WORK/fresh.json"

# keep: Under a cgroup-v2 memory limit (the resource limiter), report out-of-memory
# kills. memory.peak is not meaningful here: the 8 GB copy fills it with
# reclaimable page cache.
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup 2>/dev/null || true)
if [ -r "$cg/memory.events" ]; then
  echo "cgroup out-of-memory kills: $(awk '/^oom_kill /{print $2}' "$cg/memory.events")"
fi

if cmp -s "$WORK/reference.json" "$WORK/fresh.json"; then
  echo "DETERMINISTIC: the two manifests are byte-identical"
  echo "manifest sha256: $(sha256sum < "$WORK/fresh.json" | cut -c1-64)"
else
  echo "NOT DETERMINISTIC: the manifests differ:"
  diff "$WORK/reference.json" "$WORK/fresh.json" | head -40
  exit 1
fi
