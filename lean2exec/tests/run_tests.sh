#!/usr/bin/env bash
# The lean2exec test suite.
#
# Usage, from the repository root (this runs Lean, so on shared hosts use the
# resource limiter, as for every build):
#   python3 scripts/resource_limited_run.py -- lean2exec/tests/run_tests.sh [--full]
#
# Default (about a minute on a built tree): `lake build`, then every test that needs no further
# Lean build:
# - the audit's negative tests;
# - the verifier, release manifest, verified build and independent verifier tests,
#   with their cases that fail before any build;
# - the user guide examples;
# - the web interfaces: webapp/, webapp/single-machine/ and webapp/lan-cloudflare/.
#
# --full (about 3 hours; needs a clean working tree): also the tests that build or
# sign a real release:
# - the verifier and the release manifest on the real build;
# - the tamper suite (tests/test_tamper.py, about 70 minutes);
# - the dry run of a release from start to finish (tests/test_dry_run.py, about 90
#   minutes).
#
# Not included, because it copies the 8 GB dependency cache: the determinism check
# (tests/determinism.sh WORKDIR, about 20 minutes).
#
# The tamper cases of PLAN.md section 10, and where they are tested
# (fast: no build; full: --full):
#   1  clean commit, signed manifest: executable in dist/   test_dry_run (also test_build_verified --full)
#   2  changed mechanism implementation                     test_build_verified, test_verify_release (fast)
#   3  changed theorem or proof file                        test_build_verified, test_verify_release (fast)
#   4  changed generated C, in the cache                    test_tamper b; in the staging copy: test_verify_artifacts
#   5  changed build script or verifier                     test_build_verified (signed sources); test_verify_release
#                                                           (--checkout of a tampered clone, with the published script)
#   6  wrong toolchain: edited lean-toolchain, fake lean/elan on PATH, wrong githash
#                                                           test_build_verified, test_verify_release (fast)
#   7  changed lake-manifest.json                           test_build_verified, test_verify_release (fast)
#   8  wrong reference hash, re-signed                      test_tamper c (executable); test_build_verified --full
#                                                           (dependency); test_verify_artifacts (C)
#   9  invalid signature, untrusted key, wrong namespace, older release
#                                                           test_release_manifest, test_build_verified,
#                                                           test_verify_release (fast); test_dry_run (rollback)
#   10 missing or extra source or C file                    sources: test_build_verified, test_verify_release (fast);
#                                                           C: test_tamper b, test_verify_artifacts
#   11 network unavailable                                  test_release_manifest, test_build_verified (fast);
#                                                           offline: test_tamper (all builds are offline)
#   12 failure after a successful build: dist/ emptied     every failing case checks it; test_build_verified --full
#   13 forged .olean: in the cache / in the working tree    test_tamper a / test_dry_run (ignored)
#   14 golden outputs of all ten mechanisms                 test_user_guide; on the released executable: test_dry_run
set -euo pipefail
FULL=0
case ${1-} in --full) FULL=1 ;; '') ;; *) sed -n '2,24p' "$0" >&2; exit 2 ;; esac
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1

run() {
  echo "== $*"
  local t=$SECONDS log
  log=$(mktemp)
  if "$@" > "$log" 2>&1; then
    tail -1 "$log"; rm -f "$log"
  else
    tail -40 "$log"; echo "TEST FAILED: $* (full log: $log)"; exit 1
  fi
  echo "   ($((SECONDS - t)) s)"
}
run lake build
run python3 ../scripts/lean_run.py tests/AuditRegressions.lean
run python3 tests/test_closure.py
run python3 tests/test_c_manifest.py
run python3 tests/test_verify_artifacts.py
run python3 tests/test_release_manifest.py
run python3 tests/test_build_verified.py
run python3 tests/test_verify_release.py
run python3 tests/test_user_guide.py
run python3 tests/test_webapp.py
run python3 tests/test_webapp_single_machine.py
run python3 tests/test_webapp_cloudflare.py
if [ "$FULL" = 1 ]; then
  run python3 tests/test_verify_artifacts.py --real
  run python3 tests/test_release_manifest.py --real
  run python3 tests/test_tamper.py
  run python3 tests/test_dry_run.py
fi
echo "ALL TESTS PASSED$([ "$FULL" = 1 ] && echo ' (full)')"
