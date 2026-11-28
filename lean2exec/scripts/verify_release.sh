#!/usr/bin/env bash
# Independent verification of a dovetail-auctions release.
#
# It uses only bash, git, sha256sum, ssh-keygen and coreutils (and, with --build,
# the Lean toolchain named in the release, through elan). It takes no code from the
# repository it checks: no Python, no Lake target, no verifier of the repository.
# With --build, Lake builds the signed commit (running that commit's lakefile) only
# after the commit has been authenticated; the C is then checked, compiled and
# linked by this script, without Lake.
# Obtain it from the release assets and authenticate it first (two commands, see
# docs/VERIFICATION.md):
#   ssh-keygen -Y verify -f ALLOWED_SIGNERS -I PRINCIPAL -n dovetail-auctions-release \
#     -s SHA256SUMS.sig < SHA256SUMS
#   sha256sum -c --strict SHA256SUMS
#
# Usage:
#   verify_release.sh RELEASE ALLOWED_SIGNERS PRINCIPAL ASSETS REPO [--checkout] [--build WORKDIR PACKAGES]
#
#   RELEASE          the release you expect (an older signed release is rejected)
#   ALLOWED_SIGNERS  your OpenSSH allowed_signers file, obtained independently,
#                    outside REPO
#   PRINCIPAL        the signer identity in that file
#   ASSETS           the directory with the downloaded release assets
#   REPO             a git clone of the repository that contains the release commit
#   --checkout       also check that REPO's working tree is exactly the signed
#                    commit (no changed, missing or extra file, ignored files aside)
#   --build WORKDIR PACKAGES
#                    also rebuild the executable from the signed commit and check
#                    that it is byte-identical. WORKDIR: a directory for the build
#                    (about 1 GB, on the same file system as PACKAGES); PACKAGES: a
#                    prebuilt dependency checkout (`lake exe cache get`, then
#                    <repository>/.lake/packages). Takes about 30 minutes; run it
#                    under a memory limiter on shared hosts.
#
# Checks, stopping at the first failure (exit 1; usage errors exit 2):
#   1. the signature of SHA256SUMS (ssh-keygen -Y verify, namespace
#      dovetail-auctions-release), on a private copy of the assets;
#   2. every asset against SHA256SUMS (sha256sum -c --strict);
#   3. the release name, and the binding of release-manifest.json to these files;
#   4. the executable in ASSETS, if present, against executable_sha256;
#   5. the signed commit, extracted with git archive: every file against
#      sources.sha256, in both directions, and the executable bits;
#   6. (--checkout) REPO's working tree against the same list;
#   7. (--build) the toolchain's githash; the prebuilt dependencies; a build from
#      source (kernel-checks the proofs, runs the repository's audit); leanchecker;
#      the sources again after the build; the generated C files; the toolchain
#      libraries; compiling the checked C with the signed command; linking; and the
#      executable's SHA-256. The rebuilt executable is left in WORKDIR.
set -euo pipefail
export LC_ALL=C
NAMESPACE=dovetail-auctions-release
REQUIRED=(release-info.txt sources.sha256 executable-files.txt dependencies.sha256 c-files.sha256
  toolchain-libs.sha256 compile-command.txt link-command.txt link-args.txt link-order.txt)

usage() { sed -n '16,33p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2; }
fail() { echo "RELEASE VERIFICATION FAILED at $STEP: $*" >&2; exit 1; }
step() { STEP=$1; echo "[$1] $2"; }
note() { echo "      $*"; }
STEP=usage

[ $# -ge 5 ] || usage
RELEASE=$1 SIGNERS=$2 PRINCIPAL=$3 ASSETS=$4 REPO=$5
shift 5
CHECKOUT=0 BUILD=0
while [ $# -gt 0 ]; do
  case $1 in
    --checkout) CHECKOUT=1; shift ;;
    --build) [ $# -ge 3 ] || usage; BUILD=1 WORKDIR=$2 PACKAGES=$3; shift 3 ;;
    *) usage ;;
  esac
done
for tool in git sha256sum ssh-keygen sort comm cut find cp mktemp tar; do
  command -v "$tool" >/dev/null || { echo "verify_release: $tool not found" >&2; exit 2; }
done
case $RELEASE in latest|''|.*|*/*|*..*) echo "verify_release: name one specific release" >&2; exit 2 ;; esac
if [ ! -f "$SIGNERS" ] || [ ! -d "$ASSETS" ] || [ ! -e "$REPO/.git" ]; then
  echo "verify_release: missing input" >&2
  exit 2
fi
REPO=$(cd "$REPO" && pwd -P)
case "$(realpath "$SIGNERS")" in "$REPO"/*)
  echo "verify_release: the allowed signers file is inside the repository; it is not an independent trust anchor" >&2
  exit 2 ;;
esac

if [ "$BUILD" = 1 ]; then
  mkdir -p "$WORKDIR"
  W=$(mktemp -d "$(cd "$WORKDIR" && pwd -P)/verify-release.XXXXXX")
else
  W=$(mktemp -d)
fi
chmod 700 "$W"
cleanup() { chmod -R u+w "$W" 2>/dev/null || true; rm -rf "$W"; }
trap cleanup EXIT
A=$W/assets
mkdir "$A"

# ------------------------------------------------------------------ 1
step 1 'signature of SHA256SUMS'
cp -- "$ASSETS/SHA256SUMS" "$ASSETS/SHA256SUMS.sig" "$A/" 2>/dev/null || fail "SHA256SUMS or SHA256SUMS.sig missing"
ssh-keygen -Y verify -f "$SIGNERS" -I "$PRINCIPAL" -n "$NAMESPACE" -s "$A/SHA256SUMS.sig" \
  < "$A/SHA256SUMS" > "$W/sig.out" 2>&1 || fail "$(cat "$W/sig.out")"
note "$(cat "$W/sig.out")"

# ------------------------------------------------------------------ 2
step 2 'assets against SHA256SUMS'
if grep -qvE '^[0-9a-f]{64}  [A-Za-z0-9._-]+$' "$A/SHA256SUMS"; then fail "SHA256SUMS has an unexpected line"; fi
while read -r _ name; do
  cp -- "$ASSETS/$name" "$A/$name" 2>/dev/null || fail "asset missing: $name"
done < "$A/SHA256SUMS"
for name in "${REQUIRED[@]}"; do
  grep -q "  $name\$" "$A/SHA256SUMS" || fail "SHA256SUMS does not list $name"
done
(cd "$A" && sha256sum -c --strict --quiet SHA256SUMS) || fail "an asset differs from SHA256SUMS"
note "$(wc -l < "$A/SHA256SUMS") assets as signed"

# ------------------------------------------------------------------ 3
step 3 'release name and manifest binding'
declare -A INFO
while read -r key value rest; do
  [ -n "$key" ] && [ -n "$value" ] && [ -z "$rest" ] && [ -z "${INFO[$key]+x}" ] || fail "release-info.txt: malformed line '$key $value $rest'"
  INFO[$key]=$value
done < "$A/release-info.txt"
field() {   # $1: key, $2: required pattern
  [[ ${INFO[$1]-} =~ $2 ]] || fail "release-info.txt: missing or invalid $1"
}
field release '^[A-Za-z0-9][A-Za-z0-9._-]*$'; field commit '^[0-9a-f]{40}$'
field toolchain '^[A-Za-z0-9._/:+-]+$'; field lean_githash '^[0-9a-f]{40}$'
field executable_sha256 '^[0-9a-f]{64}$'; field release_manifest_sha256 '^[0-9a-f]{64}$'
[ "${INFO[release]}" = "$RELEASE" ] || fail "the signed release is '${INFO[release]}', not the expected '$RELEASE'"
COMMIT=${INFO[commit]} TOOLCHAIN=${INFO[toolchain]} GITHASH=${INFO[lean_githash]} EXE_SHA=${INFO[executable_sha256]}
if [ -f "$A/release-manifest.json" ]; then
  [ "$(sha256sum < "$A/release-manifest.json" | cut -c1-64)" = "${INFO[release_manifest_sha256]}" ] \
    || fail "release-manifest.json is not the manifest these files were derived from"
  note "release-manifest.json matches release_manifest_sha256"
fi
note "release $RELEASE, commit $COMMIT"

# ------------------------------------------------------------------ 4
step 4 'executable'
if [ -f "$A/dovetail-auctions" ]; then
  [ "$(sha256sum < "$A/dovetail-auctions" | cut -c1-64)" = "$EXE_SHA" ] || fail "dovetail-auctions differs from executable_sha256"
  note "dovetail-auctions: $EXE_SHA"
else
  note "no executable among the assets"
fi

# ------------------------------------------------------------------ 5
listed() { cut -c67- "$A/sources.sha256" | sort; }
check_tree() {   # $1: directory; checks contents, file set and executable bits
  (cd "$1" && sha256sum -c --strict --quiet "$A/sources.sha256") > "$W/check.out" 2>&1 \
    || fail "files differ from sources.sha256:$(echo; grep -v ': OK$' "$W/check.out" | head -20)"
  (cd "$1" && find . -path ./.git -prune -o -path '*/.lake' -prune -o -type f -printf '%P\n' | sort) > "$W/found.txt"
  if ! listed | cmp -s - "$W/found.txt"; then
    fail "file set differs from sources.sha256:$(echo; listed | comm -3 - "$W/found.txt" \
      | sed 's/^\t/  not in the release: /; t; s/^/  missing: /' | head -20)"
  fi
  (cd "$1" && find . -path ./.git -prune -o -path '*/.lake' -prune -o -type f -perm /111 -printf '%P\n' | sort) > "$W/exec.txt"
  sort "$A/executable-files.txt" | cmp -s - "$W/exec.txt" || fail "executable bits differ from executable-files.txt"
}
step 5 'signed commit against sources.sha256'
git -C "$REPO" cat-file -e "$COMMIT^{commit}" 2>/dev/null || fail "commit $COMMIT is not in $REPO; run git fetch"
mkdir "$W/src"
git -C "$REPO" archive --format=tar "$COMMIT" | tar -x -C "$W/src"
check_tree "$W/src"
note "$(wc -l < "$A/sources.sha256") files as signed, in both directions"

# ------------------------------------------------------------------ 6
if [ "$CHECKOUT" = 1 ]; then
  step 6 'working tree of REPO against sources.sha256'
  (cd "$REPO" && git ls-files --cached --others --exclude-standard | sort -u) > "$W/worktree.txt"
  if ! listed | cmp -s - "$W/worktree.txt"; then
    fail "the working tree's file set differs from the release:$(echo; listed | comm -3 - "$W/worktree.txt" \
      | sed 's/^\t/  not in the release: /; t; s/^/  missing: /' | head -20)"
  fi
  (cd "$REPO" && sha256sum -c --strict --quiet "$A/sources.sha256") > "$W/check.out" 2>&1 \
    || fail "the working tree differs from the release:$(echo; grep -v ': OK$' "$W/check.out" | head -20)"
  note "the working tree is exactly release $RELEASE"
fi

if [ "$BUILD" = 0 ]; then
  echo "RELEASE VERIFIED: $RELEASE (signature, assets, sources$([ -f "$A/dovetail-auctions" ] && echo ', executable')$([ "$CHECKOUT" = 1 ] && echo ', working tree'))"
  exit 0
fi

# ------------------------------------------------------------------ 7
step 7 'rebuild from the signed commit'
ELAN=$(command -v elan || echo "$HOME/.elan/bin/elan")
[ -x "$ELAN" ] || fail "elan not found"
PREFIX=$(env -i HOME="$HOME" PATH=/usr/bin:/bin "$(dirname "$ELAN")/lean" "+$TOOLCHAIN" --print-prefix) || fail "cannot resolve $TOOLCHAIN"
[ "$(env -i PATH=/usr/bin:/bin "$PREFIX/bin/lean" --githash)" = "$GITHASH" ] || fail "$PREFIX/bin/lean --githash is not $GITHASH"
note "toolchain $PREFIX ($GITHASH)"
case "$W$PREFIX" in *[[:space:]]*) fail "WORKDIR and the toolchain path must not contain spaces" ;; esac
run() { env -i HOME="$HOME" PATH="$PREFIX/bin:/usr/bin:/bin" TMPDIR="$W/tmp" ${LEAN_NUM_THREADS:+LEAN_NUM_THREADS=$LEAN_NUM_THREADS} "$@"; }
mkdir "$W/tmp" "$W/src/.lake" "$W/src/.lake/packages"

# Prebuilt dependencies: outputs Lake never rewrites are hard links, the rest copies.
P=$(cd "$PACKAGES" && pwd -P)
D=$W/src/.lake/packages
immutable=( -path '*/.lake/build/*' '(' -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private'
            -o -name '*.ilean' -o -name '*.c' ')' )
(cd "$P" && find . -type d -print0) | (cd "$D" && xargs -0 mkdir -p)
(cd "$P" && find . -type f "${immutable[@]}" -print0 | xargs -0 -r cp --link --parents -t "$D") \
  || fail "cannot hard-link the prebuilt outputs (is WORKDIR on the same file system as PACKAGES?)"
(cd "$P" && find . -type f ! '(' "${immutable[@]}" ')' -print0 | xargs -0 -r cp -p --parents -t "$D")
(cd "$P" && find . -type l -print0 | xargs -0 -r cp -P --parents -t "$D")
(cd "$W/src" && sha256sum -c --strict --quiet "$A/dependencies.sha256") > "$W/check.out" 2>&1 \
  || fail "prebuilt dependencies differ:$(echo; grep -v ': OK$' "$W/check.out" | head -20)"
note "$(wc -l < "$A/dependencies.sha256") prebuilt artifacts as signed"

(cd "$W/src/lean2exec" && run lake build DovetailAuctions AuditGuarantees) > "$W/build.log" 2>&1 \
  || fail "lake build failed:$(echo; tail -30 "$W/build.log")"
grep -oE '(Guarantee audit|Theorem-to-code linkage|Core origin|Executable root files).*' "$W/build.log" | sed 's/^/      /' || true
mapfile -t MODULES < <(cut -c67- "$A/c-files.sha256" | grep -E '^(dovetail|dovetailAuctions)/' \
  | sed 's#^[^/]*/##; s#\.c$##; s#/#.#g')
(cd "$W/src/lean2exec" && run lake env leanchecker "${MODULES[@]}") > "$W/leanchecker.log" 2>&1 \
  || fail "leanchecker failed:$(echo; tail -20 "$W/leanchecker.log")"
note "built from source; leanchecker replayed ${#MODULES[@]} modules"
check_tree "$W/src"
(cd "$W/src" && sha256sum -c --strict --quiet "$A/dependencies.sha256") >/dev/null 2>&1 \
  || fail "prebuilt dependencies changed during the build"
note "sources and dependencies unchanged by the build"

S=$W/stage
while read -r _ path; do
  pkg=${path%%/*} rel=${path#*/}
  case $pkg in
    dovetail) from=$W/src/.lake/build/ir/$rel ;;
    dovetailAuctions) from=$W/src/lean2exec/.lake/build/ir/$rel ;;
    *) from=$D/$pkg/.lake/build/ir/$rel ;;
  esac
  mkdir -p "$S/$(dirname "$path")"
  cp -- "$from" "$S/$path" 2>/dev/null || fail "generated C file not found: $path"
done < "$A/c-files.sha256"
chmod -R a-w "$S"
(cd "$S" && sha256sum -c --strict --quiet "$A/c-files.sha256") > "$W/check.out" 2>&1 \
  || fail "generated C differs:$(echo; grep -v ': OK$' "$W/check.out" | head -20)"
note "$(wc -l < "$A/c-files.sha256") generated C files as signed"
(cd "$PREFIX" && sha256sum -c --strict --quiet "$A/toolchain-libs.sha256") > "$W/check.out" 2>&1 \
  || fail "toolchain libraries differ:$(echo; grep -v ': OK$' "$W/check.out" | head -20)"
note "$(wc -l < "$A/toolchain-libs.sha256") toolchain libraries as signed"

mapfile -t CC < "$A/compile-command.txt"
mapfile -t LC < "$A/link-command.txt"
[ "${CC[0]}" = '$LEAN_PREFIX/bin/clang' ] && [ "${LC[0]}" = '$LEAN_PREFIX/bin/clang' ] || fail "the signed commands do not use the toolchain's clang"
O=$W/obj
n=0 total=$(wc -l < "$A/link-order.txt")
while read -r path; do
  mkdir -p "$O/$(dirname "$path")"
  args=()
  for a in "${CC[@]}"; do
    case $a in '$SRC') args+=("$S/$path") ;; '$OUT') args+=("$O/$path.o") ;; *) args+=("${a//\$LEAN_PREFIX/$PREFIX}") ;; esac
  done
  run "${args[@]}" 2> "$W/cc.err" || fail "compiling $path failed:$(echo; tail -5 "$W/cc.err")"
  n=$((n + 1)); [ $((n % 500)) -eq 0 ] && note "compiled $n/$total"
done < "$A/link-order.txt"
{ while read -r path; do echo "$O/$path.o"; done < "$A/link-order.txt"
  while read -r a; do echo "${a//\$LEAN_PREFIX/$PREFIX}"; done < "$A/link-args.txt"; } > "$W/link.rsp"
args=()
for a in "${LC[@]}"; do
  case $a in '$OUT') args+=("$W/dovetail-auctions") ;; '@$RSP') args+=("@$W/link.rsp") ;; *) args+=("${a//\$LEAN_PREFIX/$PREFIX}") ;; esac
done
run "${args[@]}" > "$W/link.log" 2>&1 || fail "link failed:$(echo; tail -10 "$W/link.log")"
BUILT=$(sha256sum < "$W/dovetail-auctions" | cut -c1-64)
[ "$BUILT" = "$EXE_SHA" ] || fail "the rebuilt executable ($BUILT) differs from executable_sha256 ($EXE_SHA)"
cp -- "$W/dovetail-auctions" "$WORKDIR/dovetail-auctions"
echo "RELEASE VERIFIED: $RELEASE (signature, assets, sources$([ "$CHECKOUT" = 1 ] && echo ', working tree'), rebuilt executable)"
echo "  rebuilt executable: $(cd "$WORKDIR" && pwd -P)/dovetail-auctions"
echo "  sha256:             $BUILT"
