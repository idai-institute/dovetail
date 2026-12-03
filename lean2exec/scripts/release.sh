#!/usr/bin/env bash
# Maintainer: produce and sign the release files of dovetail-auctions.
#
# Usage (from anywhere; runs Lean, so on shared hosts run it under the resource
# limiter):
#   lean2exec/scripts/release.sh RELEASE SIGNING_KEY ALLOWED_SIGNERS PRINCIPAL OUTDIR [--allow-unreleased]
#
# - RELEASE: the release name, equal to `name` in DovetailAuctions/Release.lean
#   in the checked-out commit (e.g. v0.1.0).
# - SIGNING_KEY: the maintainer's private OpenSSH key, outside the repository
#   (it is never read by anything but ssh-keygen, and never copied).
# - ALLOWED_SIGNERS and PRINCIPAL: the published trust anchor, used to check the
#   signature just made, exactly as users will.
# - OUTDIR/RELEASE/ (must not exist) receives:
#     release-manifest.json      (scripts/release_manifest.py)
#     release-manifest.json.sig  (ssh-keygen -Y sign -n dovetail-auctions-release)
#     dovetail-auctions          (the executable the manifest describes)
#     release-info.txt, sources.sha256, executable-files.txt, dependencies.sha256,
#     c-files.sha256, toolchain-libs.sha256, compile-command.txt, link-command.txt,
#     link-args.txt, link-order.txt
#                                (the manifest as plain text, for the independent
#                                 workflow; scripts/verification_files.py)
#     verify_release.sh          (the independent verifier, docs/VERIFICATION.md)
#     SHA256SUMS                 (sha256sum of every file above)
#     SHA256SUMS.sig             (ssh-keygen -Y sign -n dovetail-auctions-release)
#   The release is then checked with verify_release.sh, as users will check it.
#
# Nothing is uploaded: the script prints the upload command for the maintainer to
# run. There is no signing service and no key in the repository.
set -euo pipefail

if [ $# -lt 5 ] || [ $# -gt 6 ] || { [ $# -eq 6 ] && [ "$6" != --allow-unreleased ]; }; then
  sed -n '2,31p' "$0" >&2
  exit 2
fi
RELEASE=$1 KEY=$2 SIGNERS=$3 PRINCIPAL=$4 OUTDIR=$5
EXTRA=()
[ $# -eq 6 ] && EXTRA=(--allow-unreleased)
SCRIPTS=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$SCRIPTS/../.." && pwd)
NAMESPACE=dovetail-auctions-release

inside_repo() { case "$(realpath "$1")/" in "$ROOT"/*) return 0 ;; *) return 1 ;; esac; }
[ -f "$KEY" ] || { echo "release: signing key not found: $KEY" >&2; exit 2; }
if inside_repo "$KEY"; then
  echo "release: the signing key must not be inside the repository: $KEY" >&2
  exit 2
fi
DEST="$OUTDIR/$RELEASE"
[ -e "$DEST" ] && { echo "release: $DEST already exists" >&2; exit 2; }
mkdir -p "$OUTDIR"
WORK=$(mktemp -d "$OUTDIR/.release.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

echo "== release manifest"
python3 "$SCRIPTS/release_manifest.py" --release "$RELEASE" --out "$WORK/release-manifest.json" "${EXTRA[@]}"

echo "== sign"
ssh-keygen -Y sign -f "$KEY" -n "$NAMESPACE" "$WORK/release-manifest.json"

echo "== check the signature as users will"
python3 "$SCRIPTS/authenticate_manifest.py" --release "$RELEASE" --allowed-signers "$SIGNERS" \
  --principal "$PRINCIPAL" --offline "$WORK/release-manifest.json" "$WORK/release-manifest.json.sig" \
  --out "$WORK/authenticated.json"
cmp "$WORK/release-manifest.json" "$WORK/authenticated.json"
rm "$WORK/authenticated.json"

echo "== executable"
cp "$ROOT/lean2exec/.lake/build/bin/dovetail-auctions" "$WORK/dovetail-auctions"
python3 - "$WORK" <<'EOF'
import hashlib, json, sys
work = sys.argv[1]
expected = json.load(open(f'{work}/release-manifest.json'))['executable_sha256']
actual = hashlib.sha256(open(f'{work}/dovetail-auctions', 'rb').read()).hexdigest()
if actual != expected:
    sys.exit(f'release: the copied executable ({actual}) is not the one in the manifest ({expected})')
print(f'executable sha256 {actual}')
EOF

echo "== verification files"
python3 -I "$SCRIPTS/verification_files.py" "$WORK/release-manifest.json" "$WORK"
cp "$SCRIPTS/verify_release.sh" "$WORK/verify_release.sh"
chmod 755 "$WORK/verify_release.sh"

echo "== SHA256SUMS"
# keep: find explicitly excludes both checksum files from the input list.
# shellcheck disable=SC2094
(cd "$WORK" && find . -maxdepth 1 -type f ! -name SHA256SUMS ! -name SHA256SUMS.sig -printf '%f\0' |
  LC_ALL=C sort -z | xargs -0 sha256sum -- > SHA256SUMS)
ssh-keygen -Y sign -f "$KEY" -n "$NAMESPACE" "$WORK/SHA256SUMS"

echo "== check the release as users will (verify_release.sh)"
bash "$WORK/verify_release.sh" "$RELEASE" "$SIGNERS" "$PRINCIPAL" "$WORK" "$ROOT" --checkout

mv "$WORK" "$DEST"
trap - EXIT
echo "== done: $DEST"
ls -l "$DEST"
cat <<EOF

To publish (not run by this script), from a checkout of the release commit:
  git tag -s $RELEASE && git push origin $RELEASE
  gh release create $RELEASE $DEST/*
Publish the signing key's fingerprint, the allowed_signers line and the verification
commands (docs/RELEASING.md) on the website and in the release notes, outside the
repository.
EOF
