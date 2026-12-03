#!/usr/bin/env python3
"""Authenticate a signed dovetail-auctions release manifest.

Checks, in this order, and stops at the first failure:
1. The trust anchor is the user's: an OpenSSH `allowed_signers` file outside this
   repository. A key stored in the repository is never accepted, because the
   repository is what an attacker may have changed. Obtain the file, or the key's
   fingerprint, through an independent channel (see docs/VERIFICATION.md, planned).
2. Retrieval, either
   - online: `curl` downloads BASE/RELEASE/release-manifest.json and its `.sig`
     (default BASE: the GitHub release assets of the repository). The URL names one
     release, never "latest". HTTPS is required (plain HTTP is accepted only for a
     loopback address, which the tests use); HTTPS alone is not trusted: the
     signature check below is what authenticates the manifest; or
   - offline: the user supplies both files.
3. The signature: `ssh-keygen -Y verify` with the user's allowed_signers, the
   expected signer identity (principal) and the namespace `dovetail-auctions-release`.
   The manifest bytes are read once into memory; the same bytes are verified,
   parsed and written to --out, so a file swapped after the check is never used.
4. The content: valid JSON without duplicate keys, `schema_version` 1, and `release`
   equal to the release the user asked for (an older, validly signed manifest is
   rejected: no rollback).

On success, writes the authenticated manifest to --out (which must not exist) and
exits 0. Exit 1: rejected (signature, release, schema). Exit 2: usage error, input
file missing, or retrieval failure.

Usage:
    authenticate_manifest.py --release NAME --allowed-signers FILE --principal ID \\
        (--offline MANIFEST SIGNATURE | --online [--base-url URL]) --out FILE

Tools: OpenSSH ssh-keygen 8.2 or later (for -Y), curl (online mode only).
"""
import argparse
import ipaddress
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import urlparse

NAMESPACE = 'dovetail-auctions-release'
SCHEMA_VERSION = 1
DEFAULT_BASE_URL = 'https://github.com/idai-institute/dovetail/releases/download'
MANIFEST_NAME = 'release-manifest.json'
MAX_BYTES = 64 * 1024 * 1024
RELEASE_NAME = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$')
REPOSITORY = Path(__file__).resolve().parents[2]


class Rejected(Exception):
    """The manifest is not authentic or not the expected one (exit 1)."""


class InputError(Exception):
    """A usage, file or retrieval problem (exit 2)."""


def valid_release(name):
    return bool(RELEASE_NAME.match(name)) and name != 'latest' and '..' not in name


def check_anchor(path):
    real = Path(path).resolve()
    if not real.is_file():
        raise InputError(f'allowed signers file not found: {path}')
    if real == REPOSITORY or REPOSITORY in real.parents:
        raise InputError(f'the allowed signers file is inside the repository ({real}); a key stored in the '
                         'repository is not an independent trust anchor: keep it outside')


def read_limited(path, what):
    try:
        with open(path, 'rb') as f:
            data = f.read(MAX_BYTES + 1)
    except OSError as e:
        raise InputError(f'cannot read the {what}: {e}') from e
    if len(data) > MAX_BYTES:
        raise InputError(f'the {what} is larger than {MAX_BYTES} bytes')
    return data


def check_url(base):
    url = urlparse(base)
    if url.scheme == 'https' and url.hostname:
        return
    if url.scheme == 'http' and url.hostname:
        try:
            loopback = url.hostname == 'localhost' or ipaddress.ip_address(url.hostname).is_loopback
        except ValueError:
            loopback = False
        if loopback:
            return
    raise InputError(f'the base URL must use https:// (http:// only on a loopback address): {base}')


def fetch(base, release, tmp):
    check_url(base)
    url = f'{base.rstrip("/")}/{release}/{MANIFEST_NAME}'
    out = []
    for suffix in ('', '.sig'):
        target = Path(tmp) / f'download{suffix or ".json"}'
        result = subprocess.run(
            ['curl', '--fail', '--silent', '--show-error', '--location', '--proto', '=https,http',
             '--proto-redir', '=https', '--max-time', '120', '--max-filesize', str(MAX_BYTES),
             '--output', str(target), url + suffix],
            capture_output=True, text=True, stdin=subprocess.DEVNULL)
        if result.returncode != 0:
            raise InputError(f'online retrieval failed for {url + suffix}: {result.stderr.strip()} '
                             f'(curl exit {result.returncode}); to verify without network, use --offline '
                             'with previously downloaded files')
        out.append(read_limited(target, 'downloaded file'))
    return out[0], out[1], url


def verify_signature(manifest, signature, allowed_signers, principal, tmp):
    if not signature.strip():
        raise Rejected('the signature is empty: unsigned manifests are never accepted')
    sig_path = Path(tmp) / 'manifest.sig'
    sig_path.write_bytes(signature)
    result = subprocess.run(
        ['ssh-keygen', '-Y', 'verify', '-f', str(allowed_signers), '-I', principal, '-n', NAMESPACE,
         '-s', str(sig_path)],
        input=manifest, capture_output=True)
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).decode(errors='replace').strip()
        raise Rejected(f'signature verification failed (ssh-keygen -Y verify, principal {principal!r}, '
                       f'namespace {NAMESPACE!r}): {detail}')
    return result.stdout.decode(errors='replace').strip()


def no_duplicates(pairs):
    keys = [k for k, _ in pairs]
    duplicated = sorted({k for k in keys if keys.count(k) > 1})
    if duplicated:
        raise Rejected(f'the manifest has duplicate JSON keys: {duplicated}')
    return dict(pairs)


def check_content(manifest, release):
    try:
        data = json.loads(manifest.decode('utf-8'), object_pairs_hook=no_duplicates)
    except (UnicodeDecodeError, json.JSONDecodeError) as e:
        raise Rejected(f'the signed manifest is not valid JSON: {e}') from e
    if not isinstance(data, dict):
        raise Rejected('the signed manifest is not a JSON object')
    if data.get('schema_version') != SCHEMA_VERSION:
        raise Rejected(f'unsupported schema_version {data.get("schema_version")!r} (expected {SCHEMA_VERSION})')
    if data.get('release') != release:
        raise Rejected(f'the signed manifest is for release {data.get("release")!r}, not the expected {release!r} '
                       '(an older or different release cannot be substituted)')
    return data


def authenticate(args):
    if not valid_release(args.release):
        raise InputError(f'invalid release name {args.release!r}: name one specific release '
                         '(letters, digits, ".", "_", "-"; not "latest")')
    check_anchor(args.allowed_signers)
    out = Path(args.out)
    if out.exists():
        raise InputError(f'--out already exists: {out}')
    with tempfile.TemporaryDirectory(prefix='dovetail-auth-') as tmp:
        os.chmod(tmp, 0o700)
        if args.offline:
            manifest = read_limited(args.offline[0], 'manifest')
            signature = read_limited(args.offline[1], 'signature')
            source = f'offline files {args.offline[0]}, {args.offline[1]}'
        else:
            manifest, signature, source = fetch(args.base_url, args.release, tmp)
        signer = verify_signature(manifest, signature, args.allowed_signers, args.principal, tmp)
    data = check_content(manifest, args.release)
    with open(out, 'xb') as f:
        f.write(manifest)
    return data, signer, source


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--release', required=True, help='the release you expect, e.g. v0.1.0')
    parser.add_argument('--allowed-signers', required=True, help='OpenSSH allowed_signers file (outside the repository)')
    parser.add_argument('--principal', required=True, help='the signer identity in the allowed_signers file')
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--offline', nargs=2, metavar=('MANIFEST', 'SIGNATURE'))
    mode.add_argument('--online', action='store_true')
    parser.add_argument('--base-url', default=DEFAULT_BASE_URL, help=f'online mode (default {DEFAULT_BASE_URL})')
    parser.add_argument('--out', required=True, help='where to write the authenticated manifest (must not exist)')
    args = parser.parse_args()
    try:
        data, signer, source = authenticate(args)
    except InputError as e:
        print(f'authenticate_manifest: error: {e}', file=sys.stderr)
        sys.exit(2)
    except Rejected as e:
        print(f'authenticate_manifest: REJECTED: {e}', file=sys.stderr)
        sys.exit(1)
    print(f'authenticated: release {data["release"]}, commit {data.get("dovetail_commit", "?")}, '
          f'from {source}; {signer}')


if __name__ == '__main__':
    main()
