#!/usr/bin/env python3
"""Build a self-contained static auction demo using the shared Rust interpreter.

No Lean proof is run. Install the pinned wasm32-unknown-unknown target first.
The output must be a new directory; existing sites are never removed implicitly.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from rust_machine import ROOT, TOOLCHAIN, compile_source


def build_site(out):
    out = out.resolve()
    if out.exists():
        raise ValueError(f'{out} already exists; build to a new directory before replacing a published site.')
    with tempfile.TemporaryDirectory(prefix='dovetail-auction-site-') as directory:
        scratch = Path(directory)
        native = scratch / 'native'
        report = compile_source(argparse.Namespace(command='build', source=ROOT / 'rust/examples/auction.rs',
            out=native, claims=None, timeout=300))
        if report['status'] != 'compiled':
            raise RuntimeError(report.get('reason', report['status']))
        env = dict(os.environ, DOVETAIL_AUCTION_OBJECT=str(native / 'object.json'))
        subprocess.run(['cargo', '+' + TOOLCHAIN, 'build', '--locked', '--offline', '--release',
            '--target', 'wasm32-unknown-unknown', '--manifest-path', str(ROOT / 'rust/wasm/Cargo.toml')],
            env=env, cwd=ROOT, check=True)
        site = scratch / 'site'
        site.mkdir()
        for name in ('index.html', 'style.css', 'auction.js'):
            shutil.copyfile(ROOT / 'rust/web' / name, site / name)
        shutil.copyfile(ROOT / 'rust/web/wasm-execution.js', site / 'execution.js')
        shutil.copyfile(ROOT / 'rust/wasm/target/wasm32-unknown-unknown/release/dovetail_auction_wasm.wasm', site / 'auction.wasm')
        for source, name in [(ROOT / 'rust/examples/auction.rs', 'auction.rs'),
                             (ROOT / 'rust/examples/auction-claims.json', 'claims.json'),
                             (native / 'object.json', 'object.json')]:
            shutil.copyfile(source, site / name)
        inputs = [ROOT / 'rust/examples/auction.rs', ROOT / 'rust/examples/auction-claims.json',
                  ROOT / 'rust/src/runtime.rs', ROOT / 'rust/src/arithmetic.rs',
                  ROOT / 'rust/wasm/src/lib.rs', ROOT / 'rust/wasm/Cargo.toml',
                  ROOT / 'rust/wasm/Cargo.lock', ROOT / 'scripts/build_auction_site.py',
                  *(ROOT / 'rust/web' / name for name in
                    ('index.html', 'style.css', 'auction.js', 'wasm-execution.js'))]
        manifest = {'backend': 'wasm32-unknown-unknown', 'rust_toolchain': TOOLCHAIN,
            'proof_scope': 'Existing compiled auction model claims; Wasm compilation and FIFO adapter are not proved.',
            'source_inputs': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
            'files': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(site.iterdir())}}
        (site / 'build.json').write_text(json.dumps(manifest, indent=2) + '\n')
        shutil.copytree(site, out)
    print(f'Static auction site: {out}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    try:
        build_site(args.out)
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + '\n')
