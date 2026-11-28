#!/usr/bin/env python3
"""Re-extract the native interpreter and check its universal correspondence proofs.

Run through scripts/resource_limited_run.py. Uses preinstalled, pinned Hax tools
and Lean packages; never downloads tools or reuses an old extraction directory.
"""
import argparse
import json
import os
from pathlib import Path
import shutil

from rust_machine import ROOT, TOOLCHAIN, digest, run

SUPPORT = ROOT / 'rust/verification'
LEAN = 'leanprover/lean4:v4.31.0'
# keep: Installed Linux x86_64 executable hashes (not compressed release-archive hashes).
BINARY_HASHES = {
    'hax': 'a6bb1b865cc0bd35da50e0b3f8842e8a3288b412379680ff16b3d74d2378f6ad',
    'charon': '60ac6a5c4bf9151f0d6db961009268b91ea445e3a5c93bdb8dbfe5b48da36ebc',
    'charon-driver': '1197ae18c6b5231ccd5bc2cfa91cb763c3bb69e83f2e4b8b310627488f0cb571',
    'aeneas': '88bc16127fd3f4ebbb72c9d0620d7b4c0c3b0810f8eebcc46c219ff7bba60727',
}


def check(tools, out):
    tools, out = tools.resolve(), out.resolve()
    hax = tools / 'cargo-hax'
    binaries = {'hax': hax,
        'charon': tools / 'cache/hax/tools/charon/nightly-2026.09.02/charon',
        'charon-driver': tools / 'cache/hax/tools/charon/nightly-2026.09.02/charon-driver',
        'aeneas': tools / 'cache/hax/tools/aeneas/nightly-2026.09.03-6852e64/aeneas'}
    for name, path in binaries.items():
        if not path.is_file() or digest(path) != BINARY_HASHES[name]:
            raise ValueError(f'Missing or checksum-mismatched pinned extractor: {path}')
    lock = json.loads((SUPPORT / 'lake-manifest.json').read_text())
    packages = tools / 'lean-packages'
    for package in lock['packages']:
        directory = packages / package['name']
        if run(['git', 'rev-parse', 'HEAD'], cwd=directory).strip() != package['rev']:
            raise ValueError(f'Wrong Lean dependency revision: {directory}')
        if run(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=directory).strip():
            raise ValueError(f'Modified Lean dependency: {directory}')
    out.mkdir(parents=True, exist_ok=False)
    inputs = [ROOT / 'rust/src/arithmetic.rs', ROOT / 'rust/src/runtime.rs',
              ROOT / 'rust/src/lib.rs', ROOT / 'rust/Cargo.toml', ROOT / 'rust/Cargo.lock',
              ROOT / 'Dovetail/Protocol/RustMachine.lean',
              ROOT / 'scripts/rust_machine.py', Path(__file__).resolve(), *sorted(SUPPORT.iterdir())]
    input_hashes = {str(p.relative_to(ROOT)): digest(p) for p in inputs if p.is_file()}
    env = dict(os.environ, XDG_CACHE_HOME=str(tools / 'cache'), ELAN_TOOLCHAIN=LEAN,
               RUSTUP_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS='1', UV_USE_IO_URING='0', CARGO_NET_OFFLINE='true')
    crate = out / 'source'
    (crate / 'src').mkdir(parents=True)
    for name in ('runtime.rs', 'arithmetic.rs'):
        shutil.copyfile(ROOT / 'rust/src' / name, crate / 'src' / name)
    (crate / 'src/lib.rs').write_text('pub mod runtime;\npub mod arithmetic;\n'
        'pub fn execute_one(code: &[runtime::Instruction], mut state: runtime::State, '
        'input: runtime::Input) -> runtime::State { runtime::step(code, &mut state, input); state }\n')
    # keep: Preserve exact dependency pins, with a library-only crate for selected extraction.
    cargo = (ROOT / 'rust/Cargo.toml').read_text().split('[[bin]]', 1)[0]
    (crate / 'Cargo.toml').write_text(cargo.replace('dovetail-machine', 'dovetail-runtime'))
    (crate / 'Cargo.lock').write_text((ROOT / 'rust/Cargo.lock').read_text().replace(
        'name = "dovetail-machine"', 'name = "dovetail-runtime"'))
    shutil.copyfile(SUPPORT / 'hax.toml', crate / 'hax.toml')
    print('Extracting the native interpreter, expression evaluator and arithmetic kernel', flush=True)
    run([hax, 'hax', 'into', 'lean',
         '--charon-args=--start-from dovetail_runtime::execute_one --sysroot default'],
        cwd=crate, env=env, log=out / 'extraction.log')
    project = crate / 'proofs/lean'
    (project / '.lake').mkdir(exist_ok=True)
    (project / '.lake/packages').symlink_to(packages, target_is_directory=True)
    shutil.copyfile(SUPPORT / 'lake-manifest.json', project / 'lake-manifest.json')
    shutil.copyfile(ROOT / 'Dovetail/Protocol/RustMachine.lean', project / 'RustMachine.lean')
    proofs = ('ArithmeticProof', 'ExpressionProof', 'ArgumentsProof', 'RuntimeProof')
    for name in (*proofs, 'RuntimeAudit'):
        shutil.copyfile(SUPPORT / (name + '.lean'), project / (name + '.lean'))
    with (project / 'lakefile.toml').open('a') as config:
        for name in ('RustMachine', *proofs):
            config.write(f'\n[[lean_lib]]\nname="{name}"\n')
        config.write('\n[[lean_exe]]\nname="runtime-audit"\nroot="RuntimeAudit"\n')
    print('Checking expressions, instruction steps and finite executions, then auditing the theorems', flush=True)
    run(['lake', 'build', 'RuntimeProof', 'runtime-audit'], cwd=project, env=env,
        log=out / 'proof.log', timeout=900)
    audit = json.loads(run(['lake', 'env', project / '.lake/build/bin/runtime-audit'],
                          cwd=project, env=env, log=out / 'audit.log'))
    if audit.get('status') != 'accepted':
        raise ValueError('Runtime correspondence axiom audit failed')
    if input_hashes != {name: digest(ROOT / name) for name in input_hashes}:
        raise ValueError('Source inputs changed during verification')
    report = {'status': 'proved', 'scope': 'native arithmetic, expressions, instruction steps and finite interpreter-call sequences for decoded code and representable states',
        'interpreter_correspondence': 'proved', 'runtime_correspondence': 'not-proved', 'audit': audit,
        'trust_boundary': ['Hax/Charon/Aeneas extraction and Rust primitive models',
                           'rustc/LLVM native compilation and concrete stack/allocation limits',
                           'JSON decoding, task initialization, scheduler and transport remain unproved',
                           'Same RustMachine source checked under Lean 4.31; no cross-version olean composition'],
        'rust': run(['rustc', '--version'], env=env).strip(), 'lean': LEAN,
        'inputs': input_hashes, 'tools': {name: digest(path) for name, path in binaries.items()},
        'artifacts': {str(p.relative_to(out)): digest(p) for p in sorted(out.rglob('*'))
                      if p.is_file() and (p.suffix in ('.lean', '.rs', '.llbc', '.log', '.toml', '.json', '.lock'))
                      and '.lake' not in p.parts and 'target' not in p.parts}}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'scope': report['scope'], 'evidence': str(out)}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tools', type=Path, default=ROOT.parent / '.rmverify/rust-tools')
    parser.add_argument('--out', type=Path, required=True, help='New evidence directory')
    args = parser.parse_args()
    check(args.tools, args.out)
