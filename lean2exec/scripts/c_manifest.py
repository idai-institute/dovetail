#!/usr/bin/env python3
"""Deterministic artifact manifest of the dovetail-auctions executable.

Describes, for an existing build, everything that went into the binary:
- the Lean toolchain (`lean --githash`) and the build configuration files;
- `c_files`: every generated C file compiled into the executable, with its SHA-256,
  and `c_aggregate_sha256` over them;
- `compile_command` and `link_command`: the exact commands Lake ran, with machine
  paths replaced by placeholders, and `link_order`;
- `toolchain_libs`: every toolchain file the linker read, found by relinking with
  `-Wl,--trace` (the relinked binary must equal the built one);
- `dependency_artifacts`: the `.olean` files of the prebuilt dependencies
  (Mathlib and the others) in the import closure;
- `executable_sha256`.

Which modules belong to the executable is computed by `scripts/closure.lean`
(Lean's own module headers) and must agree exactly with the objects Lake linked;
any difference is an error. The output contains no absolute paths, timestamps or
machine names, so two builds of the same sources give byte-identical manifests.

Usage (from anywhere; runs Lean, so use the resource limiter on shared hosts):
    python3 lean2exec/scripts/c_manifest.py [--out FILE] [--closure FILE] [--stage DIR]
--closure reuses a saved output of closure.lean instead of running it.
--stage copies every C file to DIR/<path in c_files> (DIR must not exist), so that
`sha256sum` run inside DIR prints the manifest's paths.
"""
import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

TOOL_VERSION = 'c_manifest 1'
PACKAGE = Path(__file__).resolve().parents[1]          # lean2exec/
ROOT = PACKAGE.parent                                   # repository root
EXE = 'dovetail-auctions'
ROOT_MODULE = 'Main'
BIN = PACKAGE / '.lake/build/bin'
CONFIG_FILES = ['lean-toolchain', 'lake-manifest.json', 'lakefile.lean',
                'lean2exec/lean-toolchain', 'lean2exec/lake-manifest.json',
                'lean2exec/lakefile.lean']
OBJ_SUFFIX = '.o.export'


class ManifestError(Exception):
    pass


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def lean_prefix():
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=PACKAGE, text=True).strip()
    return Path(prefix).resolve()


def package_of(pkg_root):
    """Stable package name of a package root directory."""
    pkg_root = pkg_root.resolve()
    if pkg_root == ROOT.resolve():
        return 'dovetail'
    if pkg_root == PACKAGE.resolve():
        return 'dovetailAuctions'
    packages = (ROOT / '.lake/packages').resolve()
    if pkg_root.parent == packages:
        return pkg_root.name
    raise ManifestError(f'module outside the known packages: {pkg_root}')


def closure(saved):
    if saved:
        text = Path(saved).read_text()
    else:
        text = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/closure.lean', ROOT_MODULE],
                              cwd=PACKAGE, text=True, capture_output=True, check=True).stdout
    modules = []
    for line in text.splitlines():
        name, olean = line.split('\t')
        modules.append((name, Path(olean)))
    if not modules or modules[-1][0] != ROOT_MODULE:
        raise ManifestError('closure.lean output does not end with the root module')
    return modules


def classify(modules, prefix):
    """Split the closure into toolchain modules and package modules.

    Returns {object path: (logical C path, C path, package, module, olean path)}."""
    lib = prefix / 'lib/lean'
    packages = (ROOT / '.lake/packages').resolve()
    roots = [ROOT, PACKAGE]
    if packages.is_dir():
        roots.extend(path for path in sorted(packages.iterdir()) if path.is_dir())
    builds = [(root, (root / '.lake/build/lib/lean').resolve()) for root in roots]
    objects, toolchain = {}, []
    for name, olean in modules:
        olean = olean.resolve()
        if olean.is_relative_to(lib):
            toolchain.append(name)
            continue
        rel = Path(*name.split('.'))
        owners = [root for root, build in builds if olean == build / rel.with_suffix('.olean')]
        if len(owners) != 1:
            raise ManifestError(f'unexpected .olean location for {name}: {olean}')
        pkg_root = owners[0]
        c_path = pkg_root / '.lake/build/ir' / rel.with_suffix('.c')
        package = package_of(pkg_root)
        logical = f'{package}/{rel.with_suffix(".c").as_posix()}'
        obj = str(Path(str(c_path) + OBJ_SUFFIX).resolve())
        if obj in objects:
            raise ManifestError(f'modules share the same object file: {obj}')
        objects[obj] = (logical, c_path, package, name, olean)
    return objects, toolchain


def lake_link():
    """The link command and response-file arguments Lake used."""
    trace = json.loads((BIN / f'{EXE}.trace').read_text())
    commands = [l['message'] for l in trace['log'] if l['message'].startswith('.> ')]
    if len(commands) != 1:
        raise ManifestError('cannot find the link command in the Lake trace')
    command = shlex.split(commands[0][3:])
    rsp = [a for a in command if a.startswith('@')]
    if len(rsp) != 1:
        raise ManifestError('link command does not use exactly one response file')
    args = shlex.split((BIN / f'{EXE}.rsp').read_text())
    return command, Path(rsp[0][1:]), args


def compile_command(obj, c_path, prefix):
    trace = json.loads(Path(obj + '.trace').read_text())
    commands = [l['message'] for l in trace['log'] if l['message'].startswith('.> ')]
    if len(commands) != 1:
        raise ManifestError(f'cannot find the compile command in {obj}.trace')
    args = shlex.split(commands[0][3:])
    out = [normalize(a, prefix, {obj: '$OUT', str(c_path): '$SRC'}) for a in args]
    return out


def same_argument_path(arg, path):
    """Match recorded absolute file arguments through cache-directory aliases."""
    if arg == path:
        return True
    if arg.startswith('@') != path.startswith('@'):
        return False
    actual, expected = Path(arg.removeprefix('@')), Path(path.removeprefix('@'))
    return actual.is_absolute() and expected.is_absolute() and actual.resolve() == expected.resolve()


def normalize(arg, prefix, exact=None):
    for path, replacement in (exact or {}).items():
        if same_argument_path(arg, path):
            return replacement
    return arg.replace(str(prefix), '$LEAN_PREFIX')


def executable_target(path):
    """Identify the supported Linux architecture from the executable's ELF header."""
    with Path(path).open('rb') as handle:
        header = handle.read(20)
    if (len(header) != 20 or header[:7] != b'\x7fELF\x02\x01\x01'
            or header[7] not in (0, 3) or int.from_bytes(header[16:18], 'little') not in (2, 3)):
        raise ManifestError('the executable must be a 64-bit little-endian Linux ELF binary')
    machine = int.from_bytes(header[18:20], 'little')
    targets = {62: 'linux-x86_64', 183: 'linux-aarch64'}
    if machine not in targets:
        raise ManifestError(f'unsupported ELF machine: {machine}')
    return targets[machine]


def toolchain_libs(command, rsp_path, prefix, objects, executable):
    """Relink with --trace into a temporary file; return the toolchain inputs."""
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / EXE
        cmd = [str(out) if same_argument_path(a, str(BIN / EXE)) else a for a in command]
        if cmd == command:
            raise ManifestError('cannot redirect the link output')
        result = subprocess.run(cmd + ['-Wl,--trace'], text=True, capture_output=True)
        if result.returncode != 0:
            raise ManifestError(f'relink failed:\n{result.stderr[-2000:]}')
        if sha256(out) != executable:
            raise ManifestError('relinking with the recorded command gives a different executable')
    files = set()
    for line in result.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m = re.match(r'^(.*?)(\(.*\))?$', line)
        path = m.group(1)
        if str(Path(path).resolve()) in objects:
            continue
        files.add(path)
    libs = {}
    for path in sorted(files):
        p = Path(path).resolve()
        if not p.is_relative_to(prefix):
            raise ManifestError(f'the linker read a file outside the Lean toolchain: {path}')
        libs['$LEAN_PREFIX/' + p.relative_to(prefix).as_posix()] = sha256(p)
    return libs


def build_manifest(saved_closure=None, stage=None):
    prefix = lean_prefix()
    githash = subprocess.check_output([str(prefix / 'bin/lean'), '--githash'], text=True).strip()
    objects, toolchain_modules = classify(closure(saved_closure), prefix)

    command, rsp_path, link_args = lake_link()
    linked = [str(Path(a).resolve()) for a in link_args if a.endswith(OBJ_SUFFIX)]
    missing = sorted(set(objects) - set(linked))
    extra = sorted(set(linked) - set(objects))
    if missing or extra or len(linked) != len(set(linked)):
        raise ManifestError('the import closure and the objects Lake linked differ:\n'
                            f'  in the closure, not linked: {missing[:10]}\n'
                            f'  linked, not in the closure: {extra[:10]}')

    c_files, templates = {}, {}
    for obj, (logical, c_path, _package, _name, _olean) in objects.items():
        c_files[logical] = sha256(c_path)
        if stage:
            target = Path(stage) / logical
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(c_path, target)
            if sha256(target) != c_files[logical]:
                raise ManifestError(f'staged copy differs from its source: {logical}')
        templates.setdefault(json.dumps(compile_command(obj, c_path, prefix)), []).append(logical)
    if len(templates) != 1:
        raise ManifestError('modules were compiled with different commands: '
                            + '; '.join(f'{len(v)} like {v[0]}' for v in templates.values()))
    aggregate = hashlib.sha256(''.join(f'{p}\0{h}\n' for p, h in sorted(c_files.items())).encode()).hexdigest()

    executable = sha256(BIN / EXE)
    libs = toolchain_libs(command, rsp_path, prefix, set(objects), executable)

    dependency_artifacts = {}
    for _logical, _c_path, package, name, olean in objects.values():
        if package in ('dovetail', 'dovetailAuctions'):
            continue           # rebuilt from source by the verified build
        rel = Path(*name.split('.')).with_suffix('.olean').as_posix()
        for suffix in ('', '.server', '.private'):
            f = Path(str(olean) + suffix)
            if f.exists():
                dependency_artifacts[f'{package}/{rel}{suffix}'] = sha256(f)

    exact = {str(BIN / EXE): '$OUT', '@' + str(rsp_path): '@$RSP'}
    return {
        'manifest_tool_version': TOOL_VERSION,
        'target': executable_target(BIN / EXE),
        'lean_githash': githash,
        'config_files': {f: sha256(ROOT / f) for f in CONFIG_FILES},
        'root_module': ROOT_MODULE,
        'toolchain_modules': len(toolchain_modules),
        'c_files': [{'path': p, 'sha256': c_files[p]} for p in sorted(c_files)],
        'c_aggregate_sha256': aggregate,
        'compile_command': json.loads(next(iter(templates))),
        'link_command': [normalize(a, prefix, exact) for a in command],
        'link_args': [normalize(a, prefix) for a in link_args if not a.endswith(OBJ_SUFFIX)],
        'link_order': [objects[a][0] for a in linked],
        'toolchain_libs': libs,
        'dependency_artifacts': dependency_artifacts,
        'executable': f'{EXE}',
        'executable_sha256': executable,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--out', help='write the manifest here (default: standard output)')
    parser.add_argument('--closure', help='saved output of closure.lean')
    parser.add_argument('--stage', help='copy the C files to this new directory')
    args = parser.parse_args()
    if args.stage and os.path.exists(args.stage):
        parser.error(f'--stage directory already exists: {args.stage}')
    try:
        manifest = build_manifest(args.closure, args.stage)
    except (ManifestError, subprocess.CalledProcessError, OSError) as e:
        print(f'c_manifest: error: {e}', file=sys.stderr)
        sys.exit(1)
    text = json.dumps(manifest, indent=1, sort_keys=True) + '\n'
    if args.out:
        Path(args.out).write_text(text)
        print(f'{len(manifest["c_files"])} C files, aggregate {manifest["c_aggregate_sha256"]}, '
              f'executable {manifest["executable_sha256"]}', file=sys.stderr)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
