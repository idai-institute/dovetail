#!/usr/bin/env python3
"""Compile a fail-closed async Rust fragment into executable channel machines.

Lean checks structured-source lowering and object execution. Typed source export
and native runtime correctness remain explicit trust boundaries.
Run proof commands through scripts/resource_limited_run.py on the shared host.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'rust'
TOOLCHAIN = 'nightly-2026-08-18'
OPS = {name: i for i, name in enumerate([
    'set', 'branch', 'jump', 'halt', 'send', 'recv', 'recv_until', 'sleep_until',
    'sample', 'service', 'yield_now', 'spawn', 'join', 'cancel', 'emit'])}
EFFECTS = {'recv_until': 'recvUntil', 'sleep_until': 'sleepUntil', 'yield_now': 'yieldNow'}
NAME = re.compile(r'[A-Za-z_][A-Za-z_0-9]*\Z')
TRUST_BOUNDARY = {
    'schema': 'dovetail-rust-evidence-v1',
    'source_frontend': 'trusted-syntax-extraction-with-pinned-rustc-hir-types',
    'runtime_correspondence': 'not-proved',
    'deployment': 'external-obligations-remain',
    'scope': 'Checked structured-source lowering and object interpretation; source export and native runtime remain trusted.',
    'external_obligations': ['faithful source extraction', 'native interpreter implements exported semantics',
                             'rustc/LLVM native compilation', 'environment implements declared effect contracts'],
}


class Unsupported(Exception):
    pass


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(command, *, cwd=ROOT, log=None, env=None, timeout=300):
    process = subprocess.Popen(list(map(str, command)), cwd=cwd, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except (subprocess.TimeoutExpired, KeyboardInterrupt):
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        if log:
            Path(log).write_text(output)
        raise
    if log:
        Path(log).write_text(output)
    if process.returncode:
        raise RuntimeError(f'command failed ({process.returncode}): {command}\n{output}')
    return output


def expr(e):
    if e['kind'] == 'constant':
        return f"(.constant {e['value']})"
    if e['kind'] == 'register':
        return f"(.register {e['register']})"
    if e['kind'] == 'binary':
        return f"(.binary .{e['op']} {expr(e['left'])} {expr(e['right'])})"
    raise ValueError('unknown expression')


def lean_list(values):
    return '[' + ', '.join(values) + ']'


def instruction(i):
    a = [expr(e) for e in i['args']]
    op = i['op']
    if op == 'set':
        return f".set {i['dst']} {a[0]} {i['yes']}"
    if op == 'branch':
        return f".branch {a[0]} {i['yes']} {i['no']}"
    if op == 'jump':
        return f".jump {i['yes']}"
    if op == 'halt':
        return f".halt {a[0]}"
    return f".call .{EFFECTS.get(op, op)} {lean_list(a)} {i['dst']} {i['yes']}"


def object_instruction(i):
    return f"⟨{i['opcode']}, {i['dst']}, {lean_list(map(expr, i['args']))}, {i['yes']}, {i['no']}⟩"


def source_command(c):
    a = [expr(e) for e in c['args']]
    op = c['op']
    if op == 'set':
        return f"(.set {c['dst']} {a[0]})"
    if op == 'halt':
        return f'(.ret {a[0]})'
    if op in ('break', 'continue'):
        return f'.{op}Loop'
    if op == 'branch':
        return f"(.branch {a[0]} {source_block(c['yes'])} {source_block(c['no'])})"
    if op == 'loop':
        return f"(.loop {a[0]} {source_block(c['yes'])})"
    return f"(.call .{EFFECTS.get(op, op)} {lean_list(a)} {c['dst']})"


def source_block(body):
    result = '.skip'
    for command in reversed(body):
        result = f'(.seq {source_command(command)} {result})'
    return result


def control(c):
    if c['kind'] == 'done':
        return '.done'
    if c['kind'] == 'seq':
        return f"(.seq {source_command(c['command'])} {control(c['tail'])})"
    return f"(.loop {expr(c['condition'])} {source_block(c['body'])} {control(c['after'])})"


def object_program(program):
    functions = []
    for f in program['functions']:
        code = [dict(opcode=OPS[i['op']], dst=i['dst'], args=i['args'], yes=i['yes'], no=i['no']) for i in f['code']]
        functions.append({**{k: f[k] for k in ('name', 'entry', 'registers', 'parameters')}, 'code': code})
    return {'functions': functions}


def lean_statements(source, object_, claims, imports=()):
    text = ['import Dovetail.Protocol.RustSource', *('import ' + module for module in imports), 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 2000000', 'open Dovetail.Protocol.RustMachine', 'namespace Generated']
    for f, obj in zip(source['functions'], object_['functions']):
        name = f['name']
        if not NAME.fullmatch(name):
            raise Unsupported('entrypoint name is not representable as a Lean identifier')
        text += [f'def {name}Body : Command := ' + source_block(f['body']),
                 f'def {name}Controls : List Control := ' + lean_list(map(control, f['controls'])),
                 f'def {name}Source : List Instruction := ' + lean_list(map(instruction, f['code'])),
                 f'def {name}Object : List ObjectInstruction := ' + lean_list(map(object_instruction, obj['code'])),
                 f'theorem {name}Lowering : LoweringCertificate {name}Body {f["entry"]} {name}Source {name}Controls := by decide',
                 f'theorem {name}Encoding : Certificate {name}Source {name}Object := by decide',
                 f'theorem {name}Steps (s : State) (inputs : List Input) :',
                 f'  inputs.foldl (objectStep {name}Object) s = run {name}Source s inputs :=',
                 f'  execution_correspondence {name}Encoding s inputs',
                 f'theorem {name}SourceSteps (s : State) (inputs : List Input) :',
                 f'  eraseState (controlAt {name}Controls) (inputs.foldl (objectStep {name}Object) s) =',
                 f'  inputs.foldl sourceStep (eraseState (controlAt {name}Controls) s) := by',
                 f'  rw [{name}Steps]; exact lowering_execution {name}Lowering s inputs']
    for n, claim in enumerate(claims):
        text += [f"abbrev request{n} : Prop := ({claim['statement']})"]
    text += ['end Generated']
    return '\n\n'.join(text) + '\n'


def lean_source(source, object_, claims, imports=()):
    # keep: Requested proposition constants are elaborated before any supplied proof
    # code, in a separate module. Proof-local notation cannot change their type.
    text = ['import Statements', 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 2000000', 'open Dovetail.Protocol.RustMachine', 'namespace Generated']
    for n, claim in enumerate(claims):
        statement = f'¬ (Generated.request{n})' if 'refutation' in claim else f'(Generated.request{n})'
        text += [f"theorem claim{n} : {statement} := {claim.get('refutation', claim.get('proof', 'by decide'))}"]
    text += ['end Generated']
    return '\n\n'.join(text) + '\n'


def library_inputs():
    return sorted({*ROOT.glob('*.lean'), *ROOT.joinpath('Dovetail').rglob('*.lean'),
                   ROOT / 'lean-toolchain', ROOT / 'lake-manifest.json',
                   RUST / 'Cargo.lock', RUST / 'Cargo.toml', RUST / 'rust-toolchain.toml',
                   *RUST.joinpath('src').rglob('*.rs'), Path(__file__)})


def verify(out, source, claims, timeout, imports=()):
    run(['lake', 'build', 'Dovetail.Protocol.RustSource', 'rust-machine-audit', *imports], log=out / 'library-build.log', timeout=timeout)
    # keep: This module contains data/certificates and requested propositions, but no
    # supplied proof text. Import it as data when auditing claim types.
    (out / 'Statements.lean').write_text(lean_statements(source, object_program(source), claims, imports))
    inherited = run(['lake', 'env', 'printenv', 'LEAN_PATH']).strip()
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + inherited)
    run(['lean', '-R', out, '-o', out / 'Statements.olean', out / 'Statements.lean'],
        env=env, log=out / 'statements.log', timeout=timeout)
    run(['lean', '-R', out, '-o', out / 'Generated.olean', out / 'Generated.lean'],
        env=env, log=out / 'proof.log', timeout=timeout)
    names = [f['name'] for f in source['functions']]
    directions = ''.join('r' if 'refutation' in claim else 'p' for claim in claims) or '-'
    return json.loads(run([ROOT / '.lake/build/bin/rust-machine-audit', 'Generated', directions, *names],
                          env=env, log=out / 'audit.log', timeout=timeout))


def check_claims(path):
    if path is None:
        return [], []
    claims = json.loads(path.read_text())
    imports = []
    if isinstance(claims, dict):
        if set(claims) != {'claims', 'imports'}:
            raise ValueError('claim bundle needs claims and imports')
        imports, claims = claims['imports'], claims['claims']
        if not isinstance(imports, list) or any(not isinstance(m, str) or
                not re.fullmatch(r'Dovetail(?:\.[A-Za-z_][A-Za-z_0-9]*)+', m) or
                not (ROOT / (m.replace('.', '/') + '.lean')).is_file() for m in imports):
            raise ValueError('imports must name checked-in Dovetail modules')
    if not isinstance(claims, list):
        raise ValueError('claims must be a list of {name, statement, proof?}')
    names = set()
    for claim in claims:
        if not isinstance(claim, dict) or set(claim) - {'name', 'statement', 'proof', 'refutation'}:
            raise ValueError('invalid claim record')
        if not isinstance(claim.get('name'), str) or not claim['name'] or claim['name'] in names:
            raise ValueError('claims need unique, nonempty names')
        if not isinstance(claim.get('statement'), str) or not claim['statement'].strip():
            raise ValueError('claim needs an explicit Lean proposition')
        if 'proof' in claim and not isinstance(claim['proof'], str):
            raise ValueError('claim proof must be Lean source text')
        if 'refutation' in claim and (not isinstance(claim['refutation'], str) or 'proof' in claim):
            raise ValueError('provide either a proof or a refutation, not both')
        names.add(claim['name'])
    return claims, imports


def resolve_claims(out, source, object_, claims, timeout, imports):
    """Search only closed decidable propositions; every answer is kernel checked.

    Failed positive search is never evidence for a negative answer. A separate
    negation proof must compile and pass the same isolated axiom audit.
    """
    resolved = []
    for index, claim in enumerate(claims):
        if 'proof' in claim or 'refutation' in claim:
            resolved.append(claim)
            continue
        result = claim
        attempts = []
        for direction in ('proof', 'refutation'):
            candidate = {**claim, direction: 'by decide'}
            with tempfile.TemporaryDirectory(prefix='dovetail-claim-search-') as directory:
                scratch = Path(directory)
                (scratch / 'Generated.lean').write_text(lean_source(source, object_, [candidate], imports))
                try:
                    verify(scratch, source, [candidate], timeout, imports)
                    result = candidate
                    attempts.append({'direction': direction, 'checked': True})
                    break
                except (RuntimeError, subprocess.TimeoutExpired) as error:
                    attempts.append({'direction': direction, 'checked': False, 'reason': str(error)})
        (out / f'search-{index}.json').write_text(json.dumps(attempts, indent=2) + '\n')
        resolved.append(result)
    return resolved


def validate_resolved_claims(requested, resolved):
    if len(requested) != len(resolved):
        raise ValueError('resolved claim count differs from request')
    for request, result in zip(requested, resolved):
        allowed = [request]
        if 'proof' not in request and 'refutation' not in request:
            allowed += [{**request, direction: 'by decide'} for direction in ('proof', 'refutation')]
        if result not in allowed:
            raise ValueError('resolved claim differs from original request')


def rust_tools(out, timeout):
    build = run(['cargo', '+' + TOOLCHAIN, 'build', '--locked', '--offline', '--message-format=json',
                 '--manifest-path', RUST / 'Cargo.toml'], log=out / 'rust-build.log', timeout=timeout)
    artifacts = [json.loads(line) for line in build.splitlines() if line.startswith('{')]
    files = [Path(f) for a in artifacts if a.get('reason') == 'compiler-artifact' for f in a['filenames']]
    search = [arg for directory in sorted({str(f.parent) for f in files}) for arg in ['-L', 'dependency=' + directory]]
    serde = next(f for f in files if f.name.startswith('libserde_json-') and f.suffix == '.rlib')
    typed = RUST / 'target/debug/dovetail-typed'
    # keep: rustc-private crates come from the pinned rustc-dev component, not crates.io.
    run(['rustc', '+' + TOOLCHAIN, '--edition=2021', RUST / 'src/typed.rs', '-o', typed,
         '--extern', 'serde_json=' + str(serde), *search, '-C', 'prefer-dynamic', '-C', 'rpath'],
        log=out / 'typed-build.log', timeout=timeout)
    extern = 'dovetail_machine=' + str(RUST / 'target/debug/libdovetail_machine.rlib')
    return typed, extern, search


def typed_extract(out, timeout):
    typed, extern, search = rust_tools(out, timeout)
    run([typed, out / 'typed-source.json', '--edition=2021', '--crate-type=lib', '--crate-name=dovetail_input',
         '--extern', extern, *search, '-C', 'overflow-checks=on', '-C', 'panic=abort',
         '--emit=metadata,mir', '--out-dir', out, out / 'source.rs'], log=out / 'typecheck.log', timeout=timeout)
    result = subprocess.run([str(RUST / 'target/debug/dovetail-extract'), str(out / 'source.rs'),
                             str(out / 'typed-source.json')], text=True, capture_output=True, timeout=timeout)
    (out / 'extract.log').write_text(result.stderr)
    if result.returncode:
        raise Unsupported(result.stderr.strip())
    return json.loads(result.stdout), extern, search


def compile_source(args):
    source_path = args.source.resolve()
    if source_path.is_dir():
        import tomllib
        cargo = tomllib.loads((source_path / 'Cargo.toml').read_text())
        allowed = {'package', 'dependencies', 'lib'}
        if set(cargo) - allowed or set(cargo.get('dependencies', {})) - {'dovetail-machine'}:
            raise Unsupported('crate features, build targets and dependencies beyond dovetail-machine are unsupported')
        if cargo.get('package', {}).get('edition') != '2021' or set(cargo.get('lib', {})) - {'path'}:
            raise Unsupported('library crates must use edition 2021 and only the optional lib.path setting')
        dependency = cargo.get('dependencies', {}).get('dovetail-machine')
        if isinstance(dependency, str):
            dependency = {'version': dependency}
        if dependency:
            if set(dependency) - {'path', 'version'} or dependency.get('version', '0.1.0') not in ('0.1', '0.1.0', '=0.1.0'):
                raise Unsupported('the effect dependency must be the pinned dovetail-machine 0.1.0 API')
            if 'path' in dependency and (source_path / dependency['path']).resolve() != RUST.resolve():
                raise Unsupported('the effect dependency path must refer to this Dovetail runtime')
        if cargo.get('package', {}).get('build') or (source_path / 'build.rs').exists():
            raise Unsupported('build scripts are unsupported')
        source_path = source_path / cargo.get('lib', {}).get('path', 'src/lib.rs')
    if source_path.suffix != '.rs':
        raise Unsupported('provide a Rust source file or a supported library crate')
    out = args.out.resolve()
    # keep: Evidence is immutable once written. Never overwrite old proofs or user files.
    if out.exists():
        raise ValueError(f'output already exists: {out}; choose a fresh evidence directory')
    out.mkdir(parents=True)
    shutil.copyfile(source_path, out / 'source.rs')
    claims, imports = check_claims(args.claims)
    (out / 'requested-claims.json').write_text(json.dumps({'claims': claims, 'imports': imports}, indent=2) + '\n')
    (out / 'claims.json').write_text((out / 'requested-claims.json').read_text())
    report = {**TRUST_BOUNDARY, 'status': 'error', 'evidence': str(out),
              'claims': [{'name': c['name'], 'statement': c['statement'], 'status': 'unknown'} for c in claims]}
    library_before = {str(p.relative_to(ROOT)): digest(p) for p in library_inputs()}
    try:
        source, extern, search = typed_extract(out, args.timeout)
        obj = object_program(source)
        (out / 'source-machine.json').write_text(json.dumps(source, indent=2) + '\n')
        (out / 'object.json').write_text(json.dumps(obj, indent=2) + '\n')
        (out / 'Statements.lean').write_text(lean_statements(source, obj, claims, imports))
        (out / 'Generated.lean').write_text(lean_source(source, obj, claims, imports))
        # keep: JSON escaping produces a valid Rust UTF-8 string for this ASCII object.
        literal = json.dumps(json.dumps(obj, separators=(',', ':')))
        (out / 'node.rs').write_text('fn main() -> std::io::Result<()> {\n'
                                   f'    dovetail_machine::runtime::main({literal})\n' + '}\n')
        run(['rustc', '+' + TOOLCHAIN, '--edition=2021', '--extern', extern, *search,
             '-C', 'overflow-checks=on', '-C', 'panic=abort', '-o', out / 'node', out / 'node.rs'], log=out / 'native-build.log')
        report['toolchain'] = {'rust': run(['rustc', '+' + TOOLCHAIN, '--version']).strip(),
                               'lean': (ROOT / 'lean-toolchain').read_text().strip()}
        report['functions'] = [{'name': f['name'], 'instructions': len(f['code']), 'registers': f['registers']} for f in source['functions']]
        if args.command == 'check':
            try:
                claims = resolve_claims(out, source, obj, claims, args.timeout, imports)
                (out / 'claims.json').write_text(json.dumps({'claims': claims, 'imports': imports}, indent=2) + '\n')
                (out / 'Generated.lean').write_text(lean_source(source, obj, claims, imports))
                report['audit'] = verify(out, source, claims, args.timeout, imports)
                report['machine_encoding'] = 'proved'
                report['machine_execution_correspondence'] = 'proved'
                report['structured_source_lowering'] = 'proved'
                for claim, request in zip(report['claims'], claims):
                    claim['status'] = 'refuted' if 'refutation' in request else 'proved'
                report['status'] = 'refuted' if any('refutation' in c for c in claims) else 'proved'
            except (RuntimeError, subprocess.TimeoutExpired) as error:
                report['status'] = 'unknown'
                report['reason'] = str(error)
        else:
            report['status'] = 'compiled'
            report['machine_encoding'] = 'not-checked'
    except Unsupported as error:
        report['status'], report['reason'] = 'unsupported', str(error)
    except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        report['reason'] = str(error)
    report['library_hashes'] = {str(p.relative_to(ROOT)): digest(p) for p in library_inputs()}
    if report['library_hashes'] != library_before:
        report['status'], report['reason'] = 'error', 'verifier inputs changed during compilation/checking'
    report['files'] = {str(p.relative_to(out)): digest(p) for p in sorted(out.iterdir()) if p.is_file() and p.name != 'report.json'}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    return report


def recheck(args):
    out = args.source.resolve()
    report = json.loads((out / 'report.json').read_text())
    if any(report.get(key) != value for key, value in TRUST_BOUNDARY.items()):
        raise ValueError('reported trust boundary differs from verifier guarantees')
    actual_files = {str(p.relative_to(out)) for p in out.iterdir() if p.is_file() and p.name != 'report.json'}
    if set(report['files']) != actual_files:
        raise ValueError('evidence file inventory changed')
    for name, sha in report['files'].items():
        path = (out / name).resolve()
        if not path.is_relative_to(out) or digest(path) != sha:
            raise ValueError(f'evidence changed: {name}')
    current_library = {str(p.relative_to(ROOT)): digest(p) for p in library_inputs()}
    if report['library_hashes'] != current_library:
        raise ValueError('verifier or library changed')
    if report['status'] not in ('proved', 'compiled', 'unknown', 'refuted'):
        raise ValueError('this evidence does not contain a compiled machine')
    # keep: Re-extraction is mandatory: do not merely replay an unrelated Lean file.
    with tempfile.TemporaryDirectory(prefix='dovetail-typed-recheck-') as directory:
        scratch = Path(directory)
        shutil.copyfile(out / 'source.rs', scratch / 'source.rs')
        extracted, _, _ = typed_extract(scratch, args.timeout)
        if json.loads((scratch / 'typed-source.json').read_text()) != json.loads((out / 'typed-source.json').read_text()):
            raise ValueError('rustc type evidence differs')
    if extracted != json.loads((out / 'source-machine.json').read_text()):
        raise ValueError('source extraction differs')
    obj = object_program(extracted)
    if obj != json.loads((out / 'object.json').read_text()):
        raise ValueError('object differs from current lowering')
    claims, imports = check_claims(out / 'claims.json')
    requested, requested_imports = check_claims(out / 'requested-claims.json')
    if requested_imports != imports:
        raise ValueError('resolved imports differ from request')
    validate_resolved_claims(requested, claims)
    expected_claims = [{'name': c['name'], 'statement': c['statement']} for c in claims]
    if [{'name': c['name'], 'statement': c['statement']} for c in report['claims']] != expected_claims:
        raise ValueError('reported claims differ from checked statements')
    if lean_statements(extracted, obj, claims, imports) != (out / 'Statements.lean').read_text():
        raise ValueError('requested statements or certified machine definitions differ')
    if lean_source(extracted, obj, claims, imports) != (out / 'Generated.lean').read_text():
        raise ValueError('generated proof source differs')
    # keep: Replay writes logs and oleans only into a scratch copy, preserving evidence.
    with tempfile.TemporaryDirectory(prefix='dovetail-recheck-') as directory:
        scratch = Path(directory)
        shutil.copyfile(out / 'Generated.lean', scratch / 'Generated.lean')
        audit = verify(scratch, extracted, claims, args.timeout, imports)
    checked_claims = [{**c, 'status': 'refuted' if 'refutation' in request else 'proved'}
                      for c, request in zip(report['claims'], claims)]
    return {**report, **TRUST_BOUNDARY, 'evidence': str(out),
            'toolchain': {'rust': run(['rustc', '+' + TOOLCHAIN, '--version']).strip(),
                          'lean': (ROOT / 'lean-toolchain').read_text().strip()},
            'functions': [{'name': f['name'], 'instructions': len(f['code']), 'registers': f['registers']} for f in extracted['functions']],
            'status': 'refuted' if any('refutation' in c for c in claims) else 'proved',
            'claims': checked_claims, 'machine_encoding': 'proved', 'machine_execution_correspondence': 'proved',
            'structured_source_lowering': 'proved', 'replayed': True, 'audit': audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['build', 'check', 'recheck'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--out', type=Path, default=RUST / 'evidence' / ('run-' + str(time.time_ns())))
    parser.add_argument('--claims', type=Path)
    parser.add_argument('--timeout', type=int, default=300)
    args = parser.parse_args()
    try:
        report = recheck(args) if args.command == 'recheck' else compile_source(args)
    except Unsupported as error:
        report = {'status': 'unsupported', 'reason': str(error)}
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as error:
        report = {'status': 'error', 'reason': str(error)}
    print(json.dumps({k: v for k, v in report.items() if k not in ('files', 'library_hashes')}, indent=2))
    return 0 if report['status'] in ('proved', 'compiled') else 1


if __name__ == '__main__':
    raise SystemExit(main())
