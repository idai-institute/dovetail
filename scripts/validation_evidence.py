#!/usr/bin/env python3
"""Record validation executions and verify their source and log fingerprints.

Receipts describe executions of reviewed repository code. Hashes detect stale or
changed evidence; they are not signatures or attestations of installed binaries.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import time
from datetime import datetime, timezone

import dovetail

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = 'dovetail-validation-evidence-v1'
GENERATED = frozenset({
    'source-manifest.sha256',
    'review/build-output.txt', 'review/audit-output.txt', 'review/catalog-output.txt',
    'review/protocol-output.json', 'review/kernel.txt',
    'docs/reference/MODULE_INDEX.md', 'docs/reference/PROTOCOL_CATALOG.md',
})
CORE_CHECKS = ('metadata', 'production_build', 'axiom_audit', 'library_references',
               'template_instances', 'ethereum_registry_regressions')
FULL_CHECKS = CORE_CHECKS + ('regressions', 'kernel_replay', 'protocol_certificates')
REQUIRED = {'core': CORE_CHECKS, 'full': FULL_CHECKS}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()


def now():
    return datetime.now(timezone.utc).isoformat()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT).decode()


def snapshot():
    tracked = set(filter(None, git('ls-files', '-z').split('\0')))
    untracked = set(filter(None, git('ls-files', '--others', '--exclude-standard', '-z').split('\0')))
    head = {}
    for entry in filter(None, git('ls-tree', '-r', '-z', 'HEAD').split('\0')):
        metadata, name = entry.split('\t', 1)
        mode, kind, object_id = metadata.split()
        if name not in GENERATED:
            head[name] = (mode, kind, object_id)
    object_format = git('rev-parse', '--show-object-format').strip()
    if object_format not in ('sha1', 'sha256'):
        raise ValueError(f'Unsupported Git object format: {object_format}')
    # keep: The existing provenance guard also discovers ignored and aliased Lean
    # sources. An ignored source must not disappear from the evidence inventory.
    lean = {str(path.relative_to(ROOT)) for path in dovetail.lean_sources()}
    paths = (tracked | untracked | lean) - GENERATED
    matches_commit = paths == set(head)
    files = []
    for name in sorted(paths):
        path = ROOT / name
        data = path.read_bytes()
        executable = bool(path.stat().st_mode & 0o111)
        link = os.readlink(path) if path.is_symlink() else None
        files.append({'path': name, 'sha256': sha256(data),
                      'executable': executable, 'symlink': link})
        # keep: Compare actual bytes and modes with HEAD, independently of index
        # stat caches, assume-unchanged, skip-worktree and core.fileMode.
        blob = hashlib.new(object_format)
        blob.update(b'blob ' + str(len(data)).encode() + b'\0')
        blob.update(data)
        mode = '100755' if executable else '100644'
        if link is not None or head.get(name) != (mode, 'blob', blob.hexdigest()):
            matches_commit = False
    inputs = {'files': files, 'proof_source_sha256': dovetail.input_digest()}
    return {'commit': git('rev-parse', 'HEAD').strip(),
            'tree': git('rev-parse', 'HEAD^{tree}').strip(),
            # keep: Git pins symlink targets, not the bytes at an external target.
            'inputs_match_commit': matches_commit,
            'input_sha256': sha256(encoded(inputs)), 'inputs': inputs}


class Evidence:
    def __init__(self, directory, profile):
        if profile not in REQUIRED:
            raise ValueError(f'Unknown evidence profile: {profile}')
        self.directory = Path(directory).resolve()
        if self.directory.is_relative_to(ROOT.resolve()):
            raise ValueError('Evidence directory must be outside the source checkout')
        self.directory.mkdir(parents=True, exist_ok=False)
        self.profile = profile
        self.commands = []
        self.artifacts = {}
        self.checks = {name: {'status': 'not_run'} for name in FULL_CHECKS}
        self.source = snapshot()
        self.started_at = now()
        self.artifact('inputs.json', encoded(self.source['inputs']))
        for name in ('lean-toolchain', 'lake-manifest.json'):
            self.artifact(name, (ROOT / name).read_bytes())
        self.environment = {'python': sys.version, 'platform': platform.platform()}
        self.ci = {key: os.environ[key] for key in (
            'GITHUB_REPOSITORY', 'GITHUB_SHA', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT',
            'GITHUB_WORKFLOW', 'GITHUB_EVENT_NAME', 'GITHUB_SERVER_URL') if key in os.environ}

    def __enter__(self):
        return self

    def __exit__(self, kind, error, traceback):
        success = kind is None
        self.finish(success, None if success else f'{kind.__name__}: {error}')
        return False

    def require_clean(self):
        if not self.source['inputs_match_commit']:
            raise ValueError('CI evidence requires all inputs to match the recorded commit')
        if self.ci.get('GITHUB_SHA', self.source['commit']) != self.source['commit']:
            raise ValueError('Checkout commit differs from GITHUB_SHA')

    def artifact(self, name, data):
        if Path(name).name != name or name in ('.', '..', 'receipt.json', 'receipt.sha256'):
            raise ValueError('Evidence artifact names must be simple filenames')
        with (self.directory / name).open('xb') as handle:
            handle.write(data)
        self.artifacts[name] = sha256(data)

    def run(self, args):
        start = time.monotonic()
        entry = {'id': len(self.commands) + 1, 'argv': list(map(str, args)), 'started_at': now()}
        try:
            result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
        except BaseException as error:
            entry.update(exit_code=None, error=f'{type(error).__name__}: {error}')
            raise
        else:
            name = f'command-{entry["id"]:03d}.log'
            self.artifact(name, result.stdout.encode())
            entry.update(exit_code=result.returncode, log=name)
            return result
        finally:
            entry['duration_s'] = round(time.monotonic() - start, 3)
            self.commands.append(entry)

    def passed(self, name, details=None):
        if name not in REQUIRED[self.profile]:
            raise ValueError(f'Unknown automated check: {name}')
        if not self.commands or self.commands[-1]['exit_code'] != 0:
            raise ValueError('A check needs a successful command from this execution')
        self.checks[name] = {'status': 'passed', 'command_id': self.commands[-1]['id']}
        if details is not None:
            self.checks[name]['details'] = details

    def finish(self, success, error=None):
        end = None
        try:
            end = snapshot()
            stable = (end['input_sha256'] == self.source['input_sha256'] and
                      end['commit'] == self.source['commit'])
        except Exception as failure:
            stable = False
            error = f'{error or ""} Final source inventory failed: {failure}'.strip()
        complete = all(self.checks[name]['status'] == 'passed' for name in REQUIRED[self.profile])
        commands_passed = all(command['exit_code'] == 0 for command in self.commands)
        artifacts_complete = self.profile != 'full' or 'protocol-reports.json' in self.artifacts
        accepted = success and stable and complete and commands_passed and artifacts_complete
        receipt = {
            'schema': SCHEMA, 'profile': self.profile, 'status': 'passed' if accepted else 'failed',
            'started_at': self.started_at, 'finished_at': now(), 'error': error,
            'source': {key: value for key, value in self.source.items() if key != 'inputs'},
            'source_stable': stable,
            'final_input_sha256': end['input_sha256'] if end else None,
            'environment': self.environment, 'ci': self.ci, 'checks': self.checks,
            'human_semantic_review': 'not_assessed', 'deployment_assumptions': 'not_assessed',
            'commands': self.commands, 'artifacts': self.artifacts,
        }
        data = encoded(receipt)
        with (self.directory / 'receipt.json').open('xb') as handle:
            handle.write(data)
        with (self.directory / 'receipt.sha256').open('x') as handle:
            handle.write(sha256(data) + '\n')
        print(f'Validation evidence: {self.directory / "receipt.json"} ({receipt["status"]})')
        if success and not accepted:
            raise ValueError('Evidence rejected: inputs changed or required checks did not complete')


def verify(directory, against_worktree=False, expected_commit=None):
    directory = Path(directory)
    data = (directory / 'receipt.json').read_bytes()
    if sha256(data) != (directory / 'receipt.sha256').read_text().strip():
        raise ValueError('Receipt checksum mismatch')
    receipt = json.loads(data)
    if receipt['schema'] != SCHEMA or receipt['profile'] not in REQUIRED:
        raise ValueError('Unsupported evidence schema or profile')
    if receipt['status'] != 'passed' or receipt['source_stable'] is not True:
        raise ValueError('Validation did not pass on stable inputs')
    if not {'inputs.json', 'lean-toolchain', 'lake-manifest.json'} <= receipt['artifacts'].keys():
        raise ValueError('Missing input inventory or dependency pins')
    for name, digest in receipt['artifacts'].items():
        path = directory / name
        if Path(name).name != name or path.is_symlink() or name in ('.', '..'):
            raise ValueError('Invalid evidence artifact path')
        if sha256(path.read_bytes()) != digest:
            raise ValueError(f'Evidence artifact checksum mismatch: {name}')
    inputs = json.loads((directory / 'inputs.json').read_bytes())
    digest = sha256(encoded(inputs))
    if digest != receipt['source']['input_sha256'] or digest != receipt['final_input_sha256']:
        raise ValueError('Input inventory checksum mismatch')
    commands = {command['id']: command for command in receipt['commands']}
    if len(commands) != len(receipt['commands']):
        raise ValueError('Duplicate command identifiers')
    for command in commands.values():
        if command['exit_code'] != 0 or command['log'] not in receipt['artifacts']:
            raise ValueError('Unsuccessful or unrecorded command')
    if set(receipt['checks']) != set(FULL_CHECKS):
        raise ValueError('Unexpected check inventory')
    for name in set(FULL_CHECKS) - set(REQUIRED[receipt['profile']]):
        if receipt['checks'][name]['status'] != 'not_run':
            raise ValueError(f'Check is outside this profile: {name}')
    for name in REQUIRED[receipt['profile']]:
        check = receipt['checks'][name]
        if check['status'] != 'passed' or check['command_id'] not in commands:
            raise ValueError(f'Required check did not pass: {name}')
    if (receipt['human_semantic_review'] != 'not_assessed' or
            receipt['deployment_assumptions'] != 'not_assessed'):
        raise ValueError('Automated evidence cannot establish human review or external assumptions')
    if receipt['profile'] == 'full':
        if 'protocol-reports.json' not in receipt['artifacts']:
            raise ValueError('Missing fresh protocol reports')
        reports = json.loads((directory / 'protocol-reports.json').read_bytes())
        kernel = receipt['checks']['kernel_replay']['details']
        summary = receipt['checks']['protocol_certificates']['details']
        source = inputs['proof_source_sha256']
        if (not reports or kernel['status'] != 'verified' or
                summary['source_sha256'] != source or summary['manifests'] != len(reports) or
                summary['requirements'] != sum(report['requirement_count'] for report in reports) or
                any(report['status'] != 'verified' or report['source_sha256'] != source or
                    report['library_kernel_replay'] != kernel for report in reports)):
            raise ValueError('Protocol reports do not match the recorded source and replay')
    if expected_commit is not None:
        if not re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', expected_commit):
            raise ValueError('Expected commit must be a full hexadecimal commit SHA')
        if (receipt['source']['commit'] != expected_commit or
                receipt['source']['inputs_match_commit'] is not True):
            raise ValueError('Evidence inputs do not match the expected commit')
    if against_worktree and digest != snapshot()['input_sha256']:
        raise ValueError('Evidence is stale for this working tree')
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='directory containing receipt.json and its artifacts')
    parser.add_argument('--against-worktree', action='store_true')
    parser.add_argument('--expect-commit', help='expected full commit SHA from a trusted source')
    args = parser.parse_args()
    receipt = verify(args.directory, args.against_worktree, args.expect_commit)
    print(f'Passed evidence integrity: {receipt["profile"]}, source {receipt["source"]["input_sha256"]}')


if __name__ == '__main__':
    main()
