"""Core transaction Script fixtures with their actual per-input contexts.

Valid fixtures list excluded flags; invalid fixtures list enabled flags. This
matches pinned Core transaction_tests.cpp. The nine BADTX cases concern separate
transaction structure checks and are not counted as Script coverage here.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from bitcoin_script_fixture_support import FIXTURES, assemble

ROOT = Path(__file__).resolve().parents[1]
FLAGS = set('''P2SH STRICTENC DERSIG LOW_S SIGPUSHONLY MINIMALDATA NULLDUMMY
DISCOURAGE_UPGRADABLE_NOPS CLEANSTACK MINIMALIF NULLFAIL CHECKLOCKTIMEVERIFY
CHECKSEQUENCEVERIFY WITNESS DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM
WITNESS_PUBKEYTYPE CONST_SCRIPTCODE TAPROOT DISCOURAGE_UPGRADABLE_PUBKEYTYPE
DISCOURAGE_OP_SUCCESS DISCOURAGE_UPGRADABLE_TAPROOT_VERSION'''.split())


def input_outpoints(encoded):
    """Read only the fixture's input order; Lean independently decodes all bytes."""
    raw = bytes.fromhex(encoded)
    position = 4

    def take(count):
        nonlocal position
        assert position + count <= len(raw), 'Truncated fixture'
        result = raw[position:position + count]
        position += count
        return result

    def compact():
        first = take(1)[0]
        return first if first < 253 else int.from_bytes(take({253: 2, 254: 4, 255: 8}[first]), 'little')

    count = compact()
    if count == 0:
        assert take(1) == b'\x01', 'Unsupported fixture witness flag'
        count = compact()
    outpoints = []
    for _ in range(count):
        key = (take(32)[::-1].hex(), int.from_bytes(take(4), 'little'))
        take(compact())
        take(4)
        outpoints.append(key)
    return outpoints


requests, groups = [], []
structural_cases = 0
for filename, accepted in [('tx_valid.json', True), ('tx_invalid.json', False)]:
    for index, row in enumerate(json.loads((FIXTURES/filename).read_text())):
        if not row or not isinstance(row[0], list):
            continue
        if row[2] == 'BADTX':
            structural_cases += 1
            continue
        supplied = {(p[0], p[1] & 0xffffffff):
                    {'script': assemble(p[2]).hex(), 'value': p[3] if len(p) > 3 else 0}
                    for p in row[0]}
        spent = [supplied[key] for key in input_outpoints(row[1])]
        assert spent, (filename, index, 'Expected at least one Script input')
        named = set(row[2].split(',')) - {'NONE'}
        assert named <= FLAGS, named - FLAGS
        enabled = FLAGS - named if accepted else named
        assert 'WITNESS' not in enabled or 'P2SH' in enabled
        assert 'CLEANSTACK' not in enabled or 'WITNESS' in enabled
        positions = []
        for input_index in range(len(spent)):
            positions.append(len(requests))
            requests.append({'kind': 'verify-script', 'hex': row[1], 'spent': spent,
                             'index': input_index, 'flags': sorted(enabled)})
        groups.append((filename, index, accepted, positions))

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory)/'requests.json'
    path.write_text(json.dumps(requests))
    result = subprocess.run(['lake', 'exe', 'bitcoin-wire-demo', str(path)],
                            cwd=ROOT, capture_output=True, text=True, check=True)
    actual = json.loads(result.stdout)
assert len(actual) == len(requests)
failures = []
for filename, index, accepted, positions in groups:
    values = [actual[position] for position in positions]
    if any(value is None for value in values) or all(value is True for value in values) != accepted:
        failures.append((filename, index, accepted, values))
assert not failures, failures
assert len(groups) == 204 and structural_cases == 9
print(f'Passed: {len(groups)} Core transaction Script cases, {len(requests)} input evaluations; '
      f'{structural_cases} separate BADTX structure cases excluded from this Script test.')
