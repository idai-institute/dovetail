"""Independent Bitcoin Core fixtures and hostile byte streams for the Lean parser.
Script validity is NOT tested: Core's tx_valid entries vary script flags.
"""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'tests/fixtures/bitcoin'
valid_txs = [row[1] for row in json.loads((FIXTURES/'tx_valid.json').read_text())
             if len(row) == 3 and isinstance(row[0], list)]
blocks = json.loads((FIXTURES/'blockfilters.json').read_text())[1:]
requests = [{'kind': 'transaction', 'hex': raw} for raw in valid_txs]
requests += [{'kind': 'block', 'hex': row[2]} for row in blocks]

# keep: Construct wire fields independently with Python's fixed-width packing.
version = struct.pack('<i', -1)
inp = bytes.fromhex('01' + '00'*31) + struct.pack('<I', 0) + b'\0' + b'\xff'*4
output = struct.pack('<q', 7) + b'\x01\x51'
legacy = version + b'\x01' + inp + b'\x01' + output + b'\0'*4
witness = version + b'\x00\x01\x01' + inp + b'\x01' + output + b'\x01\x00' + b'\0'*4
# keep: A stack containing one empty item is a witness; zero items is not.
requests += [{'kind': 'transaction', 'hex': raw.hex()} for raw in [legacy, witness]]
malformed = [
    legacy[:-1], legacy+b'\0',
    version + b'\xfd\x01\x00' + legacy[5:],  # keep: nonminimal input count
    version + b'\xfe\x01\x00\x00\x00' + legacy[5:],
    version + b'\xff' + struct.pack('<Q', 1) + legacy[5:],
    version + b'\xfe\x01\x00\x00\x02',  # keep: count exceeds Core MAX_SIZE
    version + b'\x00\x03' + witness[6:],  # keep: unknown witness flag
    version + b'\x00\x00' + b'\0'*4,  # keep: empty inputs/outputs
    witness[:-6] + b'\x00' + b'\0'*4,  # keep: superfluous witness record
    version + b'\x01' + inp + b'\x01' + struct.pack('<q', -1) + b'\0' + b'\0'*4,
    version + b'\x01' + inp + b'\x01' + struct.pack('<q', 2100000000000001) + b'\0' + b'\0'*4,
    version + b'\x01' + inp + b'\x01' + struct.pack('<q', 1) + b'\xfd\xfd\x00', # keep: truncated script
]
requests += [{'kind': 'transaction', 'hex': raw.hex()} for raw in malformed]
requests += [{'kind': 'block', 'hex': blocks[0][2]+'00'},
             {'kind': 'block', 'hex': blocks[0][2][:160]+'00'}]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory)/'requests.json'
    path.write_text(json.dumps(requests))
    result = subprocess.run(['lake', 'exe', 'bitcoin-wire-demo', str(path)], cwd=ROOT,
                            capture_output=True, text=True, check=True)
    results = json.loads(result.stdout)
assert len(results) == len(requests)
for index, raw in enumerate(valid_txs):
    assert results[index] is not None, f'Core transaction fixture {index} rejected'
    assert results[index]['encoded'] == raw
for index, row in enumerate(blocks, len(valid_txs)):
    r = results[index]
    assert r is not None, f'Core block fixture at height {row[0]} rejected'
    assert r['encoded'] == row[2]
    assert r['hash'] == row[1]
    raw = bytes.fromhex(row[2])
    assert r['hash'] == hashlib.sha256(hashlib.sha256(raw[:80]).digest()).digest()[::-1].hex()
    assert r['merkle_matches']
start = len(valid_txs)+len(blocks)
assert results[start]['encoded'] == legacy.hex()
assert results[start+1]['encoded'] == witness.hex()
assert not results[start]['witness'] and results[start+1]['witness']
assert results[start]['txid'] == results[start+1]['txid']
assert results[start]['txid'] == hashlib.sha256(hashlib.sha256(legacy).digest()).digest()[::-1].hex()
assert all(r is None for r in results[start+2:])
print(f'Bitcoin wire tests passed: {len(valid_txs)} Core transaction fixtures, '
      f'{len(blocks)} Core blocks, witness/txid checks and {len(malformed)+2} malformed cases.')
