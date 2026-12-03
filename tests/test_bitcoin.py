#!/usr/bin/env python3
"""Independent SHA/encoding vectors plus actual conflicting-spend replay."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
data = json.loads(subprocess.check_output([str(ROOT / '.lake/build/bin/bitcoin-demo')],
                                         cwd=ROOT, text=True, timeout=120))
assert data['sha256_empty'] == hashlib.sha256(b'').hexdigest()
assert data['sha256_abc'] == hashlib.sha256(b'abc').hexdigest()
assert data['sha256_padding_vectors'] == [hashlib.sha256(b'a' * n).hexdigest()
                                         for n in [55, 56, 63, 64, 65, 127, 128]]
merkle = bytes.fromhex('4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b')[::-1]
header = struct.pack('<i', 1) + bytes(32) + merkle + struct.pack('<III', 1231006505, 0x1d00ffff, 2083236893)
assert data['genesis_serialized'] == header.hex()
assert data['genesis_hash'] == hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()
assert data['genesis_hash'] == '000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f'
assert data['genesis_pow'] is True
assert data['genesis_work'] == 4295032833
assert data['scheduled_supply_satoshis'] == 2099999997690000
assert data['common_prefix_blocks'] == 100
for key in ['common_prefix_valid', 'alice_branch_valid', 'bob_branch_valid',
            'alice_before', 'bob_after_reorg', 'both_spends_rejected', 'work_increased']:
    assert data[key] is True, (key, data[key])
assert data['alice_after_reorg'] is False
assert 'synthetic' in data['model_scope']
print('Passed: SHA256 padding and genesis vectors, 100-block maturity, conflicting spends and reorganization')


# keep: This test checks policy metadata. Proof-body replay is exercised by the CLI
# rejection suite and the whole-library validator; repeating Bitcoin's full
# dependency replay for each policy previously exceeded this test's deadline.
def policy(*args):
    return subprocess.run([sys.executable, 'scripts/dovetail.py', 'inspect',
        'protocols/bitcoin-consensus.json', '--json', '--strict-assumptions', *args],
        cwd=ROOT, text=True, capture_output=True, timeout=120)

for claim, package, premise in [
    ('deployment/utxo-supply-cap', 'node-evaluator-realization', 'execution/verified-node-evaluator'),
    ('deployment/conditional-catchup-bound', 'isolated-minority-mining-model',
     'mining/isolated-iid-fixed-difficulty-race')]:
    accepted = policy('--claim', claim, '--allow-package', package)
    assert accepted.returncode == 0, accepted.stdout + accepted.stderr
    report = json.loads(accepted.stdout)
    assert report['status'] == 'inspected'
    assert report['proof_body_status'] == 'not-replayed'
    assert report['requirement_count'] == 71
    rejected = policy('--claim', claim, '--allow-package', package, '--ban-assumption', premise)
    assert rejected.returncode != 0, rejected.stdout
    assert premise in rejected.stdout + rejected.stderr
print('Passed: independent node and mining assumption policies accept their package and reject a banned premise')
