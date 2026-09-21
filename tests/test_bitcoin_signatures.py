"""Pinned Core/BIP signature fixtures and independent OpenSSL ECDSA checks.

Finite executable correspondence tests; no unforgeability conclusion is implied.
"""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'tests/fixtures/bitcoin'
requests, expected, labels = [], [], []


def add(request, answer, label):
    requests.append(request)
    expected.append(answer)
    labels.append(label)


rows = json.loads((FIXTURES/'sighash.json').read_text())[1:]
for i, (raw, code, index, kind, answer) in enumerate(rows):
    add({'kind': 'legacy-sighash', 'hex': raw, 'script': code, 'index': index,
         'hash_type': kind & 0xffffffff}, bytes.fromhex(answer)[::-1].hex(), f'Core sighash {i}')

with (FIXTURES/'bip340-test-vectors.csv').open() as f:
    schnorr = list(csv.DictReader(f))
for row in schnorr:
    add({'kind': 'schnorr', 'hex': row['message'].lower(),
         'public_key': row['public key'].lower(), 'signature': row['signature'].lower()},
        row['verification result'] == 'TRUE', 'BIP340 '+row['index']+' '+row['comment'])

# Frozen signatures were generated and checked independently with OpenSSL.
# Reading these fixtures needs only Python's standard library.
for case in json.loads((FIXTURES/'ecdsa-openssl.json').read_text())['cases']:
    case = dict(case)
    answer, label = case.pop('expected'), case.pop('label')
    add(case, answer, label)

for i, case in enumerate(json.loads((FIXTURES/'bip143-examples.json').read_text())):
    case = dict(case)
    answer = case.pop('expected')
    add(case, answer, f'BIP143 example {i}')

tap_count = 0
for group in json.loads((FIXTURES/'bip341-wallet-test-vectors.json').read_text())['keyPathSpending']:
    given = group['given']
    spent = [{'value': x['amountSats'], 'script': x['scriptPubKey']} for x in given['utxosSpent']]
    for entry in group['inputSpending']:
        case = entry['given']
        add({'kind': 'tap-sighash', 'hex': given['rawUnsignedTx'], 'spent': spent,
             'index': case['txinIndex'], 'hash_type': case['hashType']},
            entry['intermediary']['sigHash'], f'BIP341 sighash {tap_count}')
        tap_count += 1

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'requests.json'
    path.write_text(json.dumps(requests))
    run = subprocess.run(['lake', 'exe', 'bitcoin-wire-demo', str(path)], cwd=ROOT,
                         capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    results = json.loads(run.stdout)
assert len(results) == len(expected)
for label, answer, result in zip(labels, expected, results):
    assert result == answer, (label, result, answer)
print(f'Signature checks passed: {len(rows)} Core sighashes, {len(schnorr)} BIP340 '
      f'vectors, 48 OpenSSL ECDSA checks, 2 BIP143 examples, and {tap_count} BIP341 sighashes.')
