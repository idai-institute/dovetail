"""Independent signed spends through the concrete Script/UTXO realization."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
fixture = json.loads((ROOT / 'tests/fixtures/bitcoin/concrete-spends.json').read_text())
cases = fixture['cases']
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'requests.json'
    path.write_text(json.dumps([case['request'] for case in cases]))
    result = subprocess.run([str(ROOT / '.lake/build/bin/bitcoin-wire-demo'), str(path)],
                            cwd=ROOT, capture_output=True, text=True, timeout=120)
    assert result.returncode == 0, result.stdout + result.stderr
    actual = json.loads(result.stdout)
assert len(actual) == len(cases)
for case, got in zip(cases, actual):
    assert got['accepted'] == case['accepted'], (case['name'], got)
    if case['accepted']:
        assert got['fee'] == case['fee'], (case['name'], got)
        assert got['balance'] == 9000 and got['burned'] == 0, (case['name'], got)
        assert got['replay_rejected'], (case['name'], got)
print(f"Concrete transaction integration passed: {len(cases)} cases; legacy, SegWit and Taproot signatures, "
      'output/amount tampering, fee accounting and spent-output replay rejection.')
