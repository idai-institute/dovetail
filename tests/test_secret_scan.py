"""Exercise the real scanner: the public-vector exception must stay narrow."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCANNER = os.environ.get('GITLEAKS_BIN') or shutil.which('gitleaks')
FIXTURE = Path('tests/fixtures/bitcoin/bip341-wallet-test-vectors.json')


def public_key(value):
    if isinstance(value, dict):
        if 'internalPrivkey' in value:
            return value['internalPrivkey']
        values = value.values()
    elif isinstance(value, list):
        values = value
    else:
        return None
    return next((key for item in values if (key := public_key(item))), None)


class SecretScanTests(unittest.TestCase):
    def scan(self, path, value, *, text=None):
        with tempfile.TemporaryDirectory(prefix='dovetail-secret-test-') as tmp:
            directory = Path(tmp)
            target = directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text if text is not None else json.dumps({'internalPrivkey': value}))
            result = subprocess.run([SCANNER, 'dir', '--no-banner', '--redact=100',
                                     '--config', str(ROOT / '.gitleaks.toml'), str(directory)],
                                    capture_output=True, text=True)
            self.assertIn(result.returncode, (0, 1), result.stderr)
            return result.returncode

    def test_exact_public_vector_is_allowed(self):
        key = public_key(json.loads((ROOT / FIXTURE).read_text()))
        self.assertIsNotNone(key)
        self.assertEqual(self.scan(FIXTURE, key), 0)

    def test_new_key_in_same_fixture_is_rejected(self):
        key = hashlib.sha256(b'dovetail synthetic scanner regression').hexdigest()
        self.assertEqual(self.scan(FIXTURE, key), 1)

    def test_public_value_elsewhere_is_not_blanket_ignored(self):
        key = public_key(json.loads((ROOT / FIXTURE).read_text()))
        self.assertEqual(self.scan(Path('config.json'), key), 1)

    def test_documented_probe_path_is_allowed_in_original_and_moved_log(self):
        for path in ('eval/sats/NIGHT_LOG.md', 'exchange/eval/sats/NIGHT_LOG.md'):
            with self.subTest(path=path):
                self.assertEqual(self.scan(Path(path), None,
                    text='a probe (27k tokens, `runs/sats/x6/probe`)'), 0)

    def test_probe_exception_does_not_hide_keys_in_log(self):
        key = hashlib.sha256(b'dovetail synthetic log regression').hexdigest()
        self.assertEqual(self.scan(Path('exchange/eval/sats/NIGHT_LOG.md'), key), 1)

    def test_probe_path_elsewhere_is_not_ignored(self):
        self.assertEqual(self.scan(Path('config.md'), None,
            text='a probe (27k tokens, `runs/sats/x6/probe`)'), 1)


if __name__ == '__main__':
    if not SCANNER:
        raise SystemExit('Install Gitleaks 8.30.1 or set GITLEAKS_BIN to its executable.')
    unittest.main()
