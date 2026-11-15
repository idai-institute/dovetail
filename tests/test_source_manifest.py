"""Check that a snapshot fails on added tracked files as well as changed bytes."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class SourceManifestTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / 'scripts').mkdir()
        shutil.copyfile(ROOT / 'scripts/source_manifest.py', self.root / 'scripts/source_manifest.py')
        (self.root / 'Existing.lean').write_text('def existing := 1\n')
        subprocess.run(['git', 'init', '--quiet', str(self.root)], check=True, capture_output=True)
        subprocess.run(['git', 'add', '.'], cwd=self.root, check=True, capture_output=True)
        self.assertEqual(self.run_check('--write').returncode, 0)
        self.assertEqual(self.run_check('--check').returncode, 0)

    def run_check(self, mode):
        return subprocess.run([sys.executable, 'scripts/source_manifest.py', mode],
                              cwd=self.root, text=True, capture_output=True)

    def test_new_tracked_module_invalidates_existing_snapshot(self):
        (self.root / 'Added.lean').write_text('def added := 2\n')
        subprocess.run(['git', 'add', 'Added.lean'], cwd=self.root, check=True, capture_output=True)
        result = self.run_check('--check')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('tracked inventory differs', result.stderr)
        self.assertEqual(self.run_check('--write').returncode, 0)
        self.assertEqual(self.run_check('--check').returncode, 0)

    def test_changed_source_invalidates_existing_snapshot(self):
        (self.root / 'Existing.lean').write_text('def existing := 2\n')
        self.assertNotEqual(self.run_check('--check').returncode, 0)


if __name__ == '__main__':
    unittest.main()
