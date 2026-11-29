"""Exercise the docstring baseline through the CLI and real Git history, without building Lean."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class DocstringBaselineTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "scripts").mkdir()
        shutil.copyfile(ROOT / "scripts/lint.py", self.root / "scripts/lint.py")
        self.source = self.root / "Example.lean"
        self.source.write_text("theorem first : True := .intro\ntheorem second : True := .intro\n")
        self.baseline = self.root / "lint-baseline.txt"
        self.baseline.write_text("Example.lean:first\nExample.lean:second\n")
        self.git("init", "--quiet")
        self.commit()
        self.base = self.git("rev-parse", "HEAD").stdout.strip()

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True, text=True)

    def commit(self):
        self.git("add", ".")
        self.git("-c", "user.name=Lint tests", "-c", "user.email=lint@example.invalid",
                 "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "--quiet", "-m", "fixture")

    def lint(self, *args):
        return subprocess.run([sys.executable, "scripts/lint.py", "--comments-only", *args],
                              cwd=self.root, capture_output=True, text=True)

    def add_theorem(self):
        self.source.write_text(self.source.read_text() + "theorem added : True := .intro\n")

    def document_first(self):
        self.source.write_text("/-- The first proposition holds. -/\n" + self.source.read_text())

    def test_existing_exemptions_pass(self):
        result = self.lint()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_new_undocumented_theorem_fails(self):
        self.add_theorem()
        result = self.lint()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Example.lean:added: public theorem without a docstring", result.stdout)

    def test_adding_an_exemption_fails_against_head(self):
        self.add_theorem()
        self.baseline.write_text(self.baseline.read_text() + "Example.lean:added\n")
        result = self.lint()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Example.lean:added: new lint-baseline.txt exemption", result.stdout)

    def test_committed_exemption_fails_against_pr_base(self):
        self.add_theorem()
        self.baseline.write_text(self.baseline.read_text() + "Example.lean:added\n")
        self.commit()
        result = self.lint("--baseline-ref", self.base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("Example.lean:added: new lint-baseline.txt exemption", result.stdout)

    def test_swapping_exemptions_fails_even_when_the_count_is_unchanged(self):
        self.document_first()
        self.add_theorem()
        self.baseline.write_text("Example.lean:second\nExample.lean:added\n")
        result = self.lint()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Example.lean:added: new lint-baseline.txt exemption", result.stdout)

    def test_documenting_a_theorem_allows_removing_its_exemption(self):
        self.document_first()
        self.baseline.write_text("Example.lean:second\n")
        result = self.lint()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_refresh_removes_stale_entries(self):
        self.document_first()
        stale = self.lint()
        self.assertEqual(stale.returncode, 1)
        self.assertIn("documented or gone", stale.stdout)
        result = self.lint("--write-baseline")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.baseline.read_text(), "Example.lean:second\n")
        self.assertEqual(self.lint().returncode, 0)

    def test_refresh_refuses_new_undocumented_theorems_without_writing(self):
        self.document_first()
        self.add_theorem()
        before = self.baseline.read_bytes()
        result = self.lint("--write-baseline")
        self.assertEqual(result.returncode, 1)
        self.assertIn("public theorem without a docstring", result.stdout)
        self.assertEqual(self.baseline.read_bytes(), before)

    def test_refresh_refuses_new_exemptions_without_writing(self):
        self.add_theorem()
        self.baseline.write_text(self.baseline.read_text() + "Example.lean:added\n")
        before = self.baseline.read_bytes()
        result = self.lint("--write-baseline")
        self.assertEqual(result.returncode, 1)
        self.assertIn("new lint-baseline.txt exemption", result.stdout)
        self.assertEqual(self.baseline.read_bytes(), before)

    def test_unknown_base_ref_fails_without_writing(self):
        self.document_first()
        before = self.baseline.read_bytes()
        result = self.lint("--write-baseline", "--baseline-ref", "missing-ref")
        self.assertEqual(result.returncode, 1)
        self.assertIn("cannot resolve baseline ref", result.stdout)
        self.assertEqual(self.baseline.read_bytes(), before)

    def test_base_without_a_baseline_fails(self):
        self.baseline.unlink()
        self.commit()
        result = self.lint()
        self.assertEqual(result.returncode, 1)
        self.assertIn("cannot read baseline", result.stdout)


if __name__ == "__main__":
    unittest.main()
