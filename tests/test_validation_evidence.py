"""Evidence integrity and failure cases; these tests never invoke Lean."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import validation_evidence as evidence


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.root = self.base / 'repo'
        (self.root / 'scripts').mkdir(parents=True)
        for name in ('dovetail.py', 'kernel_replay.py', 'lean_run.py', 'specification.py'):
            (self.root / 'scripts' / name).write_text('# fixture, never executed\n')
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.34.1\n')
        (self.root / 'lake-manifest.json').write_text('{}\n')
        (self.root / 'Example.lean').write_text('def example : Nat := 1\n')
        (self.root / '.gitignore').write_text('Ignored.lean\n')
        subprocess.run(['git', 'init', '-q', str(self.root)], check=True, capture_output=True)
        subprocess.run(['git', 'add', '.'], cwd=self.root, check=True, capture_output=True)
        subprocess.run(['git', '-c', 'user.name=Evidence Test', '-c', 'user.email=test@example.invalid',
                        'commit', '-qm', 'fixture'], cwd=self.root, check=True, capture_output=True)
        self.addCleanup(patch.stopall)
        patch.object(evidence, 'ROOT', self.root).start()
        patch.object(evidence.dovetail, 'ROOT', self.root).start()
        self.output = self.base / 'evidence'

    def checks(self, recorder, profile='core'):
        result = recorder.run([sys.executable, '-c', 'print("fixture command")'])
        self.assertEqual(result.returncode, 0)
        for check in evidence.REQUIRED[profile]:
            recorder.passed(check)

    def successful(self, profile='core'):
        with evidence.Evidence(self.output, profile) as recorder:
            self.checks(recorder, profile)
        return evidence.verify(self.output)

    def read(self):
        return json.loads((self.output / 'receipt.json').read_text())

    def replace_receipt(self, receipt):
        data = evidence.encoded(receipt)
        (self.output / 'receipt.json').write_bytes(data)
        (self.output / 'receipt.sha256').write_text(evidence.sha256(data) + '\n')

    def test_core_does_not_claim_replay_or_human_review(self):
        receipt = self.successful()
        self.assertTrue(receipt['source']['inputs_match_commit'])
        self.assertEqual(receipt['checks']['kernel_replay']['status'], 'not_run')
        self.assertEqual(receipt['checks']['protocol_certificates']['status'], 'not_run')
        self.assertEqual(receipt['human_semantic_review'], 'not_assessed')
        evidence.verify(self.output, against_worktree=True, expected_commit=receipt['source']['commit'])

    def test_full_profile_cannot_succeed_without_replay_and_certificates(self):
        with self.assertRaisesRegex(ValueError, 'required checks'):
            with evidence.Evidence(self.output, 'full') as recorder:
                self.checks(recorder)
        self.assertEqual(self.read()['status'], 'failed')

    def test_full_receipt_binds_protocol_reports_to_source_and_replay(self):
        with evidence.Evidence(self.output, 'full') as recorder:
            self.checks(recorder, 'full')
            source = recorder.source['inputs']['proof_source_sha256']
            kernel = {'status': 'verified', 'modules': 1, 'unique_declaration_names': 1}
            recorder.passed('kernel_replay', kernel)
            recorder.artifact('protocol-reports.json', evidence.encoded([{
                'status': 'verified', 'requirement_count': 1,
                'source_sha256': source, 'library_kernel_replay': kernel}]))
            recorder.passed('protocol_certificates', {'manifests': 1, 'requirements': 1,
                                                    'source_sha256': source})
        evidence.verify(self.output)
        receipt = self.read()
        receipt['checks']['kernel_replay']['details']['modules'] = 2
        self.replace_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'source and replay'):
            evidence.verify(self.output)

    def test_command_failure_is_recorded_and_cannot_be_promoted(self):
        with self.assertRaisesRegex(ValueError, 'successful command'):
            with evidence.Evidence(self.output, 'core') as recorder:
                recorder.run([sys.executable, '-c', 'raise SystemExit(7)'])
                recorder.passed('metadata')
        receipt = self.read()
        self.assertEqual(receipt['commands'][0]['exit_code'], 7)
        with self.assertRaisesRegex(ValueError, 'did not pass'):
            evidence.verify(self.output)

    def test_source_mutation_during_run_fails_closed(self):
        with self.assertRaisesRegex(ValueError, 'inputs changed'):
            with evidence.Evidence(self.output, 'core') as recorder:
                self.checks(recorder)
                (self.root / 'Example.lean').write_text('def example := 2\n')
        self.assertFalse(self.read()['source_stable'])

    def test_new_untracked_input_changes_fingerprint(self):
        self.successful()
        (self.root / 'new.json').write_text('{}\n')
        with self.assertRaisesRegex(ValueError, 'stale'):
            evidence.verify(self.output, against_worktree=True)

    def test_ignored_lean_input_is_not_hidden_by_gitignore(self):
        self.successful()
        (self.root / 'Ignored.lean').write_text('def hidden := 1\n')
        with self.assertRaisesRegex(ValueError, 'stale'):
            evidence.verify(self.output, against_worktree=True)
        self.assertFalse(evidence.snapshot()['inputs_match_commit'])

    def test_dirty_run_is_bound_to_bytes_not_claimed_as_commit(self):
        (self.root / 'Example.lean').write_text('def example := 2\n')
        receipt = self.successful()
        self.assertFalse(receipt['source']['inputs_match_commit'])
        with self.assertRaisesRegex(ValueError, 'expected commit'):
            evidence.verify(self.output, expected_commit=receipt['source']['commit'])

    def test_ci_requires_clean_inputs(self):
        (self.root / 'new.json').write_text('{}\n')
        with self.assertRaisesRegex(ValueError, 'match the recorded commit'):
            with evidence.Evidence(self.output, 'core') as recorder:
                recorder.require_clean()
        self.assertEqual(self.read()['status'], 'failed')

    def test_assume_unchanged_cannot_hide_modified_inputs(self):
        subprocess.run(['git', 'update-index', '--assume-unchanged', 'Example.lean'],
                       cwd=self.root, check=True, capture_output=True)
        (self.root / 'Example.lean').write_text('def example := 2\n')
        self.assertEqual(evidence.git('diff', '--name-only', 'HEAD'), '')
        self.assertFalse(evidence.snapshot()['inputs_match_commit'])
        with self.assertRaisesRegex(ValueError, 'match the recorded commit'):
            with evidence.Evidence(self.output, 'core') as recorder:
                recorder.require_clean()

    def test_skip_worktree_cannot_hide_modified_inputs(self):
        subprocess.run(['git', 'update-index', '--skip-worktree', 'Example.lean'],
                       cwd=self.root, check=True, capture_output=True)
        (self.root / 'Example.lean').write_text('def example := 2\n')
        self.assertEqual(evidence.git('diff', '--name-only', 'HEAD'), '')
        self.assertFalse(evidence.snapshot()['inputs_match_commit'])

    def test_ignored_mode_changes_do_not_match_commit(self):
        subprocess.run(['git', 'config', 'core.fileMode', 'false'],
                       cwd=self.root, check=True, capture_output=True)
        (self.root / 'Example.lean').chmod(0o755)
        self.assertEqual(evidence.git('diff', '--name-only', 'HEAD'), '')
        self.assertFalse(evidence.snapshot()['inputs_match_commit'])

    def test_ci_rejects_mismatched_checkout_identity(self):
        with patch.dict('os.environ', {'GITHUB_SHA': '0' * 40}):
            with self.assertRaisesRegex(ValueError, 'GITHUB_SHA'):
                with evidence.Evidence(self.output, 'core') as recorder:
                    recorder.require_clean()

    def test_empty_expected_commit_cannot_disable_identity_check(self):
        self.successful()
        with self.assertRaisesRegex(ValueError, 'full hexadecimal'):
            evidence.verify(self.output, expected_commit='')

    def test_missing_executable_leaves_failed_command_record(self):
        with self.assertRaises(FileNotFoundError):
            with evidence.Evidence(self.output, 'core') as recorder:
                recorder.run([str(self.base / 'missing-executable')])
        receipt = self.read()
        self.assertEqual(receipt['status'], 'failed')
        self.assertIsNone(receipt['commands'][0]['exit_code'])

    def test_core_cannot_be_relabelled_as_replay(self):
        receipt = self.successful()
        receipt['checks']['kernel_replay'] = {'status': 'passed', 'command_id': 1}
        self.replace_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'outside this profile'):
            evidence.verify(self.output)

    def test_artifact_path_cannot_escape_the_evidence_directory(self):
        receipt = self.successful()
        receipt['artifacts']['../outside'] = '0' * 64
        self.replace_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'artifact path'):
            evidence.verify(self.output)

    def test_existing_evidence_is_never_overwritten(self):
        self.successful()
        original = (self.output / 'receipt.json').read_bytes()
        with self.assertRaises(FileExistsError):
            evidence.Evidence(self.output, 'core')
        self.assertEqual((self.output / 'receipt.json').read_bytes(), original)

    def test_changed_log_is_rejected(self):
        receipt = self.successful()
        (self.output / receipt['commands'][0]['log']).write_text('altered\n')
        with self.assertRaisesRegex(ValueError, 'artifact checksum mismatch'):
            evidence.verify(self.output)

    def test_changed_receipt_is_rejected(self):
        self.successful()
        path = self.output / 'receipt.json'
        path.write_text(path.read_text().replace('not_assessed', 'passed'))
        with self.assertRaisesRegex(ValueError, 'Receipt checksum mismatch'):
            evidence.verify(self.output)

    def test_generated_reports_are_outputs_not_inputs(self):
        self.successful()
        (self.root / 'review').mkdir()
        (self.root / 'review/kernel.txt').write_text('new generated output\n')
        evidence.verify(self.output, against_worktree=True)

    def test_refreshed_manifest_preserves_evidence_but_cannot_hide_source_changes(self):
        manifest = self.root / 'source-manifest.sha256'
        manifest.write_text('initial checksums\n')
        self.successful()
        (self.root / 'review').mkdir()
        (self.root / 'review/kernel.txt').write_text('new generated output\n')
        manifest.write_text('refreshed report checksums\n')
        evidence.verify(self.output, against_worktree=True)
        (self.root / 'Example.lean').write_text('def example := 2\n')
        manifest.write_text('refreshed source and report checksums\n')
        with self.assertRaisesRegex(ValueError, 'stale'):
            evidence.verify(self.output, against_worktree=True)
        self.assertFalse(evidence.snapshot()['inputs_match_commit'])

    def test_evidence_inside_checkout_is_rejected(self):
        with self.assertRaisesRegex(ValueError, 'outside the source checkout'):
            evidence.Evidence(self.root / 'evidence', 'core')

    def test_machine_check_cannot_set_human_review(self):
        with self.assertRaisesRegex(ValueError, 'Unknown automated check'):
            with evidence.Evidence(self.output, 'core') as recorder:
                self.checks(recorder)
                recorder.passed('human_semantic_review')


if __name__ == '__main__':
    unittest.main()
