#!/usr/bin/env python3
"""End-to-end sealing/checking of the fixed-interface binary survey request.

Run under scripts/resource_limited_run.py: subprocesses compile and replay Lean.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run(*args, success=True):
    result = subprocess.run([sys.executable, *args], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if success and result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    if not success and result.returncode == 0:
        raise AssertionError('Unexpected acceptance: ' + result.stdout)
    return result


class FixedInterfaceRequestTest(unittest.TestCase):
    def test_seal_check_and_reject_substitution(self):
        with tempfile.TemporaryDirectory() as directory:
            seal = str(Path(directory) / 'request.json')
            sealed = json.loads(run('scripts/specification.py',
                'Dovetail.Requests.BinarySurvey',
                'Dovetail.Requests.BinarySurvey.specification', seal).stdout)
            args = ['scripts/dovetail.py', 'check-request',
                    'docs/examples/binary-survey-request.json', '--model-only', '--json',
                    '--specification', seal, '--specification-sha256', sealed['sha256']]
            report = json.loads(run(*args).stdout)
            self.assertEqual(report['status'], 'verified')
            self.assertTrue(report['request_satisfied'])
            self.assertEqual(report['specification_status'], 'matched')
            self.assertEqual(report['requirement_count'], 1)
            # keep: Independently supplied caller pins cannot be replaced by the candidate.
            wrong_digest = args[:-1] + ['0' * 64]
            self.assertNotEqual(run(*wrong_digest, success=False).returncode, 0)
            # keep: A valid self-declared certificate is insufficient for this sealed request.
            substituted = list(args)
            substituted[2] = 'protocols/use-cases/randomized-response.json'
            self.assertNotEqual(run(*substituted, success=False).returncode, 0)


if __name__ == '__main__':
    unittest.main()
