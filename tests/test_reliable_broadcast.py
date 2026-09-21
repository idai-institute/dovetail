"""End-to-end attack traces and proof-connected assumption policy regressions."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/reliable-broadcast.json"


class ReliableBroadcastTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/reliable-broadcast-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_honest_source_despite_silent_fault(self):
        self.assertEqual(self.demo["honest_delivery"], [True, True, True, None])
        self.assertEqual(self.demo["honest_transmissions"], 28)

    def test_recovery_after_sender_equivocation(self):
        self.assertEqual(self.demo["first_acceptance"], [None, True, None, None])
        self.assertEqual(self.demo["after_honest_recovery"], [None, True, True, True])
        self.assertIs(self.demo["recovered_node_initial_echo"], False)

    def test_duplicate_flood_cannot_form_quorum(self):
        self.assertEqual(self.demo["duplicate_flood"], [None] * 4)

    def test_excessive_faults_can_fork(self):
        self.assertEqual(self.demo["too_many_faults"], [None, None, True, False])

    def test_removing_relay_breaks_recovery(self):
        self.assertEqual(self.demo["without_ready_relay"], [None, True, None, None])

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_agreement_requires_no_responsiveness(self):
        result = self.check_policy("--claim", "broadcast/agreement",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--ban-assumption", "network/eventual-honest-delivery",
                                   "--ban-assumption", "participants/fair-local-processing",
                                   "--ban-assumption", "sender/honest")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_totality_needs_no_honest_sender(self):
        result = self.check_policy("--claim", "broadcast/totality",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--allow-package", "asynchronous-progress",
                                   "--ban-assumption", "sender/honest")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_delivery_rejects_totality(self):
        result = self.check_policy("--claim", "broadcast/totality",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--allow-package", "asynchronous-progress",
                                   "--ban-assumption", "network/eventual-honest-delivery")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("network/eventual-honest-delivery", result.stdout + result.stderr)

    def test_banned_model_conformance_rejects_agreement(self):
        result = self.check_policy("--claim", "broadcast/agreement",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--ban-assumption", "execution/authenticated-persistent-transitions")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("execution/authenticated-persistent-transitions", result.stdout + result.stderr)

    def test_banned_processing_rejects_totality(self):
        result = self.check_policy("--claim", "broadcast/totality",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--allow-package", "asynchronous-progress",
                                   "--ban-assumption", "participants/fair-local-processing")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("participants/fair-local-processing", result.stdout + result.stderr)

    def test_unconditional_validity_requires_honest_source(self):
        result = self.check_policy("--claim", "broadcast/honest-source-validity",
                                   "--allow-package", "authenticated-resilient-machine",
                                   "--allow-package", "asynchronous-progress",
                                   "--allow-package", "honest-valid-source",
                                   "--ban-assumption", "sender/honest")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("sender/honest", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
