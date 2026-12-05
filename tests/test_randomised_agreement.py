"""Compiled round of randomised agreement, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/randomised-agreement.json"
NETWORK = "synchronous-network"
FAULTS = "bounded-faults"
COIN = "fair-coin"


class RandomisedAgreementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/randomised-agreement-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_a_unanimous_round_decides_whatever_the_coin(self):
        unanimous = self.demo["unanimous"]
        self.assertEqual(unanimous["decides"], [True] * 4)
        self.assertEqual(unanimous["holds_if_coin_false"], [True] * 4)
        self.assertEqual(unanimous["holds_if_coin_true"], [True] * 4)

    def test_lost_proposals_leave_a_process_to_the_coin(self):
        lost = self.demo["lost_to_first"]
        self.assertEqual(lost["decides"], [None, True, True, True])
        self.assertEqual(lost["holds_if_coin_false"], [False, True, True, True])

    def test_two_deviators_make_two_followers_decide_differently(self):
        self.assertEqual(self.demo["two_deviators_propose"], [True, False])
        self.assertEqual(self.demo["two_deviators"]["decides"][:2], [True, False])

    def test_one_deviator_keeps_the_followers_split_against_a_coin_at_false(self):
        self.assertEqual(self.demo["split_followers_propose"], [True, None, None])
        kept = self.demo["split_kept"]
        self.assertEqual(kept["decides"], [None] * 4)
        self.assertEqual(kept["holds_if_coin_false"][:3], [True, True, False])
        self.assertEqual(kept["holds_if_coin_true"], [True] * 4)

    def test_one_deviator_can_side_or_leave_the_round_to_the_coin(self):
        self.assertEqual(self.demo["siding"]["decides"], [True] * 4)
        left = self.demo["left_to_the_coin"]
        self.assertEqual(left["decides"], [None] * 4)
        self.assertEqual(left["holds_if_coin_false"], [False] * 4)
        self.assertEqual(left["holds_if_coin_true"], [True] * 4)

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_agreement_requires_no_coin(self):
        result = self.check_policy(
            "--claim", "deployment/no-two-processes-decide-differently-in-the-round",
            "--allow-package", NETWORK, "--allow-package", FAULTS,
            "--ban-assumption", "coin/each-value-at-least-a-half")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_validity_requires_no_coin(self):
        result = self.check_policy(
            "--claim", "deployment/followers-that-hold-one-bit-have-it-decided-in-the-round",
            "--allow-package", NETWORK, "--allow-package", FAULTS,
            "--ban-assumption", "coin/each-value-at-least-a-half")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_coin_rejects_the_probability_of_agreement(self):
        result = self.check_policy(
            "--claim", "deployment/the-round-ends-in-agreement-with-probability-a-half",
            "--allow-package", NETWORK, "--allow-package", FAULTS, "--allow-package", COIN,
            "--ban-assumption", "coin/each-value-at-least-a-half")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("coin/each-value-at-least-a-half", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
