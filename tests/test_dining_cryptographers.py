"""Compiled dining-cryptographers round, boundaries, aggregation and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/dining-cryptographers.json"
INSTALLATION = "conforming-installation"
COINS = "fair-coins"
BROADCAST = "agreed-broadcast"


class DiningCryptographersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/dining-cryptographers-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_round_reveals_only_whether_someone_paid(self):
        rounds = {entry["payer"]: entry for entry in self.demo["rounds"]}
        self.assertEqual(self.demo["coins"], [True, False, True])
        self.assertEqual(rounds["nobody"]["announcements"], [False, True, True])
        self.assertEqual(rounds["first"]["announcements"], [True, True, True])
        self.assertEqual(rounds["second"]["announcements"], [False, False, True])
        self.assertEqual(rounds["third"]["announcements"], [False, True, False])
        self.assertEqual(rounds["nobody"]["parity_received"], [False] * 3)
        for payer in ("first", "second", "third"):
            self.assertEqual(rounds[payer]["parity_received"], [True] * 3)

    def test_specified_installation_on_every_payer_and_coin_assignment(self):
        self.assertEqual(self.demo["specified_conforming_runs"], 32)
        self.assertEqual(self.demo["specified_correct_results"], 32)

    def test_last_speaker_cancels_the_result(self):
        cancelled = self.demo["last_speaker_cancels"]
        self.assertEqual(cancelled["payer"], "first")
        self.assertEqual(cancelled["announcements"], [True, True, False])
        self.assertEqual(cancelled["parity_received"], [False] * 3)
        self.assertEqual(self.demo["last_speaker_correct_results"], 8)

    def test_fair_coins_hide_the_payer_and_a_biased_coin_does_not(self):
        self.assertEqual(self.demo["fair_counts"], [1, 1])
        self.assertEqual(self.demo["biased_counts"], [3, 1])

    def test_false_announcement_is_an_honest_run_with_another_payer(self):
        false = self.demo["false_announcement"]
        self.assertEqual(false["announcements"], [False, True, False])
        self.assertIs(false["parity"], True)
        self.assertIs(false["same_as_honest_run_with_third_paying"], True)

    def test_aggregation_and_dropout(self):
        aggregation = self.demo["aggregation"]
        updates = aggregation["updates"]
        expected = [sum(update[c] for update in updates) % 17 for c in range(2)]
        self.assertEqual(expected, [7, 11])
        self.assertEqual(aggregation["sum_of_updates"], expected)
        self.assertEqual(aggregation["server_sum"], expected)
        self.assertEqual(aggregation["sent"], [[2, 13], [8, 10], [3, 3], [11, 2]])
        for sent, update in zip(aggregation["sent"], updates):
            self.assertTrue(all(a != b for a, b in zip(sent, update)))
        self.assertEqual(aggregation["dropout_sum_of_updates"], [3, 7])
        self.assertEqual(aggregation["dropout_server_sum"], [13, 9])

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_result_requires_no_coin_law(self):
        result = self.check_policy("--claim", "deployment/every-party-learns-whether-someone-paid",
                                   "--allow-package", INSTALLATION, "--allow-package", BROADCAST,
                                   "--ban-assumption", "coins/uniform-and-independent")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_arena_law_requires_no_broadcast(self):
        result = self.check_policy("--claim", "deployment/table-has-the-arena-law",
                                   "--allow-package", INSTALLATION, "--allow-package", COINS,
                                   "--ban-assumption", "broadcast/transcript-agreement")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_coin_law_rejects_anonymity(self):
        result = self.check_policy("--claim", "deployment/non-payer-cannot-tell-which-other-paid",
                                   "--allow-package", INSTALLATION, "--allow-package", COINS,
                                   "--allow-package", BROADCAST,
                                   "--ban-assumption", "coins/uniform-and-independent")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("coins/uniform-and-independent", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
