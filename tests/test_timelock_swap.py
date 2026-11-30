"""Compiled hashed timelock locks, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/timelock-swap.json"
LOCKS = "sound-locks"
HASH = "one-way-hash"
COLLATERAL = "enforced-collateral"


class TimelockSwapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/timelock-swap-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_play_along_each_price_path(self):
        paths = {tuple(path["rises"]): path for path in self.demo["paths"]}
        self.assertEqual(len(paths), 4)
        self.assertEqual({rises: path["price"] for rises, path in paths.items()},
                         {(True, True): 144, (True, False): 96, (False, True): 96,
                          (False, False): 64})
        for rises, path in paths.items():
            self.assertEqual(path["honest"], [True, True, True])
            walked = [True, False, False] if rises == (False, False) else [True, True, True]
            self.assertEqual(path["walk_away_after_two_falls"], walked)

    def test_sample_locks_recover_the_outcomes(self):
        self.assertEqual(self.demo["order"], ["initiator_lock", "participant_lock"])
        self.assertEqual(self.demo["complete"], ["claimed", "claimed"])
        self.assertEqual(self.demo["abandon"], ["refunded", "refunded"])
        self.assertEqual(self.demo["late_claim"][1], "held")
        self.assertEqual(self.demo["wrong_secret"][1], "held")

    def test_sample_locks_refuse_the_three_attacks(self):
        self.assertEqual(self.demo["keep_both_same_hash"], ["claimed", "claimed"])
        self.assertEqual(self.demo["refund_then_take_ordered"], ["held", "held"])
        self.assertEqual(self.demo["candidate_secret_refused"], ["held", "empty"])

    def test_different_hashes_leave_the_initiator_with_both(self):
        self.assertEqual(self.demo["keep_both_different_hashes"], ["refunded", "claimed"])

    def test_reversed_deadlines_leave_the_initiator_with_both(self):
        self.assertEqual(self.demo["refund_then_take_reversed"], ["refunded", "claimed"])

    def test_found_secret_takes_the_initiators_tokens(self):
        self.assertEqual(self.demo["found_secret_accepted"], ["claimed", "empty"])

    def test_uncollected_collateral_makes_walking_away_pay(self):
        collateral = self.demo["collateral"]
        self.assertEqual(collateral["lowest_price"], 64)
        self.assertEqual(collateral["complete_at_lowest_price"], 80)
        self.assertEqual(collateral["walk_away_when_collected"], 80)
        self.assertEqual(collateral["walk_away_when_not_collected"], 100)

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_initiator_claim_requires_only_the_hash(self):
        result = self.check_policy(
            "--claim", "deployment/no-claim-on-the-initiators-lock-with-a-secret-not-shown",
            "--allow-package", HASH,
            "--ban-assumption", "locks/same-hash",
            "--ban-assumption", "collateral/collected-as-posted")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_public_secret_requires_no_deadline_order(self):
        result = self.check_policy(
            "--claim", "deployment/the-secret-that-took-one-lock-is-public-and-opens-the-other",
            "--allow-package", LOCKS,
            "--ban-assumption", "deadlines/participants-lock-expires-first",
            "--ban-assumption", "hash/no-secret-before-it-is-shown")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_collateral_claim_requires_nothing_about_the_locks(self):
        result = self.check_policy(
            "--claim", "deployment/posted-collateral-keeps-the-initiator-from-walking-away",
            "--allow-package", COLLATERAL,
            "--ban-assumption", "locks/same-hash",
            "--ban-assumption", "hash/no-secret-before-it-is-shown")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_deadline_order_rejects_the_participants_claim(self):
        result = self.check_policy(
            "--claim", "deployment/the-initiators-claim-enables-the-participants-claim",
            "--allow-package", LOCKS,
            "--ban-assumption", "deadlines/participants-lock-expires-first")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("deadlines/participants-lock-expires-first",
                      result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
