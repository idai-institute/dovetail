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
PLEDGE = "enforced-pledge"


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

    def test_completing_at_ninety_two_is_better_for_both(self):
        refinement = self.demo["refinement"]
        self.assertEqual(refinement["original_initiator_gain"], [30, 1])
        self.assertEqual(refinement["original_participant"], [439, 4])
        self.assertEqual(refinement["settled_initiator_gain"], [33, 1])
        self.assertEqual(refinement["settled_participant"], [115, 1])

    def test_the_pledge_is_what_keeps_the_participant_locking(self):
        refinement = self.demo["refinement"]
        self.assertEqual(refinement["lock_after_a_rise"], [115, 1])
        self.assertEqual(refinement["keep_after_a_rise_pledge_collected"], [115, 1])
        self.assertEqual(refinement["keep_after_a_rise_pledge_not_collected"], [120, 1])

    def test_collateral_alone_at_a_lower_rate_is_better_for_both(self):
        only = self.demo["collateral_only"]
        self.assertEqual(only["original_initiator_gain"], [30, 1])
        self.assertEqual(only["original_participant"], [227, 2])
        self.assertEqual(only["secured_initiator_gain"], [31, 1])
        self.assertEqual(only["secured_participant"], [611, 5])
        # After a rise the participant locks with no pledge: 122.2 against 120.
        self.assertEqual(only["lock_after_a_rise"], [611, 5])
        self.assertEqual(only["keep_after_a_rise"], [120, 1])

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


    def test_pledge_claim_requires_nothing_about_the_collateral(self):
        result = self.check_policy(
            "--claim", "deployment/posted-pledge-keeps-the-participant-locking",
            "--allow-package", PLEDGE,
            "--ban-assumption", "collateral/collected-as-posted",
            "--ban-assumption", "locks/same-hash")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_completing_requires_both_deposits_enforced(self):
        claim = "deployment/posted-collateral-and-pledge-make-each-decision-of-completing-right"
        result = self.check_policy(
            "--claim", claim, "--allow-package", COLLATERAL, "--allow-package", PLEDGE,
            "--ban-assumption", "locks/same-hash")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.check_policy(
            "--claim", claim, "--allow-package", COLLATERAL, "--allow-package", PLEDGE,
            "--ban-assumption", "pledge/collected-as-posted")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("pledge/collected-as-posted", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
