"""Compiled Schelling-point oracle vote, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/schelling-oracle.json"
STAKE = "collected-stake"
PROMISE = "kept-promise"
KNOWLEDGE = "informed-voters"


class SchellingOracleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/schelling-oracle-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_agreement_earns_the_reward_true_or_not(self):
        self.assertEqual(self.demo["voters"], 5)
        self.assertFalse(self.demo["target"])
        for name in ("specified", "guarded", "unslashed", "unpaid"):
            self.assertEqual(self.demo[name]["truthful_pay"], 1)
            self.assertEqual(self.demo[name]["all_target_pay"], 1)
            self.assertEqual(self.demo[name]["briber_cost_all_target"], 0)
        self.assertFalse(self.demo["all_target_result"])

    def test_a_promise_above_the_threshold_buys_a_lone_vote(self):
        specified = self.demo["specified"]
        self.assertGreater(specified["promised"], specified["reward"] + specified["slashed"])
        self.assertEqual(specified["lone_target_vote_pay"], 2)
        self.assertGreater(specified["lone_target_vote_pay"], specified["truthful_pay"])
        self.assertEqual(specified["briber_cost_lone"], 3)

    def test_a_collected_stake_that_covers_the_promise_resists(self):
        guarded = self.demo["guarded"]
        self.assertLessEqual(guarded["paid"], guarded["reward"] + guarded["posted_stake"])
        self.assertEqual(guarded["lone_target_vote_pay"], 0)
        self.assertLessEqual(guarded["lone_target_vote_pay"], guarded["truthful_pay"])

    def test_an_uncollected_stake_does_not_resist(self):
        unslashed = self.demo["unslashed"]
        self.assertLessEqual(unslashed["paid"],
                             unslashed["reward"] + unslashed["posted_stake"])
        self.assertEqual(unslashed["slashed"], 0)
        self.assertEqual(unslashed["lone_target_vote_pay"], 3)

    def test_an_unkept_promise_buys_nothing(self):
        unpaid = self.demo["unpaid"]
        self.assertEqual((unpaid["promised"], unpaid["paid"]), (3, 0))
        self.assertEqual(unpaid["lone_target_vote_pay"], -1)
        self.assertEqual(unpaid["briber_cost_lone"], 0)

    def test_honest_votes_follow_what_the_voters_believe(self):
        self.assertEqual(self.demo["informed_votes"], [True] * 5)
        self.assertTrue(self.demo["informed_result"])
        self.assertEqual(self.demo["mistaken_votes"], [True, True, False, False, False])
        self.assertFalse(self.demo["mistaken_result"])

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_resistance_requires_only_the_stake(self):
        result = self.check_policy(
            "--claim", "deployment/a-payment-within-the-reward-and-the-posted-stake-buys-nothing",
            "--allow-package", STAKE,
            "--ban-assumption", "bribe/paid-as-promised",
            "--ban-assumption", "voters/know-the-answer")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_takeover_requires_only_the_promise(self):
        result = self.check_policy(
            "--claim",
            "deployment/a-kept-promise-of-the-reward-and-the-stake-makes-the-target-dominant",
            "--allow-package", PROMISE,
            "--ban-assumption", "stake/collected-as-posted",
            "--ban-assumption", "voters/know-the-answer")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_knowledge_rejects_the_true_answer(self):
        result = self.check_policy(
            "--claim", "deployment/honest-votes-give-the-true-answer-and-earn-the-reward",
            "--allow-package", KNOWLEDGE,
            "--ban-assumption", "voters/know-the-answer")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("voters/know-the-answer", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
