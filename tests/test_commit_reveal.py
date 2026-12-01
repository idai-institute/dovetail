"""Compiled commit-and-reveal beacon round, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/commit-reveal-beacon.json"
COMMITMENTS = "sound-commitments"
ENTROPY = "honest-entropy"
DEPOSIT = "enforced-deposit"
RERUN = "dropped-withholder"


class CommitRevealTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/commit-reveal-beacon-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_revealing_gives_each_output_once(self):
        specified = self.demo["specified"]
        self.assertEqual(self.demo["group_size"], 3)
        self.assertEqual(specified["reveal_outputs"], [1, 2, 0])
        self.assertEqual(sorted(specified["reveal_outputs"]), [0, 1, 2])
        self.assertEqual(specified["reveal_target_hits"], 1)

    def test_withholding_doubles_the_target_and_no_more(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["greedy_outputs"], [0, 2, 0])
        self.assertEqual(specified["greedy_target_hits"], 2)
        self.assertLessEqual(specified["greedy_target_hits"], 2 * specified["reveal_target_hits"])

    def test_enforced_deposit_removes_the_gain(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["posted"], specified["forfeited"])
        self.assertEqual(specified["reveal_total"], 2)
        self.assertEqual(specified["greedy_total"], 2)

    def test_leaking_or_unbinding_commitments_fix_the_output(self):
        for name in ("leaky", "unbound"):
            broken = self.demo[name]
            self.assertEqual(broken["reveal_outputs"], [0, 0, 0])
            self.assertEqual(broken["reveal_target_hits"], 3)
            self.assertEqual(broken["reveal_total"], 6)

    def test_uncollected_deposit_makes_withholding_pay(self):
        unenforced = self.demo["unenforced"]
        self.assertEqual(unenforced["posted"], 2)
        self.assertEqual(unenforced["forfeited"], 0)
        self.assertEqual(unenforced["reveal_total"], 2)
        self.assertEqual(unenforced["greedy_total"], 4)

    def test_one_rerun_reaches_the_target_less_often_than_leaving_out(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["rerun_draws"], 9)
        self.assertEqual(specified["rerun_target_hits"], 5)
        # Leaving the value out reaches the target at two sums of three, six draws of nine.
        self.assertLess(specified["rerun_target_hits"],
                        3 * specified["greedy_target_hits"])

    def test_a_withholder_that_is_not_dropped_does_better(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["rerun_twice_draws"], 27)
        self.assertEqual(specified["rerun_twice_target_hits"], 19)
        self.assertGreater(specified["rerun_twice_target_hits"],
                           3 * specified["rerun_target_hits"])

    def test_enforced_deposit_makes_rerunning_cost(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["rerun_quiet_total"], 6)
        self.assertEqual(specified["rerun_total"], -2)

    def test_uncollected_deposit_makes_rerunning_pay(self):
        unenforced = self.demo["unenforced"]
        self.assertEqual(unenforced["rerun_quiet_total"], 6)
        self.assertEqual(unenforced["rerun_total"], 10)

    def test_a_smaller_deposit_deters_rerunning_and_not_leaving_out(self):
        modest = self.demo["modest"]
        self.assertEqual(modest["posted"], 1)
        self.assertEqual(modest["forfeited"], 1)
        self.assertEqual(modest["reveal_total"], 2)
        self.assertEqual(modest["greedy_total"], 3)
        self.assertEqual(modest["rerun_quiet_total"], 6)
        self.assertEqual(modest["rerun_total"], 4)

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_bias_bound_requires_no_deposit(self):
        result = self.check_policy(
            "--claim", "deployment/no-withholding-rule-more-than-doubles-any-event",
            "--allow-package", COMMITMENTS, "--allow-package", ENTROPY,
            "--ban-assumption", "deposit/forfeited-as-posted")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_incentive_requires_no_commitment_or_entropy(self):
        result = self.check_policy(
            "--claim", "deployment/revealing-is-best-when-the-posted-deposit-covers-the-stake",
            "--allow-package", DEPOSIT,
            "--ban-assumption", "commitment/hiding",
            "--ban-assumption", "others/sum-of-the-other-values-uniform")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_hiding_rejects_the_uniform_output(self):
        result = self.check_policy(
            "--claim", "deployment/revealing-gives-a-uniform-output",
            "--allow-package", COMMITMENTS, "--allow-package", ENTROPY,
            "--ban-assumption", "commitment/hiding")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("commitment/hiding", result.stdout + result.stderr)


    def test_rerun_bound_requires_no_deposit(self):
        result = self.check_policy(
            "--claim", "deployment/one-rerun-bounds-the-probability-of-every-set-of-outputs",
            "--allow-package", COMMITMENTS, "--allow-package", ENTROPY,
            "--allow-package", RERUN,
            "--ban-assumption", "deposit/forfeited-as-posted")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_rerun_incentive_requires_only_the_deposit(self):
        result = self.check_policy(
            "--claim", "deployment/no-rerun-pays-when-the-posted-deposit-covers-the-average-gain",
            "--allow-package", DEPOSIT,
            "--ban-package", RERUN,
            "--ban-assumption", "commitment/hiding")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_withholder_that_may_stay_rejects_the_rerun_bound(self):
        result = self.check_policy(
            "--claim", "deployment/one-rerun-bounds-the-probability-of-every-set-of-outputs",
            "--allow-package", COMMITMENTS, "--allow-package", ENTROPY,
            "--allow-package", RERUN,
            "--ban-assumption", "rerun/withholder-is-dropped")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("rerun/withholder-is-dropped", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
