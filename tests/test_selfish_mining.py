"""Compiled selfish-mining play, premise boundaries, seeded simulation and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/selfish-mining.json"
DISCOVERY = "proportional-discovery"
TIE = "known-tie-breaking"
BOUND = "bounded-pool"


class SelfishMiningTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/selfish-mining-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_honest_mining_earns_a_proportional_share(self):
        for name in ("certified", "between_thresholds", "modest"):
            self.assertEqual(self.demo[name]["honest_excess"], [0, 1])

    def test_withholding_earns_the_cycle_gain(self):
        expected = {"certified": [3, 125], "between_thresholds": [-21, 2000],
                    "modest": [-4, 125]}
        for name, gain in expected.items():
            self.assertEqual(self.demo[name]["withhold_excess"], gain)
            self.assertEqual(self.demo[name]["cycle_gain"], gain)

    def test_thresholds(self):
        flags = {name: (self.demo[name]["above_withhold_threshold"],
                        self.demo[name]["above_lower_threshold"])
                 for name in ("certified", "between_thresholds", "modest")}
        self.assertEqual(flags, {"certified": (True, True),
                                 "between_thresholds": (False, True),
                                 "modest": (False, False)})

    def test_each_premise_on_the_draws_matters(self):
        self.assertEqual(self.demo["bursty_withhold_excess"], [0, 1])
        self.assertEqual(self.demo["overstated_honest_excess"], [-3, 5])
        self.assertEqual(self.demo["unsupported_withhold_excess"], [-6, 125])

    def test_simulated_patient_pool(self):
        total = self.demo["discoveries"]
        outcome = {}
        for simulation in self.demo["simulations"]:
            num, den = simulation["share"]
            self.assertEqual([run["seed"] for run in simulation["runs"]], [1, 2, 3])
            for run in simulation["runs"]:
                drift = abs(run["pool_discoveries"] * den - num * total)
                self.assertLess(drift, total * den // 100)
                chain = run["patient_pool"] + run["patient_honest"]
                self.assertLessEqual(chain, total)
                excess = run["patient_pool"] * den - num * chain
                outcome.setdefault((num, den), []).append(excess)
        self.assertTrue(all(excess > 0 for excess in outcome[(2, 5)]))
        self.assertTrue(all(excess > 0 for excess in outcome[(3, 10)]))
        self.assertTrue(all(excess < 0 for excess in outcome[(1, 5)]))

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_honest_claim_requires_no_tie_breaking(self):
        result = self.check_policy(
            "--claim", "deployment/honest-mining-earns-a-proportional-share",
            "--allow-package", DISCOVERY,
            "--ban-assumption", "network/tie-breaking-fraction",
            "--ban-assumption", "pool/share-at-or-below-the-lower-threshold")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_safety_claim_requires_only_the_bound(self):
        result = self.check_policy(
            "--claim", "deployment/no-publishing-policy-gains-at-or-below-the-lower-threshold",
            "--allow-package", BOUND,
            "--ban-assumption", "discovery/independent-draws",
            "--ban-assumption", "network/tie-breaking-fraction")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_tie_breaking_rejects_the_threshold(self):
        result = self.check_policy(
            "--claim", "deployment/withholding-pays-exactly-above-the-threshold",
            "--allow-package", DISCOVERY, "--allow-package", TIE,
            "--ban-assumption", "network/tie-breaking-fraction")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("network/tie-breaking-fraction", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
