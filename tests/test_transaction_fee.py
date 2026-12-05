"""Compiled fee mechanism block, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/transaction-fee.json"
BINDING = "binding-bids"
BURN = "enforced-burn"
DEMAND = "demand-within-capacity"


class TransactionFeeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/transaction-fee-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_honest_play_on_the_specified_installation(self):
        specified = self.demo["specified"]
        self.assertEqual((self.demo["capacity"], self.demo["base_fee"], self.demo["cost"]),
                         (2, 5, 1))
        self.assertEqual(specified["values"], [10, 3, 8])
        self.assertEqual(specified["honest_bids"], [6, 3, 6])
        self.assertEqual(specified["included"], [0, 2])
        self.assertTrue(specified["fits"])
        self.assertEqual(specified["user_gains"], [4, 0, 2])
        self.assertEqual(specified["producer_net"], 0)

    def test_the_producer_gains_nothing_outside_the_honest_block(self):
        specified = self.demo["specified"]
        self.assertEqual(specified["burned"], self.demo["base_fee"])
        self.assertLess(specified["margin_at_base_fee"], 0)
        self.assertEqual(specified["margin_at_honest_bid"], 0)
        self.assertEqual(specified["own_transaction"], -6)

    def test_a_kept_base_fee_pays_for_a_bid_the_honest_block_leaves_out(self):
        kept = self.demo["kept"]
        self.assertEqual(kept["burned"], 0)
        self.assertEqual(kept["margin_at_base_fee"], 4)
        self.assertEqual(kept["producer_net"], 10)
        self.assertEqual(kept["own_transaction"], -1)

    def test_bids_that_do_not_bind_leave_the_producer_a_loss(self):
        revocable = self.demo["revocable"]
        for key in ("margin_at_base_fee", "margin_at_honest_bid", "margin_at_twenty"):
            self.assertEqual(revocable[key], -1)
        self.assertEqual(revocable["producer_net"], -2)
        self.assertEqual(revocable["user_gains"], [5, 0, 3])
        self.assertEqual(self.demo["specified"]["margin_at_twenty"], 14)

    def test_crowded_demand_does_not_fit(self):
        crowded = self.demo["crowded"]
        self.assertEqual(crowded["values"], [10, 9, 8])
        self.assertEqual(crowded["honest_bids"], [6, 6, 6])
        self.assertEqual(crowded["included"], [0, 1, 2])
        self.assertFalse(crowded["fits"])

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_producer_claim_requires_no_demand_premise(self):
        result = self.check_policy(
            "--claim", "deployment/no-block-pays-the-producer-more-than-the-honest-block",
            "--allow-package", BINDING, "--allow-package", BURN,
            "--ban-assumption", "demand/honest-block-fits")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_user_claim_requires_no_burn(self):
        result = self.check_policy(
            "--claim", "deployment/no-bid-pays-a-user-more-than-the-honest-bid",
            "--allow-package", BINDING,
            "--ban-assumption", "burn/base-fee-burned",
            "--ban-assumption", "demand/honest-block-fits")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_feasibility_requires_only_the_demand_premise(self):
        result = self.check_policy(
            "--claim", "deployment/the-honest-block-is-feasible",
            "--allow-package", DEMAND,
            "--ban-assumption", "payment/included-user-pays-its-bid",
            "--ban-assumption", "burn/base-fee-burned")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_burn_rejects_the_side_contract_claim(self):
        result = self.check_policy(
            "--claim", "deployment/no-side-contract-pays-the-producer-and-any-users",
            "--allow-package", BINDING, "--allow-package", BURN,
            "--ban-assumption", "burn/base-fee-burned")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("burn/base-fee-burned", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
