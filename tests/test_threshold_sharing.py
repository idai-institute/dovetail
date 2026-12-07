"""Compiled Shamir dealing and reconstruction, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/threshold-sharing.json"
POINTS = "sound-points"
DEALER = "trusted-dealer"
CHANNELS = "private-channels"


class ThresholdSharingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/threshold-sharing-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_shares_are_the_polynomial_at_the_points(self):
        self.assertEqual((self.demo["field"], self.demo["degree"], self.demo["secret"]),
                         (7, 2, 3))
        self.assertEqual(self.demo["points"], [1, 2, 3, 4, 5])
        first, second = self.demo["coefficients"]
        expected = [(3 + first * x + second * x * x) % 7 for x in self.demo["points"]]
        self.assertEqual(self.demo["shares"], expected)
        self.assertEqual(self.demo["shares"], [3, 6, 5, 0, 5])

    def test_any_three_reconstruct(self):
        for key in ("reconstruct_first_three", "reconstruct_last_three", "reconstruct_all"):
            self.assertEqual(self.demo[key], 3)

    def test_two_holders_cannot_tell_the_secrets_apart(self):
        self.assertEqual(self.demo["ways_for_two_holders"], [1] * 7)
        self.assertEqual(self.demo["ways_for_three_holders"], [0, 0, 0, 1, 0, 0, 0])

    def test_a_changed_share_gives_a_wrong_secret(self):
        self.assertEqual(self.demo["changed_share_reconstruction"], 6)
        self.assertNotEqual(self.demo["changed_share_reconstruction"], self.demo["secret"])

    def test_zero_coefficients_and_a_zero_point_hand_out_the_secret(self):
        self.assertEqual(self.demo["zero_coefficient_shares"], [3] * 5)
        self.assertEqual(self.demo["zero_point_share"], 3)

    def test_equal_points_give_equal_shares(self):
        shares = self.demo["equal_point_shares"]
        self.assertEqual(shares, [6, 6, 5, 0, 5])
        self.assertEqual(shares[0], shares[1])

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_reconstruction_requires_no_uniform_coefficients_or_private_channels(self):
        result = self.check_policy(
            "--claim", "deployment/any-three-shareholders-reconstruct-the-secret",
            "--allow-package", POINTS, "--allow-package", DEALER,
            "--ban-assumption", "channels/each-share-reaches-only-its-holder")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_privacy_passes_with_every_package(self):
        result = self.check_policy(
            "--claim", "deployment/any-two-shareholders-learn-nothing",
            "--allow-package", POINTS, "--allow-package", DEALER,
            "--allow-package", CHANNELS)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_channels_reject_privacy(self):
        result = self.check_policy(
            "--claim", "deployment/any-two-shareholders-learn-nothing",
            "--allow-package", POINTS, "--allow-package", DEALER,
            "--allow-package", CHANNELS,
            "--ban-assumption", "channels/each-share-reaches-only-its-holder")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("channels/each-share-reaches-only-its-holder",
                      result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
