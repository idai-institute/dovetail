"""Compiled slashing conditions on vote tables, premise boundaries and assumption policy."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/accountable-consensus.json"
SIGNATURES = "unforgeable-signatures"
EVIDENCE = "delivered-evidence"
STAKE = "bonded-stake"


class AccountableConsensusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/accountable-consensus-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_agreement_convicts_nobody(self):
        agreed = self.demo["agreed"]
        self.assertEqual((agreed["voters_first_chain"], agreed["voters_second_chain"]), (4, 0))
        self.assertEqual(agreed["convicted"], [False] * 4)
        self.assertEqual(agreed["burned"], 0)

    def test_a_fork_convicts_the_two_who_voted_twice(self):
        fork = self.demo["fork"]
        quorum = self.demo["quorum"]
        self.assertGreaterEqual(fork["voters_first_chain"], quorum)
        self.assertGreaterEqual(fork["voters_second_chain"], quorum)
        self.assertEqual(fork["broke_the_rule"], [True, True, False, False])
        self.assertEqual(fork["convicted"], fork["broke_the_rule"])
        self.assertEqual(sum(fork["convicted"]), 2 * quorum - self.demo["validators"])
        self.assertEqual(fork["burned"], self.demo["bound"])
        self.assertEqual(self.demo["bound"], 20)

    def test_a_forged_vote_convicts_a_validator_that_abides(self):
        framed = self.demo["framed"]
        self.assertFalse(framed["broke_the_rule"][2])
        self.assertTrue(framed["convicted"][2])

    def test_nothing_shown_convicts_nobody(self):
        hidden = self.demo["hidden"]
        self.assertEqual(hidden["broke_the_rule"], [True, True, False, False])
        self.assertEqual(hidden["convicted"], [False] * 4)
        self.assertEqual(hidden["burned"], 0)

    def test_withdrawn_stake_is_not_destroyed(self):
        drained = self.demo["drained"]
        self.assertEqual(drained["convicted"], [True, True, False, False])
        self.assertEqual(drained["burned"], 0)

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_no_false_conviction_requires_only_signatures(self):
        result = self.check_policy(
            "--claim", "deployment/a-validator-that-abides-is-not-convicted",
            "--allow-package", SIGNATURES,
            "--ban-assumption", "evidence/reaches-the-enforcer",
            "--ban-assumption", "stake/still-bonded")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_evidence_of_a_fork_requires_no_signatures_or_stake(self):
        result = self.check_policy(
            "--claim", "deployment/two-conflicting-final-chains-convict-those-responsible",
            "--allow-package", EVIDENCE,
            "--ban-assumption", "signatures/unforgeable",
            "--ban-assumption", "stake/still-bonded")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_stake_rejects_the_cost_of_a_fork(self):
        result = self.check_policy(
            "--claim", "deployment/a-fork-destroys-the-stake-of-those-responsible",
            "--allow-package", EVIDENCE, "--allow-package", STAKE,
            "--ban-assumption", "stake/still-bonded")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("stake/still-bonded", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
