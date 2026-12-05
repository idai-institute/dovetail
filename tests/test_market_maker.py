"""Compiled market-maker demo: ordering, lending, rounding and assumption policy.

The expected figures are recomputed here with exact fractions, independently of
the Lean definitions, and compared with what the compiled demo prints.
"""
from fractions import Fraction
import json
from math import floor
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "protocols/market-maker.json"
KEEP = Fraction(997, 1000)
PACKAGES = ("conforming-pool", "authenticated-port", "external-price", "quiet-ordering",
            "cautious-oracle")
ORDERING = "ordering/nothing-runs-before-the-trader"


def output(reserve_in, reserve_out, amount):
    return KEEP * amount * reserve_out / (reserve_in + KEEP * amount)


class Ledger:
    """Two reserves and two accounts, with the swap rule of either handler."""

    def __init__(self, first, second, rounded):
        self.x, self.y = Fraction(1000), Fraction(1000)
        self.first = [Fraction(v) for v in first]
        self.second = [Fraction(v) for v in second]
        self.rounded = rounded

    def paid(self, amount):
        return Fraction(floor(amount)) if self.rounded else amount

    def accepts(self, amount):
        return amount >= 0 and (not self.rounded or amount == floor(amount))

    def sell_first(self, who, amount, minimum=0):
        out = self.paid(output(self.x, self.y, amount))
        if self.accepts(amount) and amount <= self.first[who] and minimum <= out:
            self.x += amount
            self.y -= out
            self.first[who] -= amount
            self.second[who] += out
            return out
        return Fraction(0)

    def sell_second(self, who, amount, minimum=0):
        out = self.paid(output(self.y, self.x, amount))
        if self.accepts(amount) and amount <= self.second[who] and minimum <= out:
            self.y += amount
            self.x -= out
            self.second[who] -= amount
            self.first[who] += out
            return out
        return Fraction(0)

    def lend(self, collateral, oracle):
        loan = self.paid(Fraction(4, 5) * oracle(self) * collateral)
        if (self.accepts(collateral) and collateral <= self.first[0] and 0 <= loan
                and loan <= self.second[1]):
            self.first[0] -= collateral
            self.first[1] += collateral
            self.second[0] += loan
            self.second[1] -= loan

    def worth(self, who):
        return self.first[who] + self.second[who]


def market(rounded, minimum, front, back):
    """Trader is account 0 with 100 of the first token; the other account orders."""
    ledger = Ledger([100, 200], [0, 100], rounded)
    for amount in front:
        ledger.sell_first(1, amount)
    ledger.sell_first(0, 100, minimum)
    for amount in back:
        ledger.sell_second(1, amount)
    return ledger


def lending(rounded, oracle):
    ledger = Ledger([1000, 0], [1000, 2000], rounded)
    ledger.sell_second(0, 500)
    ledger.lend(Fraction(1000), oracle)
    ledger.sell_first(0, 332)
    return ledger


def spot(ledger):
    return ledger.y / ledger.x


def fixed(_ledger):
    return Fraction(1)


class MarketMakerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / ".lake/build/bin/market-maker-demo")],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def value(self, *path):
        node = self.demo
        for key in path:
            node = node[key]
        return Fraction(node)

    def test_fee(self):
        self.assertEqual(self.value("fee_kept"), KEEP)

    def test_ordering_matches_an_independent_computation(self):
        for name, rounded in (("exact", False), ("rounding", True)):
            alone = market(rounded, 0, [], [])
            sandwiched = market(rounded, 0, [100], [90])
            backrun = market(rounded, 0, [], [50])
            self.assertEqual(self.value(name, "slack", "sandwich_profit"),
                             sandwiched.worth(1) - 300)
            self.assertEqual(self.value(name, "slack", "backrun_profit"), backrun.worth(1) - 300)
            self.assertEqual(self.value(name, "slack", "trader_receives_alone"), alone.second[0])
            self.assertEqual(self.value(name, "slack", "trader_receives_sandwiched"),
                             sandwiched.second[0])
            tight = market(rounded, 90, [100], [90])
            self.assertEqual(self.value(name, "tight", "sandwich_profit"), tight.worth(1) - 300)

    def test_sandwich_pays_when_slack_and_loses_when_tight(self):
        for name in ("exact", "rounding"):
            self.assertGreater(self.value(name, "slack", "sandwich_profit"), 0)
            self.assertGreater(self.value(name, "slack", "backrun_profit"), 0)
            self.assertLess(self.value(name, "slack", "trader_receives_sandwiched"),
                            self.value(name, "slack", "trader_receives_alone"))
            self.assertLess(self.value(name, "tight", "sandwich_profit"), 0)
            self.assertEqual(self.value(name, "tight", "trader_first"), 100)
            self.assertEqual(self.value(name, "tight", "trader_second"), 0)

    def test_rounding_pool_figures(self):
        self.assertEqual(self.value("rounding", "slack", "sandwich_profit"), 16)
        self.assertEqual(self.value("rounding", "slack", "backrun_profit"), 7)
        self.assertEqual(self.value("rounding", "slack", "trader_receives_alone"), 90)
        self.assertEqual(self.value("rounding", "slack", "trader_receives_sandwiched"), 75)
        self.assertEqual(self.value("rounding", "tight", "sandwich_profit"), -2)

    def test_rounding_never_pays_the_ordering_player_or_the_trader_more(self):
        for key in ("sandwich_profit", "backrun_profit", "trader_receives_alone",
                    "trader_receives_sandwiched"):
            self.assertLessEqual(self.value("rounding", "slack", key),
                                 self.value("exact", "slack", key))

    def test_lending_matches_an_independent_computation(self):
        for name, rounded in (("exact", False), ("rounding", True)):
            attacked = lending(rounded, spot)
            resisted = lending(rounded, fixed)
            self.assertEqual(self.value(name, "lending", "borrower_start"), 2000)
            self.assertEqual(self.value(name, "lending", "lender_start"), 2000)
            self.assertEqual(self.value(name, "lending", "spot_oracle_borrower"),
                             attacked.worth(0))
            self.assertEqual(self.value(name, "lending", "spot_oracle_lender"), attacked.worth(1))
            self.assertEqual(self.value(name, "lending", "fixed_oracle_borrower"),
                             resisted.worth(0))
            self.assertEqual(self.value(name, "lending", "fixed_oracle_lender"),
                             resisted.worth(1))

    def test_spot_oracle_is_exploited_and_fixed_oracle_is_not(self):
        for name in ("exact", "rounding"):
            self.assertGreater(self.value(name, "lending", "spot_oracle_borrower"), 2000)
            self.assertLess(self.value(name, "lending", "spot_oracle_lender"), 2000)
            self.assertLessEqual(self.value(name, "lending", "fixed_oracle_borrower"), 2000)
            self.assertGreaterEqual(self.value(name, "lending", "fixed_oracle_lender"), 2000)
        self.assertEqual(self.value("rounding", "lending", "spot_oracle_borrower"), 2793)
        self.assertEqual(self.value("rounding", "lending", "spot_oracle_lender"), 1204)

    def test_rounded_output_is_the_quotient_of_whole_numbers(self):
        rows = self.demo["whole_number_formula"]
        self.assertEqual(len(rows), 4)
        for row in rows:
            exact = output(Fraction(row["reserve_in"]), Fraction(row["reserve_out"]),
                           Fraction(row["input"]))
            self.assertEqual(Fraction(row["rounded_output"]), row["whole_number_quotient"])
            self.assertEqual(row["whole_number_quotient"], floor(exact))
        self.assertEqual([row["whole_number_quotient"] for row in rows], [90, 75, 497, 0])

    def test_dust_swap_returns_nothing(self):
        self.assertEqual(self.value("dust", "exact_output"), output(1000, 500, 1))
        self.assertLess(self.value("dust", "exact_output"), 1)
        self.assertEqual(self.value("dust", "rounded_output"), 0)

    def test_reference_deployment_and_one_broken_premise_each(self):
        reference = self.demo["deployments"]["reference"]
        self.assertIs(reference["passes_call_for_another_account"], False)
        self.assertEqual(Fraction(reference["quoted"]), 90)
        self.assertEqual(Fraction(reference["received"]), 90)
        self.assertEqual(Fraction(reference["borrower_after_attack"]),
                         Fraction(reference["borrower_start"]))
        self.assertIs(self.demo["deployments"]["open_port"]["passes_call_for_another_account"],
                      True)
        front_run = self.demo["deployments"]["front_run"]
        self.assertEqual(Fraction(front_run["quoted"]), 90)
        self.assertEqual(Fraction(front_run["received"]), 75)
        spot_oracle = self.demo["deployments"]["spot_oracle"]
        self.assertEqual(Fraction(spot_oracle["borrower_start"]), 2000)
        self.assertEqual(Fraction(spot_oracle["borrower_after_attack"]), 2793)

    def check_policy(self, *args):
        return subprocess.run([sys.executable, "scripts/dovetail.py", "check", MANIFEST,
                               "--json", "--strict-assumptions", *args],
                              cwd=ROOT, capture_output=True, text=True)

    def test_tolerance_bound_requires_no_ordering_premise(self):
        result = self.check_policy("--claim", "deployment/trader-loses-at-most-its-tolerance",
                                   "--allow-package", "conforming-pool",
                                   "--ban-assumption", ORDERING)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_invariant_requires_only_the_pool(self):
        result = self.check_policy("--claim", "deployment/invariant-after-every-client-program",
                                   "--allow-package", "conforming-pool",
                                   "--ban-package", "authenticated-port",
                                   "--ban-package", "external-price",
                                   "--ban-package", "quiet-ordering",
                                   "--ban-package", "cautious-oracle")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_all_claims_pass_with_every_package_allowed(self):
        flags = [flag for package in PACKAGES for flag in ("--allow-package", package)]
        result = self.check_policy(*flags)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_banned_ordering_premise_rejects_the_quote(self):
        flags = [flag for package in PACKAGES for flag in ("--allow-package", package)]
        result = self.check_policy("--claim", "deployment/trader-receives-its-quote-or-nothing",
                                   *flags, "--ban-assumption", ORDERING)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(ORDERING, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
