import Dovetail.Finance.MarketMaker.Oracle

/-! The oracle's result used as a price.

The market maker's lender values collateral by an oracle, and its incentive
result carries over to any oracle that never values the collateral above the
external price. Here the lender takes its price from a yes-or-no result: the
question is whether the first token is worth no more than one of the second.
The true answer is yes. On yes the lender values the first token at one, and on
no at two.

* With the true result the lender is the one with its oracle fixed at the
  external price, and nothing the borrower does is profitable.
* With the false result the oracle overvalues the collateral, so the condition
  fails. The borrower pledges its first tokens once and is better off by 600 at
  the external price, at the lender's expense.

So whoever can borrow has a gain to take from a false result, and by `Contest`
any gain makes the bribe worth promising. An oracle of this kind cannot be
shown to meet the lender's condition.

The amounts are those of the market maker's own instance. The step from the
votes to the result is in `Payoff`; here the result is given. -/
namespace Dovetail.Mechanisms.SchellingOracle
set_option maxRecDepth 8192

/-- The lender of the market maker's instance, valuing the first token by the
result of the vote: at one if the result is yes, and at two if it is no. -/
def votedVenue (answer : Bool) : Finance.MarketMaker.Venue :=
  ⟨997 / 1000, 4 / 5, fun _ => if answer = true then 1 else 2⟩

/-- With the true result the lender is the one with a fixed oracle. -/
theorem voted_true : votedVenue true = Finance.MarketMaker.fixedVenue := rfl

/-- With the true result nothing the borrower does is profitable. -/
theorem true_result_resists (acts : List Finance.MarketMaker.Act) :
    Finance.MarketMaker.worth 1 ((votedVenue true).run acts Finance.MarketMaker.bank) 0 ≤
      Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 0 := by
  rw [voted_true]
  exact Finance.MarketMaker.fixed_venue_resists acts

/-- The false result overvalues the collateral, so the lender's condition fails. -/
theorem false_result_overvalues : ¬ (votedVenue false).Conservative 1 :=
  fun h => absurd (h Finance.MarketMaker.bank) (by decide +kernel)

/-- With the false result the borrower pledges its first tokens and is better
off by 600 at the external price. -/
theorem false_result_pays :
    Finance.MarketMaker.worth 1
        ((votedVenue false).run [Finance.MarketMaker.Act.borrow 1000]
          Finance.MarketMaker.bank) 0 -
      Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 0 = 600 := by
  decide +kernel

/-- The lender pays for it. -/
theorem false_result_cost :
    Finance.MarketMaker.worth 1
        ((votedVenue false).run [Finance.MarketMaker.Act.borrow 1000]
          Finance.MarketMaker.bank) 1 -
      Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 1 = -600 := by
  decide +kernel

end Dovetail.Mechanisms.SchellingOracle
