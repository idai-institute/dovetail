import Dovetail.Examples.TransactionFee
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the burned base fee with tips.

The certificate is about a model: an included user pays its bid, the base fee
is burned, and the honest block fits. Here those are premises about a
deployment, each stated as a property of what is installed or of the demand,
and each deployment-level conclusion names the premises it uses.

A deployment consists of what is installed and of the values of three users.
What is installed is the block's capacity, the base fee, the producer's cost,
what an included user is charged as a function of its bid, and what is burned
from each included transaction. The utilities are those of the mechanism with
the charges in place of the bids and the amount burned in place of the base
fee. The block that honest play prescribes is fixed by the bids and the base
fee, whatever is charged and burned.

* With bids that bind and the base fee burned, no block gives the producer more
  than the prescribed block, whatever the bids are, and no joint deviation by
  the producer and a set of users raises the sum of their utilities. Nothing
  about demand is needed.
* With bids that bind, no bid gives a user more than the honest bid, against a
  producer that includes a transaction only when its bid covers the base fee
  and the cost. The burn is not needed.
* With demand within the capacity, the block prescribed for honest bids is
  feasible. Nothing about the charges or the burn is needed.

Two installations and one demand show that the premises are not redundant: with
a base fee that is not burned the producer gains on a transaction the
prescribed block leaves out; with bids that can be lowered to the base fee
after inclusion the producer loses on every transaction; with three users who
all value inclusion above the base fee and the cost, the prescribed block does
not fit in a block of two.

The premises are obligations on a deployment. Nothing here shows that a chain
meets them. -/
namespace Dovetail.Examples.TransactionFee
open Verification
open Mechanisms.TransactionFee
open scoped BigOperators
set_option maxRecDepth 16384

/-- What is installed. -/
structure Installation where
  /-- The number of transactions a block holds. -/
  capacity : ℕ
  /-- The base fee. -/
  base : ℕ
  /-- The producer's cost per included transaction. -/
  cost : ℕ
  /-- What an included user that bid a given amount is charged. -/
  charged : ℕ → ℕ
  /-- What is burned from each included transaction. -/
  burned : ℕ

namespace Installation

/-- The honest bid: the base fee plus the producer's cost, capped by the value. -/
def honest (s : Installation) (v : ℕ) : ℕ := min (s.base + s.cost) v

end Installation

/-- A block of two, a base fee of five and a cost of one. An included user is
charged its bid and the base fee is burned. -/
def specified : Installation := ⟨2, 5, 1, fun b => b, 5⟩

/-- The base fee is charged and not burned: the producer keeps it. -/
def kept : Installation := ⟨2, 5, 1, fun b => b, 0⟩

/-- Bids do not bind: an included user lowers its bid to the base fee, which is
what it is charged whatever it bid. -/
def revocable : Installation := ⟨2, 5, 1, fun _ => 5, 5⟩

/-- Values ten, three and eight, as in the certified market. Two users value
inclusion at the base fee plus the cost. -/
def typicalDemand : Fin 3 → ℕ := ![10, 3, 8]

/-- Values ten, nine and eight. All three users value inclusion above the base
fee plus the cost. -/
def crowdedDemand : Fin 3 → ℕ := ![10, 9, 8]

noncomputable section

/-- Whole amounts as rationals. -/
def amounts {n : ℕ} (x : Fin n → ℕ) : Fin n → ℚ := fun i => (x i : ℚ)

namespace Installation

variable {n : ℕ}

/-- The setting of the mechanism in which a given amount is burned from each
included transaction. -/
def levy (s : Installation) (burn : ℕ) : Setting :=
  ⟨s.capacity, (burn : ℚ), (s.cost : ℚ), Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- The setting the mechanism specifies: the base fee is what is burned. -/
def setting (s : Installation) : Setting := s.levy s.base

/-- What the users are charged if included. -/
def paid (s : Installation) (bids : Fin n → ℕ) : Fin n → ℚ :=
  fun i => (s.charged (bids i) : ℚ)

/-- The block honest play prescribes for these bids: every transaction whose
bid covers the base fee and the producer's cost, and none of the producer's own. -/
def prescribed (s : Installation) (bids : Fin n → ℕ) : Block n :=
  honestBlock s.setting (amounts bids)

/-- A user's utility: its value less what it is charged if included. -/
def user (s : Installation) (values bids : Fin n → ℕ) (B : Block n) (i : Fin n) : ℚ :=
  userUtility (amounts values) (s.paid bids) B i

/-- The producer's utility: on each included transaction, what is charged less
what is burned and its cost; on each of its own, what is burned and its cost
are lost. -/
def producer (s : Installation) (bids : Fin n → ℕ) (B : Block n) : ℚ :=
  producerUtility (s.levy s.burned) (s.paid bids) B

/-- The sum of the utilities of the producer and a set of users. -/
def coalition (s : Installation) (values bids : Fin n → ℕ) (C : Finset (Fin n))
    (B : Block n) : ℚ :=
  coalitionUtility (s.levy s.burned) (amounts values) (s.paid bids) C B

/-- The producer's margin on an included transaction with a given bid. -/
def margin (s : Installation) (b : ℕ) : ℚ :=
  (s.charged b : ℚ) - (s.burned : ℚ) - (s.cost : ℚ)

/-- The producer's utility is the sum of its margins on the included
transactions, less what its own transactions lose. -/
theorem producer_terms (s : Installation) (bids : Fin n → ℕ) (B : Block n) :
    s.producer bids B = ∑ i, (if i ∈ B.included then s.margin (bids i) else 0) -
      (B.fakes : ℚ) * ((s.burned : ℚ) + (s.cost : ℚ)) := rfl

/-- With bids that bind, the users are charged what they bid. -/
theorem paid_eq (s : Installation) (binds : ∀ b, s.charged b = b) (bids : Fin n → ℕ) :
    s.paid bids = amounts bids := by
  funext i
  show ((s.charged (bids i) : ℕ) : ℚ) = ((bids i : ℕ) : ℚ)
  rw [binds]

/-- With the base fee burned, the setting in force is the one specified. -/
theorem levy_eq (s : Installation) (burnt : s.burned = s.base) :
    s.levy s.burned = s.setting := congrArg s.levy burnt

/-- The honest bids in whole amounts are the honest bids of the mechanism. -/
theorem honest_eq (s : Installation) (values : Fin n → ℕ) :
    amounts (fun i => s.honest (values i)) = honestBids s.setting (amounts values) := by
  funext i
  show ((min (s.base + s.cost) (values i) : ℕ) : ℚ) =
    min (((s.base : ℕ) : ℚ) + ((s.cost : ℕ) : ℚ)) ((values i : ℕ) : ℚ)
  rw [Nat.cast_min, Nat.cast_add]

/-- With bids that bind and the base fee burned, no block gives the producer
more than the prescribed block, whatever the bids are. -/
theorem prescribed_best (s : Installation) (binds : ∀ b, s.charged b = b)
    (burnt : s.burned = s.base) (bids : Fin n → ℕ) (B : Block n) :
    s.producer bids B ≤ s.producer bids (s.prescribed bids) := by
  show producerUtility (s.levy s.burned) (s.paid bids) B ≤
    producerUtility (s.levy s.burned) (s.paid bids) (honestBlock s.setting (amounts bids))
  rw [s.levy_eq burnt, s.paid_eq binds bids]
  exact producer_best s.setting (amounts bids) B

/-- With bids that bind, no bid gives a user more than the honest bid, against
a producer that includes its transaction only when the bid covers the base fee
and the cost. -/
theorem honest_bid_pays (s : Installation) (binds : ∀ b, s.charged b = b)
    (values bids : Fin n → ℕ) (B : Block n) (i : Fin n)
    (worthwhile : i ∈ B.included → s.base + s.cost ≤ bids i) :
    s.user values bids B i ≤
      s.user values (fun j => s.honest (values j))
        (s.prescribed (fun j => s.honest (values j))) i := by
  have covered : i ∈ B.included → s.setting.base + s.setting.cost ≤ amounts bids i := by
    intro member
    have whole := worthwhile member
    show ((s.base : ℕ) : ℚ) + ((s.cost : ℕ) : ℚ) ≤ ((bids i : ℕ) : ℚ)
    exact_mod_cast whole
  show userUtility (amounts values) (s.paid bids) B i ≤
    userUtility (amounts values) (s.paid (fun j => s.honest (values j)))
      (honestBlock s.setting (amounts (fun j => s.honest (values j)))) i
  rw [s.paid_eq binds bids, s.paid_eq binds (fun j => s.honest (values j)),
    s.honest_eq values]
  exact honest_bid_best s.setting (amounts values) (amounts bids) B i covered

/-- With bids that bind and the base fee burned, no joint deviation by the
producer and a set of users, the other users bidding honestly, raises the sum
of their utilities above honest play. -/
theorem no_side_contract (s : Installation) (binds : ∀ b, s.charged b = b)
    (burnt : s.burned = s.base) (values bids : Fin n → ℕ) (C : Finset (Fin n))
    (B : Block n) (outside : ∀ i, i ∉ C → bids i = s.honest (values i)) :
    s.coalition values bids C B ≤
      s.coalition values (fun j => s.honest (values j)) C
        (s.prescribed (fun j => s.honest (values j))) := by
  have others : ∀ i, i ∉ C → amounts bids i = honestBid s.setting (amounts values i) := by
    intro i absent
    have same : amounts bids i = amounts (fun j => s.honest (values j)) i := by
      show ((bids i : ℕ) : ℚ) = ((s.honest (values i) : ℕ) : ℚ)
      rw [outside i absent]
    exact same.trans (congrFun (s.honest_eq values) i)
  show coalitionUtility (s.levy s.burned) (amounts values) (s.paid bids) C B ≤
    coalitionUtility (s.levy s.burned) (amounts values)
      (s.paid (fun j => s.honest (values j))) C
      (honestBlock s.setting (amounts (fun j => s.honest (values j))))
  rw [s.levy_eq burnt, s.paid_eq binds bids, s.paid_eq binds (fun j => s.honest (values j)),
    s.honest_eq values]
  exact coalition_resists s.setting (amounts values) (amounts bids) C B others

/-- With demand within the capacity, the block prescribed for honest bids is
feasible. -/
theorem prescribed_fits (s : Installation) (values : Fin n → ℕ)
    (fits : Uncongested s.setting (amounts values)) :
    (s.prescribed (fun j => s.honest (values j))).Feasible s.setting
      (amounts (fun j => s.honest (values j))) := by
  show (honestBlock s.setting (amounts (fun j => s.honest (values j)))).Feasible s.setting
    (amounts (fun j => s.honest (values j)))
  rw [s.honest_eq values]
  exact honest_feasible s.setting (amounts values) fits

end Installation

/-- A deployment: what is installed, and the values of three users. -/
structure Platform where
  installed : Installation
  values : Fin 3 → ℕ

/-- The specified installation and the demand of the certified market. -/
def ideal : Platform := ⟨specified, typicalDemand⟩

/-- The specified installation and three users who all want inclusion. -/
def crowded : Platform := ⟨specified, crowdedDemand⟩

/-- On the ideal deployment the base fee is high enough: the users who value inclusion at the
base fee plus the producer's cost fit in the block. -/
theorem ideal_fits : Uncongested ideal.installed.setting (amounts ideal.values) := by
  show (eligible specified.setting (amounts typicalDemand)).card ≤ specified.capacity
  decide +kernel

/-- On the crowded deployment the base fee is not high enough: the users who value inclusion at
the base fee plus the producer's cost do not fit in the block. -/
theorem crowded_unfit : ¬ Uncongested crowded.installed.setting (amounts crowded.values) := by
  show ¬ (eligible specified.setting (amounts crowdedDemand)).card ≤ specified.capacity
  decide +kernel

/-- With the base fee kept, a bid of exactly the base fee, which the prescribed
block leaves out, has a positive margin. -/
theorem kept_pays : kept.base < kept.base + kept.cost ∧ 0 < kept.margin kept.base := by
  refine ⟨by decide, ?_⟩
  show (0 : ℚ) < ((5 : ℕ) : ℚ) - ((0 : ℕ) : ℚ) - ((1 : ℕ) : ℚ)
  norm_num

/-- With bids that do not bind, the producer loses its cost on every
transaction, whatever was bid. -/
theorem revocable_loses : ∀ b : ℕ, revocable.margin b = -1 := by
  intro b
  show ((5 : ℕ) : ℚ) - ((5 : ℕ) : ℚ) - ((1 : ℕ) : ℚ) = -1
  norm_num

/-- With three users who all want inclusion and a block of two, the block
prescribed for honest bids is not feasible. -/
theorem crowded_infeasible :
    ¬ (crowded.installed.prescribed
        (fun j => crowded.installed.honest (crowded.values j))).Feasible
      crowded.installed.setting
      (amounts (fun j => crowded.installed.honest (crowded.values j))) := by
  intro feasible
  have plain : (honestBlock crowded.installed.setting
      (honestBids crowded.installed.setting (amounts crowded.values))).Feasible
      crowded.installed.setting
      (honestBids crowded.installed.setting (amounts crowded.values)) := by
    rw [← crowded.installed.honest_eq crowded.values]
    exact feasible
  exact crowded_unfit (uncongested_of_feasible _ _ plain)

def premises : List (Premise Platform) := [
  ⟨"payment/included-user-pays-its-bid",
    "An included user is charged the amount it bid. A bid cannot be lowered or withdrawn once the producer has seen it. That the chain holds users to their bids is an obligation on the surrounding system.",
    fun p => ∀ b, p.installed.charged b = b⟩,
  ⟨"burn/base-fee-burned",
    "The base fee is burned from every included transaction, the producer's own included, and no part of it reaches the producer. That the burn is enforced is an obligation on the chain.",
    fun p => p.installed.burned = p.installed.base⟩,
  ⟨"demand/honest-block-fits",
    "The users who value inclusion at the base fee plus the producer's cost are no more than the block holds. This is a condition on demand at the given base fee; how the base fee comes to be high enough is outside the single block.",
    fun p => Uncongested p.installed.setting (amounts p.values)⟩]

def producerArgument : Argument Platform premises where
  name := "deployment/no-block-pays-the-producer-more-than-the-honest-block"
  description := "For every number of users and whatever the bids are, no block and no number of the producer's own transactions gives the producer more than the block honest play prescribes. Nothing about demand is needed."
  dependencies := ["payment/included-user-pays-its-bid", "burn/base-fee-burned"]
  known := by simp [premises]
  conclusion p := ∀ (n : ℕ) (bids : Fin n → ℕ) (B : Block n),
    p.installed.producer bids B ≤ p.installed.producer bids (p.installed.prescribed bids)
  proof p evidence := by
    have binds : ∀ b, p.installed.charged b = b :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have burnt : p.installed.burned = p.installed.base :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    intro n bids B
    exact p.installed.prescribed_best binds burnt bids B

def userArgument : Argument Platform premises where
  name := "deployment/no-bid-pays-a-user-more-than-the-honest-bid"
  description := "For every number of users, a user gets no more from any bid, whatever the others bid, than it gets under honest play, against a producer that includes its transaction only when the bid covers the base fee and the cost. The burn is not needed for this; it is what makes that the producer's rule."
  dependencies := ["payment/included-user-pays-its-bid"]
  known := by simp [premises]
  conclusion p := ∀ (n : ℕ) (values bids : Fin n → ℕ) (B : Block n) (i : Fin n),
    (i ∈ B.included → p.installed.base + p.installed.cost ≤ bids i) →
    p.installed.user values bids B i ≤
      p.installed.user values (fun j => p.installed.honest (values j))
        (p.installed.prescribed (fun j => p.installed.honest (values j))) i
  proof p evidence := by
    have binds : ∀ b, p.installed.charged b = b :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    intro n values bids B i worthwhile
    exact p.installed.honest_bid_pays binds values bids B i worthwhile

def coalitionArgument : Argument Platform premises where
  name := "deployment/no-side-contract-pays-the-producer-and-any-users"
  description := "For every number of users, if the producer and any set of users deviate together while the other users bid honestly, the sum of their utilities is no more than under honest play, so no payment among them makes a deviation worthwhile. Nothing about demand is needed."
  dependencies := ["payment/included-user-pays-its-bid", "burn/base-fee-burned"]
  known := by simp [premises]
  conclusion p := ∀ (n : ℕ) (values bids : Fin n → ℕ) (C : Finset (Fin n)) (B : Block n),
    (∀ i, i ∉ C → bids i = p.installed.honest (values i)) →
    p.installed.coalition values bids C B ≤
      p.installed.coalition values (fun j => p.installed.honest (values j)) C
        (p.installed.prescribed (fun j => p.installed.honest (values j)))
  proof p evidence := by
    have binds : ∀ b, p.installed.charged b = b :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have burnt : p.installed.burned = p.installed.base :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    intro n values bids C B outside
    exact p.installed.no_side_contract binds burnt values bids C B outside

def fitArgument : Argument Platform premises where
  name := "deployment/the-honest-block-is-feasible"
  description := "For the three users of the deployment, the block prescribed for their honest bids contains only valid bids and fits in the block, so the producer may build it. Nothing about the charges or the burn is needed."
  dependencies := ["demand/honest-block-fits"]
  known := by simp [premises]
  conclusion p :=
    (p.installed.prescribed (fun j => p.installed.honest (p.values j))).Feasible
      p.installed.setting (amounts (fun j => p.installed.honest (p.values j)))
  proof p evidence := by
    have fits : Uncongested p.installed.setting (amounts p.values) :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact p.installed.prescribed_fits p.values fits

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/a-base-fee-that-is-not-burned-pays-the-producer-to-leave-the-honest-block",
      "On an installation where the base fee is charged and kept by the producer, a bid of exactly the base fee is below the base fee plus the cost, so the prescribed block leaves it out, and the producer's margin on it is positive. The burn premise is not redundant.",
      kept.base < kept.base + kept.cost ∧ 0 < kept.margin kept.base, kept_pays⟩,
    ⟨"boundary/bids-that-do-not-bind-leave-the-producer-a-loss-on-every-transaction",
      "On an installation where an included user is charged the base fee whatever it bid, the producer's margin on every transaction is minus its cost, so the prescribed block is worse for it than the empty block whenever it includes anything. The premise that bids bind is not redundant.",
      ∀ b : ℕ, revocable.margin b = -1, revocable_loses⟩,
    ⟨"boundary/demand-above-the-capacity-leaves-the-honest-block-infeasible",
      "With three users who value inclusion at ten, nine and eight, a base fee of five, a cost of one and a block of two, the block prescribed for honest bids is not feasible. The premise on demand is not redundant; the certificate shows that honest bidding is then not an equilibrium.",
      ¬ (crowded.installed.prescribed
          (fun j => crowded.installed.honest (crowded.values j))).Feasible
        crowded.installed.setting
        (amounts (fun j => crowded.installed.honest (crowded.values j))),
      crowded_infeasible⟩]
  arguments := [producerArgument, userArgument, coalitionArgument, fitArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact fun _ => rfl
    · rfl
    · exact ideal_fits
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def bindingPackage : AssumptionPackage premises :=
  ⟨"binding-bids", "An included user is charged the amount it bid.",
    ["payment/included-user-pays-its-bid"], by decide, by simp [premises]⟩

def burnPackage : AssumptionPackage premises :=
  ⟨"enforced-burn", "The base fee is burned from every included transaction.",
    ["burn/base-fee-burned"], by decide, by simp [premises]⟩

def demandPackage : AssumptionPackage premises :=
  ⟨"demand-within-capacity",
    "The users who value inclusion at the base fee plus the producer's cost fit in the block.",
    ["demand/honest-block-fits"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [bindingPackage, burnPackage, demandPackage], by decide⟩

end
end Dovetail.Examples.TransactionFee
