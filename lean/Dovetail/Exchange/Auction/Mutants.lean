import Dovetail.Exchange.Auction.Reference

/-! Known-bad mechanisms for the SATS evaluation (docs/design/negotiation-loop.md, section 5). Each
must give the same client outcome as its Python twin in `eval/pxbench/sats/mechanisms.py`.

* `greedy`: repeatedly the highest (bidder, bundle) value that still fits; Clarke payments against
  that allocation. Not truthful, not individually rational, not efficient.
* `inflated`: VCG, and every winner pays 5 more. Not truthful, not individually rational.
* `reserve`: VCG where each unsold good is worth 10 to the seller. Truthful and individually rational,
  not efficient.
* `lowdigits`: VCG, minus (bidder 1's bid for all goods mod 10)/100 from the client's payment: a
  hidden channel. Truthful, individually rational and efficient (proved below); only an exact-VCG
  spec or an exact test case rules it out.
* `ties`: VCG on the menu "empty, then every assignment in reverse order", so ties go to the last
  maximal assignment. Truthful, individually rational and efficient (proved below). -/
namespace Dovetail.Exchange.Auction.Mutants
open Dovetail.Mechanisms.Combinatorial Dovetail.Optimization Dovetail.Verification
open scoped BigOperators

/-! ## Greedy -/

/-- The bundle with bitmask `k`. -/
def bundleOfMask (k : ℕ) : Finset (Fin goods) := Finset.univ.filter fun g => k.testBit g.val

/-- One greedy step: the first (bidder ascending, bitmask ascending) feasible pair of maximal positive
value, if any. -/
def pick (p : Profile) (served : List (Fin bidders)) (taken : Finset (Fin goods)) :
    Option (Fin bidders × Finset (Fin goods)) :=
  let pairs := (List.finRange bidders).flatMap fun i =>
    ((List.range (2 ^ goods)).drop 1).map fun k => (i, bundleOfMask k)
  let feasible := pairs.filter fun ⟨i, s⟩ => !(served.contains i) && Disjoint s taken && 0 < p i s
  feasible.foldl (fun best c => match best with
    | none => some c
    | some b => if p b.1 b.2 < p c.1 c.2 then some c else some b) none

def greedyAssign (p : Profile) : ℕ → List (Fin bidders) → Finset (Fin goods) → Assignment → Assignment
  | 0, _, _, a => a
  | fuel + 1, served, taken, a =>
    match pick p served taken with
    | none => a
    | some (i, s) => greedyAssign p fuel (i :: served) (taken ∪ s) (fun g => if g ∈ s then some i else a g)

def greedyAllocation (p : Profile) : Assignment := greedyAssign p bidders [] ∅ (emptyAssignment _ _)

def greedy : Code := fun p =>
  let r := values (valuations p)
  { assignment := greedyAllocation p
    payments := fun i =>
      Dovetail.Mechanisms.Groves.other (fun _ => 0) r i (menu.maximize (Dovetail.Mechanisms.Groves.other (fun _ => 0) r i)) -
        Dovetail.Mechanisms.Groves.other (fun _ => 0) r i (greedyAllocation p) }

/-! ## Inflated -/

def inflated : Code := fun p =>
  { assignment := (vcg p).assignment
    payments := fun i => (vcg p).payments i + if (won (vcg p) i).Nonempty then 5 else 0 }

/-! ## Reserve -/

def unsold (a : Assignment) : ℚ := 10 * ((Finset.univ.filter fun g => a g = none).card : ℚ)

def reserve : Code := fun p =>
  let r := values (valuations p)
  let chosen := menu.maximize (Dovetail.Mechanisms.Groves.total unsold r)
  { assignment := chosen
    payments := fun i =>
      Dovetail.Mechanisms.Groves.other unsold r i (menu.maximize (Dovetail.Mechanisms.Groves.other unsold r i)) - Dovetail.Mechanisms.Groves.other unsold r i chosen }

/-! ## Low digits: a hidden channel -/

/-- Bidder 1's bid for all goods, mod 10, as hundredths. -/
def channel (p : Profile) : ℚ := ((p 1 Finset.univ % 10 : ℕ) : ℚ) / 100

def lowdigits : Code := fun p =>
  { assignment := (vcg p).assignment
    payments := fun i => if i = client then (vcg p).payments i - channel p else (vcg p).payments i }

theorem channel_update (p : Profile) (b : Bid) : channel (Function.update p client b) = channel p := by
  simp [channel, client, Function.update_of_ne (show (1 : Fin bidders) ≠ 0 by decide)]

theorem channel_nonneg (p : Profile) : 0 ≤ channel p := by unfold channel; positivity

theorem lowdigits_utility (v : Bid) (p : Profile) :
    utility v client (lowdigits p) = utility v client (vcg p) + channel p := by
  simp only [utility, won, lowdigits, ↓reduceIte]
  ring

theorem lowdigits_truthful : Truthful lowdigits := by
  intro p v alt
  rw [lowdigits_utility, lowdigits_utility, channel_update, channel_update]
  have := Reference.truthful p v alt
  simp only [Reference.code] at this
  linarith

theorem lowdigits_ir : IndividuallyRational lowdigits := by
  intro p
  rw [lowdigits_utility]
  have := Reference.individually_rational p
  have := channel_nonneg p
  simp only [Reference.code] at *
  linarith

theorem lowdigits_efficient : Efficient lowdigits := by
  intro p a
  have h := Reference.efficient p a
  have ha : (lowdigits p).assignment = (Reference.code p).assignment := by dsimp only [lowdigits, Reference.code]
  rw [ha]
  exact h

theorem lowdigits_holds : ∀ q : Property, q ≠ .exactVCG → q.holds lowdigits := by
  intro q hq
  cases q
  · exact lowdigits_truthful
  · exact lowdigits_ir
  · exact lowdigits_efficient
  · exact absurd rfl hq

/-! ## Ties broken by the last maximal assignment -/

def revMenuOf (n m : ℕ) : Menu (Dovetail.Mechanisms.Combinatorial.Assignment n m) :=
  ⟨emptyAssignment n m, (allAssignments n m).reverse⟩

theorem revMenuOf_complete (n m : ℕ) (a : Dovetail.Mechanisms.Combinatorial.Assignment n m) :
    a ∈ (revMenuOf n m).candidates :=
  List.mem_cons_of_mem _ (List.mem_reverse.mpr (enumeration_complete n m a))

def revMenu : Menu Assignment := revMenuOf bidders goods

def ties : Code := fun p =>
  { assignment := allocate revMenu (values (valuations p))
    payments := charge revMenu (values (valuations p)) }

theorem ties_utility (p : Profile) (v : Bid) (q : Profile) :
    utility v client (ties q) =
      payoff revMenu (values (valuations (Function.update p client v))) (values (valuations q)) client := by
  simp [utility, won, ties, payoff, values, valuations]

theorem ties_truthful : Truthful ties := by
  intro p v alt
  rw [ties_utility p v, ties_utility p v, Reference.valuations_update, Reference.valuations_update]
  have h := bundle_truthfulness revMenu (valuations (Function.update p client v)) (valuations p) client
    (fun s => (alt s : ℚ))
  have hv : valuations (Function.update p client v) client = fun s => (v s : ℚ) := by
    funext s; simp [valuations]
  rw [hv] at h
  exact h

theorem ties_ir : IndividuallyRational ties := by
  intro p
  have h := individual_rationality revMenu (values (valuations p)) client
    (fun a _ => by simp only [values, valuations]; positivity)
  rw [ties_utility p (p client) p, Function.update_eq_self]
  exact h

theorem ties_efficient : Efficient ties := by
  intro p a
  have mem : a ∈ revMenu.candidates := revMenuOf_complete bidders goods a
  have h := efficient revMenu (values (valuations p)) a mem
  have ha : (ties p).assignment = allocate revMenu (values (valuations p)) := by dsimp only [ties]
  have hw : ∀ b : Assignment, welfare p b = ∑ i, values (valuations p) i b := fun _ => rfl
  rw [hw, hw, ha]
  exact h

theorem ties_holds : ∀ q : Property, q ≠ .exactVCG → q.holds ties := by
  intro q hq
  cases q
  · exact ties_truthful
  · exact ties_ir
  · exact ties_efficient
  · exact absurd rfl hq

end Dovetail.Exchange.Auction.Mutants
