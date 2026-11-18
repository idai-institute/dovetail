import Dovetail.Exchange.Auction.Spec

/-! Reference package of the SATS auction family: Dovetail's VCG, with every property proved by
reusing `Dovetail.Mechanisms.Combinatorial` (`bundle_truthfulness`, `individual_rationality`,
`allocation_efficient`). One certificate covers every request of the family. -/
namespace Dovetail.Exchange.Auction.Reference
open Dovetail.Mechanisms.Combinatorial Dovetail.Optimization Dovetail.Verification
open scoped BigOperators

/-- The answering code: Dovetail's VCG. -/
def code : Code := vcg

theorem valuations_update (p : Profile) (i : Fin bidders) (b : Bid) :
    valuations (Function.update p i b) = Function.update (valuations p) i (fun s => (b s : ℚ)) := by
  funext j s
  by_cases h : j = i
  · subst h; simp [valuations]
  · simp [valuations, Function.update_of_ne h]

/-- The client's utility from VCG is Dovetail's `payoff` with its true valuation. -/
theorem utility_eq (p : Profile) (v : Bid) (q : Profile) :
    utility v client (vcg q) =
      payoff menu (values (valuations (Function.update p client v))) (values (valuations q)) client := by
  simp [utility, won, vcg, payoff, values, valuations]

theorem truthful : Truthful code := by
  intro p v alt
  show utility v client (vcg _) ≤ utility v client (vcg _)
  rw [utility_eq p v, utility_eq p v, valuations_update, valuations_update]
  have h := bundle_truthfulness menu (valuations (Function.update p client v)) (valuations p) client
    (fun s => (alt s : ℚ))
  have hv : valuations (Function.update p client v) client = fun s => (v s : ℚ) := by
    funext s; simp [valuations]
  rw [hv] at h
  exact h

theorem individually_rational : IndividuallyRational code := by
  intro p
  have h := individual_rationality menu (values (valuations p)) client
    (fun a _ => by simp only [values, valuations]; positivity)
  show 0 ≤ utility (p client) client (vcg p)
  rw [utility_eq p (p client) p, Function.update_eq_self]
  exact h

theorem efficient : Efficient code := by
  intro p a
  have h : (∑ i, valuations p i (bundle a i)) ≤
      ∑ i, valuations p i (bundle (allocate menu (values (valuations p))) i) :=
    allocation_efficient (fun _ => true) (valuations p) a rfl
  have ha : (code p).assignment = allocate menu (values (valuations p)) := by dsimp only [code, vcg]
  have hw : ∀ b : Assignment, welfare p b = ∑ i, valuations p i (bundle b i) := fun _ => rfl
  rw [hw, hw, ha]
  exact h

theorem exact_vcg : ExactVCG code := rfl

theorem holds (q : Property) : q.holds code := by
  cases q
  · exact truthful
  · exact individually_rational
  · exact efficient
  · exact exact_vcg

/-- The reference satisfies every request of the family. -/
theorem certificate (names : List String) (nodup : (fixedName :: names).Nodup)
    (known : ∀ n ∈ names, (Property.ofName n).isSome) :
    Certificate ((request names nodup).bundle (model code)) :=
  certificate_of_all names nodup code known holds

end Dovetail.Exchange.Auction.Reference
