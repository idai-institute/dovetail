import Dovetail.Exchange.Auction.Spec

/-! Groves mechanisms on a menu, with a score that may depend on the other bidders' bids.

`run M s` picks the assignment in menu `M` that maximises the score `s p` plus the reported values, and
charges every bidder its externality (the Clarke pivot, with the score counted as one more participant).
With `s = fun _ _ => 0` and `M = menu` this is `vcg`. For any menu and any score that ignores the
client's own bid (`ClientIndependent`), `run M s` is truthful and individually rational for the client
(`truthful`, `individually_rational`). Efficiency holds only when the score is zero. -/
namespace Dovetail.Exchange.Auction.GrovesKit
open Dovetail.Mechanisms.Combinatorial Dovetail.Optimization
open scoped BigOperators

/-- A score on assignments, chosen by the mechanism designer; it may read the whole profile. -/
abbrev Score := Profile → Assignment → ℚ

/-- The score ignores the client's own bid. -/
def ClientIndependent (s : Score) : Prop :=
  ∀ (p : Profile) (b : Bid), s (Function.update p client b) = s p

/-- Groves on menu `M` with score `s`. -/
def run (M : Menu Assignment) (s : Score) : Code := fun p =>
  { assignment := M.maximize (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p)))
    payments := fun i =>
      Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) i
          (M.maximize (Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) i)) -
        Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) i
          (M.maximize (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p)))) }

theorem values_update_client (p : Profile) (b : Bid) :
    values (valuations (Function.update p client b)) =
      Function.update (values (valuations p)) client (fun a => (b (bundle a client) : ℚ)) := by
  funext j a
  by_cases h : j = client
  · subst h; simp [values, valuations]
  · simp [values, valuations, Function.update_of_ne h]

theorem utility_run (M : Menu Assignment) (s : Score) (v : Bid) (q : Profile) :
    utility v client (run M s q) =
      (v (bundle (M.maximize (Dovetail.Mechanisms.Groves.total (s q) (values (valuations q)))) client) : ℚ) -
      (Dovetail.Mechanisms.Groves.other (s q) (values (valuations q)) client
          (M.maximize (Dovetail.Mechanisms.Groves.other (s q) (values (valuations q)) client)) -
        Dovetail.Mechanisms.Groves.other (s q) (values (valuations q)) client
          (M.maximize (Dovetail.Mechanisms.Groves.total (s q) (values (valuations q))))) := rfl

/-- Any Groves mechanism with a client-independent score is truthful for the client. -/
theorem truthful (M : Menu Assignment) (s : Score) (hs : ClientIndependent s) : Truthful (run M s) := by
  intro p v alt
  rw [utility_run, utility_run, hs, hs, values_update_client, values_update_client]
  have hO : ∀ b : Bid, Dovetail.Mechanisms.Groves.other (s p)
      (Function.update (values (valuations p)) client (fun a => (b (bundle a client) : ℚ))) client =
      Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) client :=
    fun b => Dovetail.Mechanisms.Groves.other_update (s p) (values (valuations p)) client _
  rw [hO, hO]
  have best := M.maximize_optimal
    (Dovetail.Mechanisms.Groves.total (s p)
      (Function.update (values (valuations p)) client (fun a => (v (bundle a client) : ℚ))))
    (M.maximize (Dovetail.Mechanisms.Groves.total (s p)
      (Function.update (values (valuations p)) client (fun a => (alt (bundle a client) : ℚ)))))
    (M.maximize_mem _)
  rw [Dovetail.Mechanisms.Groves.split_total (s p) _ client,
    Dovetail.Mechanisms.Groves.split_total (s p) _ client, hO] at best
  simp only [Function.update_self] at best
  linarith

/-- Any Groves mechanism is individually rational for the client. -/
theorem individually_rational (M : Menu Assignment) (s : Score) : IndividuallyRational (run M s) := by
  intro p
  rw [utility_run]
  have best := M.maximize_optimal (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p)))
    (M.maximize (Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) client)) (M.maximize_mem _)
  rw [Dovetail.Mechanisms.Groves.split_total (s p) _ client,
    Dovetail.Mechanisms.Groves.split_total (s p) _ client] at best
  have own : (0 : ℚ) ≤ values (valuations p) client
      (M.maximize (Dovetail.Mechanisms.Groves.other (s p) (values (valuations p)) client)) := by
    simp only [values, valuations]; positivity
  have hv : values (valuations p) client
      (M.maximize (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p)))) =
      ((p client) (bundle (M.maximize (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p))))
        client) : ℚ) := rfl
  linarith

end Dovetail.Exchange.Auction.GrovesKit
