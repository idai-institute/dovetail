import Dovetail.Institutions.ParticipatoryBudgeting.Protocol

/-! Constructive progress: finalize, then attempt each project once. Safety does
not require this script, but progress requires a client actually to run it. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open Dovetail.Protocol
namespace Election
variable {n m : ℕ} (E : Election n m)

theorem pay_selected (population : 0 < n) (p : Fin m) (s : State m)
    (valid : E.Valid s) (final : s.outcome = some E.allocate) (chosen : p ∈ E.allocate) :
    p ∈ (E.pay p s).1.paid := by
  by_cases already : p ∈ s.paid
  · exact E.pay_remembers p s already
  · have sub : s.paid ⊆ E.allocate := by simpa [selected, final] using valid.2.1
    have fits := (E.expense_mono (Finset.insert_subset chosen sub)).trans
      (E.allocation_meets population).1
    have expense : E.expense (insert p s.paid) = E.cost p + E.expense s.paid := by
      simp [Election.expense, already]
    rw [expense] at fits
    have balance := valid.2.2.1
    have funds : E.cost p ≤ s.cash := by omega
    simp [pay, selected, final, chosen, already, funds]

def payAll (E : Election n m) : List (Fin m) → State m → State m
  | [], s => s
  | p :: rest, s => E.payAll rest (E.pay p s).1

theorem payAll_spec (population : 0 < n) (todo : List (Fin m)) (s : State m)
    (valid : E.Valid s) (final : s.outcome = some E.allocate) :
    E.Valid (E.payAll todo s) ∧ (E.payAll todo s).outcome = some E.allocate ∧
    s.paid ⊆ (E.payAll todo s).paid ∧
    ∀ p ∈ todo, p ∈ E.allocate → p ∈ (E.payAll todo s).paid := by
  induction todo generalizing s with
  | nil => exact ⟨valid, final, Finset.Subset.refl _, by simp⟩
  | cons p rest ih =>
      have next := ih (E.pay p s).1 (E.pay_valid p s valid) ((E.pay_outcome p s).trans final)
      refine ⟨next.1, next.2.1, (E.pay_remembers p s).trans next.2.2.1, ?_⟩
      intro q hq chosen
      rcases List.mem_cons.mp hq with rfl | hq
      · exact next.2.2.1 (E.pay_selected population q s valid final chosen)
      · exact next.2.2.2 q hq chosen

def honestCommands (m : ℕ) : List (Request m) :=
  .finalize :: (List.finRange m).map Request.pay

noncomputable def honest : Program (api m) Unit := Program.requests (honestCommands m)

def settled : State m := E.payAll (List.finRange m) (E.handle .finalize E.initial).1

theorem requests_fold (todo : List (Fin m)) (s : State m) :
    (todo.map Request.pay).foldl (fun s c => (E.handle c s).1) s = E.payAll todo s := by
  induction todo generalizing s with
  | nil => rfl
  | cons p rest ih => simpa [payAll, handle] using ih (E.pay p s).1

theorem honest_fold :
    (honestCommands m).foldl (fun s c => (E.handle c s).1) E.initial = E.settled := by
  exact E.requests_fold (List.finRange m) (E.handle .finalize E.initial).1

theorem honest_runs : honest.run E.service = PMF.pure (E.settled, ()) := by
  change PMF.bind (PMF.pure E.initial) _ = _
  rw [PMF.pure_bind]
  exact (Program.eval_requests (I := api m) E.initial E.handle (honestCommands m) E.initial).trans
    (congrArg (fun s => PMF.pure (s, ())) E.honest_fold)

theorem honest_call_count :
    honest.run (E.service.metered (fun _ _ _ => 1)) =
      PMF.pure ((E.settled, m + 1), ()) := by
  have h := Program.eval_requests_metered (I := api m) E.initial E.handle (honestCommands m) E.initial 0
  have len : 0 + (honestCommands m).length = m + 1 := by simp [honestCommands]
  have result := congrArg (fun s : State m => PMF.pure ((s, m + 1), ())) E.honest_fold
  rw [len] at h
  exact (show honest.run (E.service.metered (fun _ _ _ => 1)) =
      honest.eval (E.service.metered (fun _ _ _ => 1)) (E.initial, 0) by
    simp [Program.run, service, Service.metered, Service.deterministic, PMF.pure_map]).trans
      (h.trans result)

theorem settled_spec (population : 0 < n) :
    E.Valid E.settled ∧ E.settled.outcome = some E.allocate ∧ E.settled.paid = E.allocate := by
  have h := E.payAll_spec population (List.finRange m) (E.handle .finalize E.initial).1
    (E.handle_valid .finalize E.initial E.initial_valid) (by simp [handle, initial])
  refine ⟨h.1, h.2.1, Finset.Subset.antisymm ?_ ?_⟩
  · have paid := h.1.2.1
    rw [selected, h.2.1, Option.getD_some] at paid
    exact paid
  · intro p hp
    exact h.2.2.2 p (by simp) hp

/-- Retry protection persists through any intervening terminating randomized client. -/
theorem delayed_replay_rejected {X : Type} (client : Program (api m) X)
    (s : State m) (p : Fin m) (paid : p ∈ s.paid)
    (out : State m × X) (possible : out ∈ (client.eval E.service s).support) :
    E.pay p out.1 = (out.1, false) :=
  E.replay_rejected p out.1 (E.every_client_remembers client s out possible paid)

end Election
end Dovetail.Institutions.ParticipatoryBudgeting
