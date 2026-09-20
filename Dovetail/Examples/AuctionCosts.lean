import Dovetail.Examples.AuctionEnvironment

noncomputable section
namespace Dovetail.Examples.Auction.Server

def truthfulActions (values : arena.Types) : Fin 3 → Player → Action :=
  fun round i => if round = 0 then .submit 0 (values i) else .silence

def honestTrace (values : arena.Types) (faults : Fin 3 → List Interruption) : List Command :=
  session faults (truthfulActions values)

theorem honest_trace_state (values : arena.Types) (faults : Fin 3 → List Interruption) :
    project (run initial (honestTrace values faults)) = runPlans (recommendations values) 3 := by
  rw [honestTrace, session_projects]
  rfl

theorem honest_net_payoff (values : arena.Types) (i : Player) (fee rate : ℝ)
    (faults : Fin 3 → List Interruption) :
    netUtility values i fee rate (honestTrace values faults) =
      truthfulUtility values i - cost fee rate (honestTrace values faults) i := by
  unfold netUtility
  rw [honest_trace_state]
  rfl

/-- The cost tolerance compares actual server trace payoffs on both sides. -/
theorem approximate_net_incentive (values : arena.Types) (i : Player) (fee rate : ℝ)
    (faults : Fin 3 → List Interruption) (attackTrace : List Command)
    (hf : 0 ≤ fee) (hr : 0 ≤ rate)
    (admitted : Admitted values {i} 3 (project (run initial attackTrace)))
    (slots : ℕ) (bounded : (honestTrace values faults).length ≤ slots) :
    netUtility values i fee rate attackTrace ≤
      netUtility values i fee rate (honestTrace values faults) + (fee + 3 * rate) * slots := by
  rw [honest_net_payoff]
  have gross := settled_utility_upper values i _ admitted
  have nonnegative := cost_nonnegative fee rate attackTrace i hf hr
  have bound := cost_bound fee rate (honestTrace values faults) i hf hr slots bounded
  unfold netUtility
  linarith


/-- Once truthful outsiders' reports bind, even arbitrary later messages cannot
rewrite them. This includes retries, aborts and malformed submissions. -/
theorem binding_step (values : arena.Types) (C : Set Player) (time : ℕ) (s : Auction.State)
    (actions : Player → Action) (positive : 0 < time) (before : time < 3)
    (old : Admitted values C time s) : Admitted values C (time + 1) (transition s true actions) := by
  have clock := old.1
  refine ⟨by simpa [clock] using clock_service s actions (by omega), ?_⟩
  intro j hj
  have report : s.admissions j = some (0, values j) := by
    simpa [show time ≠ 0 by omega] using old.2 j hj
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false]
  simp only [transition, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    if_neg (by omega : ¬ 3 ≤ s.clock)]
  split
  · change admit (s.admissions j) (actions j) = _
    rw [report]
    exact admission_replay 0 (values j) (actions j)
  · exact report

/-- Derive the premise of the cost/incentive rule from the actual timed session,
including all interrupted attempts. Only the first committed batch needs truthful
outsider submissions; the implementation enforces their continued binding. -/
theorem timed_session_admitted (values : arena.Types) (i : Player)
    (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action)
    (outside : ∀ j, j ≠ i → actions 0 j = .submit 0 (values j)) :
    Admitted values {i} 3 (project (run initial (session faults actions))) := by
  rw [session_projects]
  have first : Admitted values {i} 1 (transition Auction.initial true (actions 0)) := by
    apply admitted_step values {i} 0 Auction.initial (actions 0) (by omega)
      ⟨rfl, fun _ _ => rfl⟩
    intro j hj
    exact outside j hj
  exact binding_step values {i} 2 _ (actions 2) (by omega) (by omega)
    (binding_step values {i} 1 _ (actions 1) (by omega) (by omega) first)

/-- End-to-end net incentive bound for the timed crash/recovery execution. -/
theorem timed_net_incentive (values : arena.Types) (i : Player) (fee rate : ℝ)
    (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action)
    (hf : 0 ≤ fee) (hr : 0 ≤ rate)
    (outside : ∀ j, j ≠ i → actions 0 j = .submit 0 (values j))
    (delayBound : ℕ) (bounded : ∀ k, (faults k).length ≤ delayBound) :
    netUtility values i fee rate (session faults actions) ≤
      netUtility values i fee rate (honestTrace values faults) +
        (fee + 3 * rate) * (3 * (delayBound + 3) : ℕ) := by
  exact approximate_net_incentive values i fee rate faults (session faults actions) hf hr
    (timed_session_admitted values i faults actions outside) (3 * (delayBound + 3))
    (deadline faults (truthfulActions values) delayBound bounded).2

def feeExample : arena.Types := fun _ => (0 : Bid)

def abstainingTrace : List Command := session (fun _ => [])
  (fun round i => if round = 0 then if i = 3 then .abstain else .submit 0 0 else .silence)

/-- An actual permitted unilateral abstention avoids the submission fee. The
zero-cost IR/Nash guarantees cannot silently be advertised for this fee model. -/
theorem positive_fee_breaks_participation :
    netUtility feeExample 3 1 0 (honestTrace feeExample (fun _ => [])) = -1 ∧
      netUtility feeExample 3 1 0 abstainingTrace = 0 := by
  have honestGross : terminalUtility (feeExample 3)
      (project (run initial (honestTrace feeExample (fun _ => [])))) 3 = 0 := by decide +kernel
  have abstainGross : terminalUtility (feeExample 3)
      (project (run initial abstainingTrace)) 3 = 0 := by decide +kernel
  have honestFees : submissions (honestTrace feeExample (fun _ => [])) 3 = 1 := by decide +kernel
  have abstainFees : submissions abstainingTrace 3 = 0 := by decide +kernel
  simp [netUtility, cost, honestGross, abstainGross, honestFees, abstainFees]
end Dovetail.Examples.Auction.Server
