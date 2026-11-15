import Dovetail.Protocol.AdaptiveHistory

/-! Two reachable executions distinguish honest-at-decision agreement from
agreement after discarding subsequently corrupted identities. -/
noncomputable section
namespace Dovetail.Examples.AuditRepairs.AdaptiveAgreement
open Protocol.Adaptive

abbrev machine : Machine 2 where
  Input := Bool
  State := Bool × ℕ
  Action _ := Unit
  LocalView _ := Unit
  Leak _ := Unit
  Public := ℕ
  EnvAction := Unit
  EnvView := Unit
  RoundSignal := Unit
  initial early := PMF.pure (early, 0)
  localView _ _ := ()
  honest _ _ := PMF.pure ()
  publicView := Prod.snd
  expose _ _ := ()
  envObserve _ := ()
  signal _ _ := ()
  step s _ _ := PMF.pure (s.1, s.2 + 1)

def environment : machine.Environment := fun _ => PMF.pure ()
abbrev context : machine.Context where
  initiallyCorrupt := ∅
  budget := 1
  initial_budget := by simp
  timing := .simultaneous
  active _ := true
  idle _ := ()
  environments := {environment}
  environments_nonempty := ⟨environment, rfl⟩

def attack : machine.Policy Unit where
  initial _ := PMF.pure ()
  corrupt obs _ := PMF.pure (if obs.1 = 0 then ∅ else {0}, ())
  move _ _ _ := PMF.pure ((fun _ => ()), ())

/-- This deliberately tiny protocol emits a false decision by process 0 in the
first round only when `early` is set. Round two emits false from the now-corrupt
process 0 and true from process 1. No consensus correctness is claimed. -/
def decisions (_old s : machine.State) : List (Fin 2 × Bool) :=
  if s.2 = 1 then (if s.1 then [(0, false)] else [])
  else if s.2 = 2 then [(0, false), (1, true)] else []

def expected (early : Bool) : List (machine.DecisionEvent Bool) :=
  (if early then [⟨0, false, True⟩] else []) ++ [⟨0, false, False⟩, ⟨1, true, True⟩]

theorem recorded_law (early : Bool) :
    (machine.runRecorded context attack environment early (fun _ => []) decisions 2).map Prod.snd =
      PMF.pure (expected early) := by
  cases early <;>
    norm_num [Machine.runRecorded, Machine.recordStep, Machine.startWorld, Machine.next,
      Machine.finish, Machine.admit, Machine.observe, Machine.roundSignal,
      context, attack, environment, machine, decisions, expected,
      independent_pure, PMF.pure_bind, PMF.pure_map]

theorem later_garbage_ignored : machine.HonestAtDecisionAgreement (expected false) := by
  intro a ha b hb haHonest hbHonest
  simp only [expected, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem earlier_honest_decision_retained : ¬ machine.HonestAtDecisionAgreement (expected true) := by
  intro h
  have bad := h ⟨0, false, True⟩ (by simp [expected])
    ⟨1, true, True⟩ (by simp [expected]) trivial trivial
  exact Bool.false_ne_true bad

/-- The conventional forever-correct interpretation excludes process 0, which
is corrupted in round two, and accepts this execution. It is a distinct promise. -/
theorem forever_correct_accepts : machine.CorrectProcessAgreement {1} (expected true) := by
  intro a ha b hb ca cb
  simp [expected] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- Both outcomes have positive probability (indeed probability one) under the
same adaptive policy, on their respective input. Projection is Machine.run. -/
theorem reachable (early : Bool) : ∃ w ∈
    (machine.runRecorded context attack environment early (fun _ => []) decisions 2).support,
      w.2 = expected early := by
  have h : expected early ∈ ((machine.runRecorded context attack environment early
    (fun _ => []) decisions 2).map Prod.snd).support := by
    rw [recorded_law]; simp
  exact (PMF.mem_support_map_iff _ _ _).mp h
end Dovetail.Examples.AuditRepairs.AdaptiveAgreement
