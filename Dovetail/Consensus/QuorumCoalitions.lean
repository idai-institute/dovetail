import Dovetail.Consensus.Quorum
import Dovetail.Protocol.CoalitionSafety

/-! The adversary controls exactly the configured Byzantine identities. This
avoids checking a stateful attack against a different set of vote-once guards. -/
noncomputable section

namespace Dovetail.Consensus.Quorum

theorem arena_invariant (C : Config) (values : (arena C).Types) :
    (arena C).Invariant values (Safe C) := by
  constructor
  · intro s hs
    have eq : s = initial := by simpa [arena] using hs
    subst s; exact initial_safe C
  · intro s t safe possible
    obtain ⟨i, actions, events, witness⟩ := possible
    have eq : (t, events) = (invoke C s i (actions i), []) := by simpa [arena] using witness
    have state : t = invoke C s i (actions i) := congrArg Prod.fst eq
    rw [state]
    exact invoke_safe C s i (actions i) safe

/-- The configured equivocating identities are exactly the coalition's identities. -/
def AllCoalitionsAgree : Prop := ∀ (C : Config), C.faults.card ≤ 1 →
  ∀ (values : (arena C).Types) (outsiders : (arena C).Profile) (environment : (arena C).Environment)
    (Memory : Type) (attack : (arena C).CoalitionPolicy (↑C.faults : Set Node) Memory)
    (active : (arena C).Hist → Bool) (idle : (i : (↑C.faults : Set Node)) → (arena C).Action i.val)
    (time : ℕ),
    ∀ w ∈ ((arena C).runCoalition values outsiders environment attack active idle time).support,
      Agreement (History.current w.1)

theorem all_coalitions_agree : AllCoalitionsAgree := by
  intro C small values outsiders environment Memory attack active idle time w possible
  exact agreement C small _ ((arena C).runCoalition_invariant values outsiders environment attack active idle
    (arena_invariant C values) time w possible)
/-- Original cross-time agreement on all supported paths, with the same fault identities. -/
noncomputable def AllCoalitionPathsAgree : Prop := ∀ (C : Config), C.faults.card ≤ 1 →
  ∀ (values : (arena C).Types) (outsiders : (arena C).Profile) (environment : (arena C).Environment)
    (Memory : Type) (attack : (arena C).CoalitionPolicy (↑C.faults : Set Node) Memory)
    (active : (arena C).Hist → Bool) (idle : (i : (↑C.faults : Set Node)) → (arena C).Action i.val)
    (trace : Trace ((arena C).CoalitionWorld Memory)),
    trace ∈ (arena C).CoalitionExecutions values outsiders environment attack active idle →
    Properties.Agreement (↑C.faults : Set Node)ᶜ (fun s i => s.decided i)
      (fun t => History.current (trace t).1)

theorem all_coalition_paths_agree : AllCoalitionPathsAgree := by
  intro C small values outsiders environment Memory attack active idle trace execution
  have safe := (arena C).coalition_invariant_all_paths values outsiders environment attack active idle
    (arena_invariant C values) execution
  apply Properties.agreement_of_persistence
  · intro t i _ j _ a b ha hb
    exact agreement C small _ (safe t) i j a b ha hb
  · apply Properties.finality_of_step
    intro t i value old
    have possible := (arena C).coalitionNext_possible values outsiders environment attack active idle (execution.2 t)
    obtain ⟨caller, actions, events, witness⟩ := possible
    have eq : (History.current (trace (t+1)).1, events) =
        (invoke C (History.current (trace t).1) caller (actions caller), []) := by simpa [arena] using witness
    have state := congrArg Prod.fst eq
    change (History.current (trace (t+1)).1).decided i = some value
    change History.current (trace (t+1)).1 = invoke C (History.current (trace t).1) caller (actions caller) at state
    rw [state]
    exact decision_final C _ caller i (actions caller) value old
end Dovetail.Consensus.Quorum
