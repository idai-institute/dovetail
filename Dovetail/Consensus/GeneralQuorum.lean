import Dovetail.Protocol.Verification
import Dovetail.Primitives.Emulation
import Dovetail.Protocol.CoalitionSafety

/-! Arbitrary finite validator counts, decidable value types and quorum thresholds.
Agreement requires `n + faults.card < 2 * threshold`; it is separate from quorum availability.
An authenticated vote board and local quorum-certificate verifier. Honest
replicas execute a persistent vote-once guard; Byzantine replicas can equivocate.
Certificates carry raw signer lists: the receiver deduplicates them and checks
height and provenance against the board. The board is an ideal authentication
substrate, not an implementation of signatures or reliable network delivery. -/
namespace Dovetail.Consensus.GeneralQuorum

structure Config (n : ℕ) where
  height : ℕ
  faults : Finset (Fin n)
  threshold : ℕ

structure State (n : ℕ) (Value : Type) where
  issued : (Fin n) → Finset Value
  decided : (Fin n) → Option Value

inductive Action (n : ℕ) (Value : Type) where
  | vote (height : ℕ) (value : Value)
  | certificate (height : ℕ) (value : Value) (signers : List (Fin n))
  | idle | malformed
  deriving DecidableEq, Repr

variable {n : ℕ} {Value : Type} [DecidableEq Value]

def initial : State n Value := ⟨fun _ => ∅, fun _ => none⟩
def voters (s : State n Value) (value : Value) : Finset (Fin n) := Finset.univ.filter (fun i => value ∈ s.issued i)

def issue (C : Config n) (s : State n Value) (i : (Fin n)) (value : Value) : State n Value :=
  if i ∈ C.faults ∨ s.issued i = ∅ then
    {s with issued := Function.update s.issued i (insert value (s.issued i))}
  else s

def accept (C : Config n) (s : State n Value) (i : (Fin n)) (value : Value) (signers : List (Fin n)) : State n Value :=
  if C.threshold ≤ signers.toFinset.card ∧ signers.toFinset ⊆ voters s value then
    {s with decided := Function.update s.decided i ((s.decided i).or (some value))}
  else s

def invoke (C : Config n) (s : State n Value) (i : (Fin n)) : Action n Value → State n Value
  | .vote height value => if height = C.height then issue C s i value else s
  | .certificate height value signers => if height = C.height then accept C s i value signers else s
  | .idle | .malformed => s

abbrev HonestUnique (C : Config n) (s : State n Value) : Prop := ∀ i, i ∉ C.faults →
  ∀ a ∈ s.issued i, ∀ b ∈ s.issued i, a = b
abbrev Certified (C : Config n) (s : State n Value) : Prop := ∀ i value, s.decided i = some value → C.threshold ≤ (voters s value).card
abbrev Safe (C : Config n) (s : State n Value) : Prop := HonestUnique C s ∧ Certified C s
abbrev Agreement (s : State n Value) : Prop := ∀ i j a b,
  s.decided i = some a → s.decided j = some b → a = b

theorem initial_safe (C : Config n) : Safe C (initial : State n Value) := by
  constructor
  · simp [HonestUnique, initial]
  · simp [Certified, initial]

theorem issue_monotone (C : Config n) (s : State n Value) (i : (Fin n)) (value : Value) :
    ∀ j, s.issued j ⊆ (issue C s i value).issued j := by
  intro j
  unfold issue
  split
  · by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  · exact Finset.Subset.refl _

theorem voters_monotone {s t : State n Value} (h : ∀ i, s.issued i ⊆ t.issued i) (value : Value) :
    voters s value ⊆ voters t value := by
  intro i hi
  simp only [voters, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h i hi

theorem issue_safe (C : Config n) (s : State n Value) (i : (Fin n)) (value : Value) (safe : Safe C s) :
    Safe C (issue C s i value) := by
  have decisions : (issue C s i value).decided = s.decided := by
    unfold issue; split <;> rfl
  constructor
  · by_cases allowed : i ∈ C.faults ∨ s.issued i = ∅
    · intro j honest a ha b hb
      simp only [issue, if_pos allowed] at ha hb
      by_cases eq : j = i
      · subst j
        have empty : s.issued i = ∅ := allowed.resolve_left honest
        simp [empty] at ha hb
        exact ha.trans hb.symm
      · simp only [Function.update_of_ne eq] at ha hb
        exact safe.1 j honest a ha b hb
    · simpa only [issue, if_neg allowed] using safe.1
  · intro j result decision
    rw [decisions] at decision
    exact le_trans (safe.2 j result decision)
      (Finset.card_le_card (voters_monotone (issue_monotone C s i value) result))

theorem accept_safe (C : Config n) (s : State n Value) (i : (Fin n)) (value : Value) (signers : List (Fin n))
    (safe : Safe C s) : Safe C (accept C s i value signers) := by
  unfold accept
  split
  · rename_i valid
    constructor
    · exact safe.1
    · intro j result decision
      by_cases eq : j = i
      · subst j
        simp only [Function.update_self] at decision
        cases old : s.decided i with
        | none =>
          simp only [old, Option.none_or, Option.some.injEq] at decision
          subst result
          exact le_trans valid.1 (Finset.card_le_card valid.2)
        | some previous =>
          have same : previous = result := by simpa [old] using decision
          subst result
          exact safe.2 i previous old
      · exact safe.2 j result (by simpa [Function.update_of_ne eq] using decision)
  · exact safe

theorem invoke_safe (C : Config n) (s : State n Value) (i : (Fin n)) (action : Action n Value) (safe : Safe C s) :
    Safe C (invoke C s i action) := by
  cases action with
  | vote height value =>
    simp only [invoke]; split
    · exact issue_safe C s i value safe
    · exact safe
  | certificate height value signers =>
    simp only [invoke]; split
    · exact accept_safe C s i value signers safe
    · exact safe
  | idle => exact safe
  | malformed => exact safe

theorem agreement (C : Config n) (small : n + C.faults.card < 2 * C.threshold) (s : State n Value) (safe : Safe C s) :
    Agreement s := by
  intro i j a b hi hj
  have left := safe.2 i a hi
  have right := safe.2 j b hj
  obtain ⟨v, hl, hr, honest⟩ := Primitives.honest_quorum_intersection
    Finset.univ (voters s a) (voters s b) C.faults (Finset.subset_univ _) (Finset.subset_univ _)
    (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  exact safe.1 v honest a (Finset.mem_filter.mp hl).2 b (Finset.mem_filter.mp hr).2

theorem wrong_height_vote (C : Config n) (s : State n Value) (i : (Fin n)) (height : ℕ) (value : Value)
    (wrong : height ≠ C.height) : invoke C s i (.vote height value) = s := by simp [invoke, wrong]

theorem wrong_height_certificate (C : Config n) (s : State n Value) (i : (Fin n)) (height : ℕ)
    (value : Value) (signers : List (Fin n)) (wrong : height ≠ C.height) :
    invoke C s i (.certificate height value signers) = s := by simp [invoke, wrong]

theorem duplicates_do_not_form_quorum (C : Config n) (threshold : 1 < C.threshold) (s : State n Value) (i signer : (Fin n)) (value : Value) :
    accept C s i value [signer, signer, signer] = s := by simp [accept, Nat.not_le.mpr threshold]

theorem decision_final (C : Config n) (s : State n Value) (caller i : (Fin n)) (action : Action n Value)
    (value : Value) (old : s.decided i = some value) :
    (invoke C s caller action).decided i = some value := by
  cases action <;> simp only [invoke]
  · split
    · unfold issue; split <;> exact old
    · exact old
  · split
    · unfold accept; split
      · by_cases eq : i = caller
        · subst i; simp [old]
        · simpa [Function.update_of_ne eq] using old
      · exact old
    · exact old
  · exact old
  · exact old

noncomputable abbrev arena (C : Config n) : Arena n where
  State := State n Value
  Event := Unit
  Action := fun _ => Action n Value
  EnvAction := (Fin n)
  PrivateType := fun _ => Value
  View := fun _ => State n Value
  EnvView := Unit
  initial _ := PMF.pure initial
  step s i actions := PMF.pure (invoke C s i (actions i), [])
  observe _ h := History.current h
  envObserve _ := ()

theorem arena_safe (C : Config n) (values : (arena (Value := Value) C).Types) (profile : (arena (Value := Value) C).Profile)
    (environment : (arena (Value := Value) C).Environment) (time : ℕ) :
    ∀ h ∈ ((arena (Value := Value) C).run values profile environment time).support, Safe C (History.current h) := by
  apply Arena.run_invariant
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
theorem arena_invariant (C : Config n) (values : (arena (Value := Value) C).Types) :
    (arena (Value := Value) C).Invariant values (Safe C) := by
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

theorem coalition_cross_time_agreement (C : Config n) (threshold : n + C.faults.card < 2 * C.threshold)
    (values : (arena (Value := Value) C).Types) (outsiders : (arena (Value := Value) C).Profile)
    (environment : (arena (Value := Value) C).Environment) (Memory : Type)
    (attack : (arena (Value := Value) C).CoalitionPolicy (↑C.faults : Set (Fin n)) Memory)
    (active : (arena (Value := Value) C).Hist → Bool)
    (idle : (i : (↑C.faults : Set (Fin n))) → (arena (Value := Value) C).Action i.val)
    (trace : Trace ((arena (Value := Value) C).CoalitionWorld Memory))
    (execution : trace ∈ (arena (Value := Value) C).CoalitionExecutions values outsiders environment attack active idle) :
    Properties.Agreement (↑C.faults : Set (Fin n))ᶜ (fun s i => s.decided i)
      (fun time => History.current (trace time).1) := by
  have safe := (arena (Value := Value) C).coalition_invariant_all_paths values outsiders environment attack active idle
    (arena_invariant C values) execution
  apply Properties.agreement_of_persistence
  · intro time i _ j _ a b ha hb
    exact agreement C threshold _ (safe time) i j a b ha hb
  · apply Properties.finality_of_step
    intro time i value old
    have possible := (arena (Value := Value) C).coalitionNext_possible values outsiders environment attack active idle (execution.2 time)
    obtain ⟨caller, actions, events, witness⟩ := possible
    have eq : (History.current (trace (time+1)).1, events) =
        (invoke C (History.current (trace time).1) caller (actions caller), []) := by simpa [arena] using witness
    have state := congrArg Prod.fst eq
    change (History.current (trace (time+1)).1).decided i = some value
    change History.current (trace (time+1)).1 = invoke C (History.current (trace time).1) caller (actions caller) at state
    rw [state]
    exact decision_final C _ caller i (actions caller) value old

theorem standard_threshold (faultBound : ℕ) (faults : Finset (Fin (3*faultBound+1)))
    (small : faults.card ≤ faultBound) :
    (3*faultBound+1) + faults.card < 2*(2*faultBound+1) ∧
      2*faultBound+1 ≤ (3*faultBound+1) - faults.card := by omega
end Dovetail.Consensus.GeneralQuorum
