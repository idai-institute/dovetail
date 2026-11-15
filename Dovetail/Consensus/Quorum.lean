import Dovetail.Protocol.Verification
import Dovetail.Primitives.Emulation

/-! An authenticated vote board and local quorum-certificate verifier. Honest
replicas execute a persistent vote-once guard; Byzantine replicas can equivocate.
Certificates carry raw signer lists: the receiver deduplicates them and checks
height and provenance against the board. The board is an ideal authentication
substrate, not an implementation of signatures or reliable network delivery. -/
namespace Dovetail.Consensus.Quorum
abbrev Node := Fin 4

structure Config where
  height : ℕ
  faults : Finset Node

structure State where
  issued : Node → Finset Bool
  decided : Node → Option Bool

inductive Action where
  | vote (height : ℕ) (value : Bool)
  | certificate (height : ℕ) (value : Bool) (signers : List Node)
  | idle | malformed
  deriving DecidableEq, Repr

def initial : State := ⟨fun _ => ∅, fun _ => none⟩
def voters (s : State) (value : Bool) : Finset Node := Finset.univ.filter (fun i => value ∈ s.issued i)

def issue (C : Config) (s : State) (i : Node) (value : Bool) : State :=
  if i ∈ C.faults ∨ s.issued i = ∅ then
    {s with issued := Function.update s.issued i (insert value (s.issued i))}
  else s

def accept (s : State) (i : Node) (value : Bool) (signers : List Node) : State :=
  if 3 ≤ signers.toFinset.card ∧ signers.toFinset ⊆ voters s value then
    {s with decided := Function.update s.decided i ((s.decided i).or (some value))}
  else s

def invoke (C : Config) (s : State) (i : Node) : Action → State
  | .vote height value => if height = C.height then issue C s i value else s
  | .certificate height value signers => if height = C.height then accept s i value signers else s
  | .idle | .malformed => s

abbrev HonestUnique (C : Config) (s : State) : Prop := ∀ i, i ∉ C.faults →
  ∀ a ∈ s.issued i, ∀ b ∈ s.issued i, a = b
abbrev Certified (s : State) : Prop := ∀ i value, s.decided i = some value → 3 ≤ (voters s value).card
abbrev Safe (C : Config) (s : State) : Prop := HonestUnique C s ∧ Certified s
abbrev Agreement (s : State) : Prop := ∀ i j a b,
  s.decided i = some a → s.decided j = some b → a = b

theorem initial_safe (C : Config) : Safe C initial := by
  constructor
  · simp [HonestUnique, initial]
  · simp [Certified, initial]

theorem issue_monotone (C : Config) (s : State) (i : Node) (value : Bool) :
    ∀ j, s.issued j ⊆ (issue C s i value).issued j := by
  intro j
  unfold issue
  split
  · by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  · exact Finset.Subset.refl _

theorem voters_monotone {s t : State} (h : ∀ i, s.issued i ⊆ t.issued i) (value : Bool) :
    voters s value ⊆ voters t value := by
  intro i hi
  simp only [voters, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h i hi

theorem issue_safe (C : Config) (s : State) (i : Node) (value : Bool) (safe : Safe C s) :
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

theorem accept_safe (C : Config) (s : State) (i : Node) (value : Bool) (signers : List Node)
    (safe : Safe C s) : Safe C (accept s i value signers) := by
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

theorem invoke_safe (C : Config) (s : State) (i : Node) (action : Action) (safe : Safe C s) :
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

theorem agreement (C : Config) (small : C.faults.card ≤ 1) (s : State) (safe : Safe C s) :
    Agreement s := by
  intro i j a b hi hj
  have left := safe.2 i a hi
  have right := safe.2 j b hj
  obtain ⟨v, hl, hr, honest⟩ := Primitives.honest_quorum_intersection
    Finset.univ (voters s a) (voters s b) C.faults (Finset.subset_univ _) (Finset.subset_univ _)
    (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  exact safe.1 v honest a (Finset.mem_filter.mp hl).2 b (Finset.mem_filter.mp hr).2

theorem wrong_height_vote (C : Config) (s : State) (i : Node) (height : ℕ) (value : Bool)
    (wrong : height ≠ C.height) : invoke C s i (.vote height value) = s := by simp [invoke, wrong]

theorem wrong_height_certificate (C : Config) (s : State) (i : Node) (height : ℕ)
    (value : Bool) (signers : List Node) (wrong : height ≠ C.height) :
    invoke C s i (.certificate height value signers) = s := by simp [invoke, wrong]

theorem duplicates_do_not_form_quorum (s : State) (i signer : Node) (value : Bool) :
    accept s i value [signer, signer, signer] = s := by simp [accept]

theorem decision_final (C : Config) (s : State) (caller i : Node) (action : Action)
    (value : Bool) (old : s.decided i = some value) :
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

noncomputable abbrev arena (C : Config) : Arena 4 where
  State := State
  Event := Unit
  Action := fun _ => Action
  EnvAction := Node
  PrivateType := fun _ => Bool
  View := fun _ => State
  EnvView := Unit
  initial _ := PMF.pure initial
  step s i actions := PMF.pure (invoke C s i (actions i), [])
  observe _ h := History.current h
  envObserve _ := ()

theorem arena_safe (C : Config) (values : (arena C).Types) (profile : (arena C).Profile)
    (environment : (arena C).Environment) (time : ℕ) :
    ∀ h ∈ ((arena C).run values profile environment time).support, Safe C (History.current h) := by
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
end Dovetail.Consensus.Quorum
