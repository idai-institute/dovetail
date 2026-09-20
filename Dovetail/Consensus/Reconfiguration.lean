import Dovetail.Consensus.Quorum
import Dovetail.Protocol.Script

/-! Crash-fault committee handover. Old committee {0,1,2} and new committee
{1,2,3} use two votes. A joint certificate first establishes a local checkpoint;
new-committee commits must match it. Honest vote locks persist across handover.
No Byzantine voter is assumed here: majority quorums of three do not tolerate one
Byzantine equivocation. Authentication and persistence are substrate contracts. -/
namespace Dovetail.Consensus.Reconfiguration
open Quorum (Node)
def oldCommittee : Finset Node := {0,1,2}
def newCommittee : Finset Node := {1,2,3}
def config : Quorum.Config := ⟨7, ∅⟩

structure State where
  board : Quorum.State
  installed : Node → Option Bool
  decided : Node → Option Bool

def initial : State := ⟨Quorum.initial, fun _ => none, fun _ => none⟩
inductive Action where
  | vote (height : ℕ) (value : Bool)
  | oldCommit (height : ℕ) (value : Bool) (signers : List Node)
  | installJoint (height : ℕ) (value : Bool) (signers : List Node)
  | newCommit (height : ℕ) (value : Bool) (signers : List Node)
  | idle | malformed
  deriving DecidableEq, Repr

abbrev OldQuorum (signers : Finset Node) : Prop := 2 ≤ (signers ∩ oldCommittee).card
abbrev NewQuorum (signers : Finset Node) : Prop := 2 ≤ (signers ∩ newCommittee).card
abbrev Authentic (s : State) (value : Bool) (signers : List Node) : Prop :=
  signers.toFinset ⊆ Quorum.voters s.board value
abbrev Witness (s : State) (value : Bool) : Prop := OldQuorum (Quorum.voters s.board value)

def invoke (s : State) (i : Node) : Action → State
  | .vote height value => if height = 7 then {s with board := Quorum.issue config s.board i value} else s
  | .oldCommit height value signers =>
    if height = 7 ∧ Authentic s value signers ∧ OldQuorum signers.toFinset then
      {s with decided := Function.update s.decided i ((s.decided i).or (some value))} else s
  | .installJoint height value signers =>
    if height = 7 ∧ Authentic s value signers ∧ OldQuorum signers.toFinset ∧ NewQuorum signers.toFinset then
      {s with installed := Function.update s.installed i ((s.installed i).or (some value))} else s
  | .newCommit height value signers =>
    if height = 7 ∧ Authentic s value signers ∧ NewQuorum signers.toFinset ∧ s.installed i = some value then
      {s with decided := Function.update s.decided i ((s.decided i).or (some value))} else s
  | .idle | .malformed => s

abbrev Safe (s : State) : Prop := Quorum.HonestUnique config s.board ∧
  (∀ i value, s.installed i = some value → Witness s value) ∧
  (∀ i value, s.decided i = some value → Witness s value)
abbrev Agreement (s : State) : Prop := ∀ i j a b,
  s.decided i = some a → s.decided j = some b → a = b

theorem initial_safe : Safe initial := by
  simp [Safe, initial, Quorum.HonestUnique, Quorum.initial]

theorem witness_of_certificate (s : State) (value : Bool) (signers : List Node)
    (authentic : Authentic s value signers) (quorum : OldQuorum signers.toFinset) : Witness s value := by
  exact le_trans quorum (Finset.card_le_card (Finset.inter_subset_inter_right authentic))

theorem update_preserves (s : State) (entries : Node → Option Bool)
    (certified : ∀ j v, entries j = some v → Witness s v)
    (i : Node) (value : Bool) (valid : Witness s value) :
    ∀ j v, Function.update entries i ((entries i).or (some value)) j = some v → Witness s v := by
  intro j v result
  by_cases eq : j = i
  · subst j
    simp only [Function.update_self] at result
    cases old : entries i with
    | none =>
      have same : value = v := by simpa [old] using result
      subst v
      exact valid
    | some previous =>
      have same : previous = v := by simpa [old] using result
      subst v; exact certified i previous old
  · exact certified j v (by simpa [Function.update_of_ne eq] using result)

theorem issue_safe (s : State) (i : Node) (value : Bool) (safe : Safe s) :
    Safe {s with board := Quorum.issue config s.board i value} := by
  have unique : Quorum.HonestUnique config (Quorum.issue config s.board i value) := by
    by_cases allowed : i ∈ config.faults ∨ s.board.issued i = ∅
    · intro j honest a ha b hb
      simp only [Quorum.issue, if_pos allowed] at ha hb
      by_cases eq : j = i
      · subst j
        have empty : s.board.issued i = ∅ := allowed.resolve_left honest
        simp [empty] at ha hb
        exact ha.trans hb.symm
      · simp only [Function.update_of_ne eq] at ha hb
        exact safe.1 j honest a ha b hb
    · simpa only [Quorum.issue, if_neg allowed] using safe.1
  have monotone : ∀ v, Witness s v → Witness {s with board := Quorum.issue config s.board i value} v := by
    intro v old
    exact le_trans old (Finset.card_le_card (Finset.inter_subset_inter_right
      (Quorum.voters_monotone (Quorum.issue_monotone config s.board i value) v)))
  exact ⟨unique, fun j v h => monotone v (safe.2.1 j v h), fun j v h => monotone v (safe.2.2 j v h)⟩

theorem invoke_safe (s : State) (i : Node) (action : Action) (safe : Safe s) : Safe (invoke s i action) := by
  cases action with
  | vote height value =>
    simp only [invoke]; split
    · exact issue_safe s i value safe
    · exact safe
  | oldCommit height value signers =>
    simp only [invoke]; split
    · rename_i valid
      exact ⟨safe.1, safe.2.1, update_preserves s s.decided safe.2.2 i value
        (witness_of_certificate s value signers valid.2.1 valid.2.2)⟩
    · exact safe
  | installJoint height value signers =>
    simp only [invoke]; split
    · rename_i valid
      exact ⟨safe.1, update_preserves s s.installed safe.2.1 i value
        (witness_of_certificate s value signers valid.2.1 valid.2.2.1), safe.2.2⟩
    · exact safe
  | newCommit height value signers =>
    simp only [invoke]; split
    · rename_i valid
      exact ⟨safe.1, safe.2.1, update_preserves s s.decided safe.2.2 i value
        (safe.2.1 i value valid.2.2.2)⟩
    · exact safe
  | idle => exact safe
  | malformed => exact safe

theorem agreement (s : State) (safe : Safe s) : Agreement s := by
  intro i j a b hi hj
  have left := safe.2.2 i a hi
  have right := safe.2.2 j b hj
  have count : oldCommittee.card = 3 := by decide
  obtain ⟨v, hl, hr, _⟩ := Primitives.honest_quorum_intersection
    oldCommittee (Quorum.voters s.board a ∩ oldCommittee) (Quorum.voters s.board b ∩ oldCommittee)
    (∅ : Finset Node) Finset.inter_subset_right Finset.inter_subset_right
    (by simp only [Finset.card_empty]; omega)
  exact safe.1 v (by simp [config]) a (Finset.mem_filter.mp (Finset.mem_inter.mp hl).1).2
    b (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2
theorem decision_final (s : State) (caller i : Node) (action : Action)
    (value : Bool) (old : s.decided i = some value) :
    (invoke s caller action).decided i = some value := by
  cases action <;> simp only [invoke]
  · split <;> exact old
  · split
    · by_cases eq : i = caller
      · subst i; simp [old]
      · simpa [Function.update_of_ne eq] using old
    · exact old
  · split <;> exact old
  · split
    · by_cases eq : i = caller
      · subst i; simp [old]
      · simpa [Function.update_of_ne eq] using old
    · exact old
  · exact old
  · exact old

abbrev Command := Node × Action
def step (s : State) (c : Command) : State := invoke s c.1 c.2
def execute (commands : List Command) : State := commands.foldl step initial

theorem execute_safe (commands : List Command) : Safe (execute commands) := by
  have general : ∀ (cs : List Command) (s : State), Safe s → Safe (cs.foldl step s) := by
    intro cs
    induction cs with
    | nil => intro s h; exact h
    | cons c rest ih => intro s h; exact ih _ (invoke_safe s c.1 c.2 h)
  exact general commands initial initial_safe

noncomputable def service := Protocol.commandService initial step
noncomputable def program (commands : List Command) := Protocol.script commands

theorem interpreter_agreement (commands : List Command) :
    Protocol.Program.run service (program commands) = PMF.pure (execute commands, ()) :=
  Protocol.run_script initial step commands
end Dovetail.Consensus.Reconfiguration
