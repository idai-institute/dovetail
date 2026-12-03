import Dovetail.Runtime.Ballot
import Mathlib.Data.List.MinMax

/-! A public ballot's computational core. Authentication, durable storage and
network delivery are explicit adapter assumptions. A certificate is unanimous:
one honest signer that never signs two roots suffices for agreement, but any
participant can prevent completion by withholding its signature. -/

namespace Dovetail.Consensus.UnanimousBallot

/-- The selected winner is one of the supplied choices. -/
theorem best_mem (ballots choices : List Nat) (winner : Nat)
    (selected : best ballots choices = some winner) : winner ∈ choices := by
  induction choices generalizing winner with
  | nil => simp [best] at selected
  | cons choice rest ih =>
    simp only [best] at selected
    cases h : best ballots rest with
    | none => simp [h] at selected; simp [← selected]
    | some other =>
      simp only [h] at selected
      split at selected
      · have eq : other = winner := Option.some.inj selected
        subst winner
        exact List.mem_cons_of_mem _ (ih other h)
      · have eq : choice = winner := Option.some.inj selected
        simp [← eq]

/-- A nonempty list always has a selected choice. -/
theorem best_exists (ballots choices : List Nat) (nonempty : choices ≠ []) :
    ∃ winner, best ballots choices = some winner := by
  cases choices with
  | nil => contradiction
  | cons choice rest =>
    simp only [best]
    cases best ballots rest <;> simp

/-- A selected choice has at least as many ballots as every supplied choice. -/
theorem best_maximal (ballots choices : List Nat) (winner : Nat)
    (selected : best ballots choices = some winner) :
    ∀ choice ∈ choices, score ballots choice ≤ score ballots winner := by
  induction choices generalizing winner with
  | nil => simp [best] at selected
  | cons first rest ih =>
    simp only [best] at selected
    cases h : best ballots rest with
    | none =>
      have empty : rest = [] := by
        by_contra ne
        obtain ⟨w, hw⟩ := best_exists ballots rest ne
        simp [h] at hw
      subst rest
      simp [h] at selected
      subst winner
      simp
    | some other =>
      simp only [h] at selected
      have tail := ih other h
      split at selected
      · rename_i larger
        have eq : other = winner := Option.some.inj selected
        subst winner
        intro choice member
        rcases List.mem_cons.mp member with rfl | member
        · omega
        · exact tail choice member
      · rename_i smaller
        have eq : first = winner := Option.some.inj selected
        subst winner
        intro choice member
        rcases List.mem_cons.mp member with rfl | member
        · exact Nat.le_refl _
        · have bound := tail choice member
          omega

/-- Every accepted tally names an in-range choice with maximal ballot count. -/
theorem tally_valid (choices : Nat) (ballots : List Nat) (winner : Nat)
    (selected : tally choices ballots = some winner) :
    winner < choices ∧ ∀ choice < choices, score ballots choice ≤ score ballots winner := by
  unfold tally at selected
  split at selected
  · constructor
    · exact List.mem_range.mp (best_mem ballots _ winner selected)
    · intro choice bound
      exact best_maximal ballots _ winner selected choice (List.mem_range.mpr bound)
  · contradiction

/-- An existing signing lock permits only the exact previously recorded root. -/
theorem lock_preserves_root (old proposed : String)
    (allowed : lockAllowed (some old) proposed = true) : old = proposed := by
  simpa [lockAllowed] using allowed

/-- On an ascending choice list, tied maximal scores select the least index. -/
theorem best_le_of_tied_score (ballots choices : List Nat) (winner : Nat)
    (ordered : choices.Pairwise (· ≤ ·)) (selected : best ballots choices = some winner) :
    ∀ choice ∈ choices, score ballots choice = score ballots winner → winner ≤ choice := by
  induction choices generalizing winner with
  | nil => simp [best] at selected
  | cons first rest ih =>
    obtain ⟨head_le, tail_ordered⟩ := List.pairwise_cons.mp ordered
    simp only [best] at selected
    cases h : best ballots rest with
    | none =>
      simp [h] at selected
      subst winner
      intro choice member _
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.le_refl _
      · exact head_le choice member
    | some other =>
      simp only [h] at selected
      split at selected
      · rename_i larger
        have eq : other = winner := Option.some.inj selected
        subst winner
        intro choice member tied
        rcases List.mem_cons.mp member with rfl | member
        · omega
        · exact ih other tail_ordered h choice member tied
      · have eq : first = winner := Option.some.inj selected
        subst winner
        intro choice member _
        rcases List.mem_cons.mp member with rfl | member
        · exact Nat.le_refl _
        · exact head_le choice member

/-- Every successful tally resolves a maximal-score tie to the lowest choice index. -/
theorem tally_tie_break (choices : Nat) (ballots : List Nat) (winner : Nat)
    (selected : tally choices ballots = some winner) :
    ∀ choice < choices, score ballots choice = score ballots winner → winner ≤ choice := by
  unfold tally at selected
  split at selected
  · intro choice member tied
    exact best_le_of_tied_score ballots _ winner List.pairwise_le_range selected
      choice (List.mem_range.mpr member) tied
  · contradiction

/-- A trace records a root only after the executable lock guard accepts it. -/
def LockedTrace : Option String → List String → Prop
  | _, [] => True
  | previous, root :: rest => lockAllowed previous root = true ∧ LockedTrace (some root) rest

/-- Every later accepted root equals the value already durably locked. -/
theorem locked_trace_preserves (old : String) (roots : List String)
    (valid : LockedTrace (some old) roots) : ∀ root ∈ roots, root = old := by
  induction roots generalizing old with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨allowed, tail⟩ := valid
    have eq := lock_preserves_root old first allowed
    subst first
    intro root member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact ih old tail root member

/-- Starting with no lock, all roots accepted by a durable trace are identical. -/
theorem locked_trace_unique (roots : List String) (valid : LockedTrace none roots)
    (a b : String) (ha : a ∈ roots) (hb : b ∈ roots) : a = b := by
  cases roots with
  | nil => simp at ha
  | cons first rest =>
    have all : ∀ root ∈ first :: rest, root = first := by
      intro root member
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact locked_trace_preserves first rest valid.2 root member
    exact (all a ha).trans (all b hb).symm

/-- The executable certificate check includes every one of the three roster indices. -/
theorem complete_covers (signers : List Nat) (accepted : complete signers = true) :
    ∀ signer ∈ [0, 1, 2], signer ∈ signers := by
  simp only [complete, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem] at accepted
  intro signer member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · simpa using accepted.1.1.2
  · simpa using accepted.1.2
  · simpa using accepted.2

/-- Two unanimous authenticated certificates agree if one roster member never
attests two different roots. No bound on the other members' software is needed. -/
theorem unanimous_agreement {Node Root : Type} (issued : Node → Root → Prop)
    (roster : List Node) (honest : Node) (member : honest ∈ roster)
    (unique : ∀ a b, issued honest a → issued honest b → a = b)
    (a b : Root) (left : ∀ n ∈ roster, issued n a)
    (right : ∀ n ∈ roster, issued n b) : a = b :=
  unique a b (left honest member) (right honest member)

end Dovetail.Consensus.UnanimousBallot
