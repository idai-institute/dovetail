import Dovetail.Properties.Trace

/-! # Audit: resolution and exclusion do not imply a durable decision

**Review status: not checked by Angelo.**

One transaction with one participant starts, commits with its effect, then aborts
and loses the effect. `Atomicity`, `TransactionResolution`, and
`ExclusiveResolution` all hold on this trace. None states that a decision or
effect persists across time; that is a separate finality requirement.

This is a boundary of the stated predicates, not a proof of a false proposition
or a contradiction of the documented separation of atomicity and finality. -/

namespace DovetailAudit.TransientResolution
open Dovetail Dovetail.Properties

def trace : Trace ℕ := fun time => if time = 0 then 0 else if time = 1 then 1 else 2

def participants (_ : Unit) : Set Unit := Set.univ
def started (_ : Unit) (state : ℕ) : Prop := state = 0
def committed (_ : Unit) (state : ℕ) : Prop := state = 1
def aborted (_ : Unit) (state : ℕ) : Prop := state = 2
def effect (state : ℕ) (_ : Unit) (_ : Unit) : Prop := state = 1

theorem atomicity_implies_exclusive {State Transaction Participant : Type}
    (parties : Transaction → Set Participant)
    (hasEffect : State → Transaction → Participant → Prop)
    (isCommitted isAborted : Transaction → State → Prop) (run : Trace State)
    (ha : Atomicity parties hasEffect isCommitted isAborted run) :
    ExclusiveResolution isCommitted isAborted run := by
  intro time transaction both
  exact (ha.2.2.2 time transaction both.2).1 both.1

theorem atomicity_holds : Atomicity participants effect committed aborted trace := by
  unfold Atomicity AllOrNoneEffects
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro time transaction
    by_cases hc : trace time = 1
    · left
      intro participant membership
      exact hc
    · right
      intro participant membership
      exact hc
  · intro time transaction participant membership hasEffect
    exact hasEffect
  · intro time transaction hc participant membership
    exact hc
  · intro time transaction ha
    constructor
    · intro hc
      dsimp [aborted, committed] at *
      omega
    · intro participant membership he
      dsimp [aborted, effect] at *
      omega

theorem resolution_holds : TransactionResolution started committed aborted trace := by
  intro transaction time hasStart
  have timeZero : time = 0 := by
    by_cases isZero : time = 0
    · exact isZero
    · simp only [started, trace, if_neg isZero] at hasStart
      split_ifs at hasStart
  subst time
  refine ⟨1, by omega, Or.inl ?_⟩
  simp [committed, trace]

theorem exclusive_holds : ExclusiveResolution committed aborted trace := by
  intro time transaction both
  dsimp [committed, aborted] at both
  omega

def CommitFinality : Prop :=
  ∀ earlier later, earlier ≤ later → committed () (trace earlier) →
    committed () (trace later)

theorem commit_then_abort :
    committed () (trace 1) ∧ aborted () (trace 2) ∧ ¬ committed () (trace 2) := by
  simp [committed, aborted, trace]

theorem no_commit_finality : ¬ CommitFinality := by
  intro finality
  have laterCommitted := finality 1 2 (by omega) commit_then_abort.1
  exact commit_then_abort.2.2 laterCommitted

theorem all_three_but_reversal :
    Atomicity participants effect committed aborted trace ∧
    TransactionResolution started committed aborted trace ∧
    ExclusiveResolution committed aborted trace ∧ ¬ CommitFinality :=
  ⟨atomicity_holds, resolution_holds, exclusive_holds, no_commit_finality⟩

end DovetailAudit.TransientResolution

#print axioms DovetailAudit.TransientResolution.all_three_but_reversal
