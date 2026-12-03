import Dovetail.Probability
import Mathlib.Data.Finset.Card

noncomputable section

namespace Dovetail.Primitives

theorem honest_quorum_intersection
    {V : Type} [DecidableEq V]
    (universeSet left right faults : Finset V)
    (hl : left ⊆ universeSet) (hr : right ⊆ universeSet)
    (hsize : universeSet.card + faults.card < left.card + right.card) :
    ∃ v, v ∈ left ∧ v ∈ right ∧ v ∉ faults := by
  classical
  by_contra h
  have hinter : left ∩ right ⊆ faults := by
    intro v hv
    obtain ⟨hvl, hvr⟩ := Finset.mem_inter.mp hv
    by_contra hvf
    exact h ⟨v, hvl, hvr, hvf⟩
  have hunion : left ∪ right ⊆ universeSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvl | hvr
    · exact hl hvl
    · exact hr hvr
  have hi := Finset.card_le_card hinter
  have hu := Finset.card_le_card hunion
  have hc := Finset.card_union_add_card_inter left right
  omega

/-- A quorum intersection gives agreement only after proving that honest voters
    cannot authenticate conflicting values in the certificate's scope. Locks and
    view changes in a multi-round consensus protocol must establish that premise. -/
theorem quorum_certificate_unique {V Value : Type} [DecidableEq V]
    (universeSet left right faults : Finset V) (signed : V → Value → Prop)
    (a b : Value) (hl : left ⊆ universeSet) (hr : right ⊆ universeSet)
    (hsize : universeSet.card + faults.card < left.card + right.card)
    (leftSigned : ∀ v ∈ left, signed v a) (rightSigned : ∀ v ∈ right, signed v b)
    (honestUnique : ∀ v, v ∉ faults → signed v a → signed v b → a = b) : a = b := by
  obtain ⟨v, hvl, hvr, hvf⟩ := honest_quorum_intersection universeSet left right faults hl hr hsize
  exact honestUnique v hvf (leftSigned v hvl) (rightSigned v hvr)

-- keep: Context and Attack are to be instantiated with executable interactive programs.
-- Their admissibility predicates must enforce declared resource bounds.
structure Experiment (Context : Type) where
  Attack : Type
  allowedAttack : Attack → Prop
  run : ℕ → Attack → Context → PMF Bool

def acceptProbability {Context : Type} (E : Experiment Context)
    (security : ℕ) (attack : E.Attack) (context : Context) : ℝ :=
  ((E.run security attack context) true).toReal

-- keep: One simulator per real attack, fixed before quantifying over contexts.
structure Emulation {Context : Type} (real ideal : Experiment Context)
    (allowedContext : Context → Prop) (error : ℕ → ℝ) where
  simulate : real.Attack → ideal.Attack
  allowed : ∀ attack, real.allowedAttack attack →
    ideal.allowedAttack (simulate attack)
  nonnegative : ∀ security, 0 ≤ error security
  close : ∀ security attack context,
    real.allowedAttack attack → allowedContext context →
    |acceptProbability real security attack context -
     acceptProbability ideal security (simulate attack) context| ≤
      error security

def Emulation.comp {Context : Type}
    {real middle ideal : Experiment Context}
    {allowedContext : Context → Prop} {firstError secondError : ℕ → ℝ}
    (first : Emulation real middle allowedContext firstError)
    (second : Emulation middle ideal allowedContext secondError) :
    Emulation real ideal allowedContext
      (fun security => firstError security + secondError security) where
  simulate attack := second.simulate (first.simulate attack)
  allowed attack ha := second.allowed _ (first.allowed attack ha)
  nonnegative security :=
    add_nonneg (first.nonnegative security) (second.nonnegative security)
  close security attack context ha hc := by
    have h₁ := first.close security attack context ha hc
    have h₂ := second.close security (first.simulate attack) context
      (first.allowed attack ha) hc
    exact le_trans (abs_sub_le _ _ _) (add_le_add h₁ h₂)

end Dovetail.Primitives
