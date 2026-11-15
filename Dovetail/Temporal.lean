import Dovetail.Prelude

namespace Dovetail
abbrev Trace (S : Type*) := ℕ → S
abbrev TraceProperty (S : Type*) := Trace S → Prop
abbrev Hyperproperty (S : Type*) := Set (Trace S) → Prop

namespace Temporal
variable {S : Type*}
def Always (P : S → Prop) (ρ : Trace S) : Prop := ∀ t, P (ρ t)
def Eventually (P : S → Prop) (ρ : Trace S) : Prop := ∃ t, P (ρ t)
def InfinitelyOften (P : S → Prop) (ρ : Trace S) : Prop := ∀ t, ∃ u ≥ t, P (ρ u)
def EventuallyAlways (P : S → Prop) (ρ : Trace S) : Prop := ∃ t, ∀ u ≥ t, P (ρ u)
/-- Once true, the predicate remains true at every later time. -/
def Persistent (P : S → Prop) (ρ : Trace S) : Prop :=
  ∀ t u, t ≤ u → P (ρ t) → P (ρ u)

theorem persistent_of_step {P : S → Prop} {ρ : Trace S}
    (step : ∀ t, P (ρ t) → P (ρ (t + 1))) : Persistent P ρ := by
  intro t u le old
  induction u, le using Nat.le_induction with
  | base => exact old
  | succ k _ ih => exact step k ih

def LeadsTo (P Q : S → Prop) (ρ : Trace S) : Prop :=
  ∀ t, P (ρ t) → ∃ u ≥ t, Q (ρ u)
def Within (k : ℕ) (P Q : S → Prop) (ρ : Trace S) : Prop :=
  ∀ t, P (ρ t) → ∃ u, t ≤ u ∧ u ≤ t + k ∧ Q (ρ u)
def Once (P : S → Prop) (ρ : Trace S) (t : ℕ) : Prop := ∃ u ≤ t, P (ρ u)
def Until (P Q : S → Prop) (ρ : Trace S) : Prop :=
  ∃ t, Q (ρ t) ∧ ∀ u < t, P (ρ u)

theorem within_leadsTo {k : ℕ} {P Q : S → Prop} {ρ : Trace S}
    (h : Within k P Q ρ) : LeadsTo P Q ρ := by
  intro t ht
  obtain ⟨u, htu, _, hu⟩ := h t ht
  exact ⟨u, htu, hu⟩
theorem leadsTo_trans {P Q R : S → Prop} {ρ : Trace S}
    (h : LeadsTo P Q ρ) (g : LeadsTo Q R ρ) : LeadsTo P R ρ := by
  intro t ht
  obtain ⟨u, htu, hu⟩ := h t ht
  obtain ⟨v, huv, hv⟩ := g u hu
  exact ⟨v, htu.trans huv, hv⟩

def Execution (initial : S → Prop) (step : S → S → Prop) (ρ : Trace S) : Prop :=
  initial (ρ 0) ∧ ∀ t, step (ρ t) (ρ (t + 1))

theorem invariant {initial I : S → Prop} {step : S → S → Prop}
    (hinit : ∀ s, initial s → I s)
    (hstep : ∀ s s', I s → step s s' → I s')
    {ρ : Trace S} (hρ : Execution initial step ρ) : Always I ρ := by
  intro t
  induction t with
  | zero => exact hinit _ hρ.1
  | succ t ih => exact hstep _ _ ih (hρ.2 t)

/-- A natural-number rank strictly decreasing on every nonterminal step gives
    a concrete transition bound. Stuttering requires a separate progress/fairness argument. -/
theorem rank_termination {done : S → Prop} {rank : S → ℕ} {ρ : Trace S}
    (decreases : ∀ t, ¬ done (ρ t) → rank (ρ (t + 1)) < rank (ρ t)) :
    ∃ t ≤ rank (ρ 0), done (ρ t) := by
  by_contra hn
  have never : ∀ t ≤ rank (ρ 0), ¬ done (ρ t) := by
    intro t ht hd
    exact hn ⟨t, ht, hd⟩
  have bound : ∀ t ≤ rank (ρ 0) + 1, rank (ρ t) + t ≤ rank (ρ 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        intro ht
        have ih' := ih (by omega)
        have dec := decreases t (never t (by omega))
        omega
  have := bound (rank (ρ 0) + 1) (le_refl _)
  omega

theorem map_safety {T : Type*} (f : S → T) {P : T → Prop} {ρ : Trace S}
    (h : Always (P ∘ f) ρ) : Always P (f ∘ ρ) := h
end Temporal
end Dovetail
