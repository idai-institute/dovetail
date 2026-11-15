import Dovetail.Protocol.Verification

/-! # Audit: `Model.Safety` cannot express history-dependent safety

**Review status: not checked by Angelo.**

`Verification.Model.Safety I` applies `I` only to `History.current h`, so it depends
only on the set of reachable states, not on the order in which they are reached.

The requirement used here is *no rollback*: along every reachable history the
state never decreases (cf. Raft's "Leader Append-Only", or monotone nonces).
It is a safety property in the Alpern–Schneider sense: every violation has a
finite bad prefix.

We build a family of one-counter models `counter a b` (start at `a`, then move to
`b` forever) over the same state type `ℕ`, and prove:

* `safety_iff`: `(counter a b).Safety I ↔ I a ∧ I b`, for every `I`;
* `noRollback_iff`: no rollback holds exactly when `a ≤ b`;
* `no_snapshot_invariant`: no `I : ℕ → Prop` gives
  `(counter a b).Safety I ↔ NoRollback a b` for all `a b`.
  `counter 0 1` and `counter 1 0` have the same reachable states `{0, 1}` but
  disagree on no rollback.

The requirement itself is stated over histories (`HistSafety`), the same shape
as `Model.ResourceBound`; only the snapshot-based `Model.Safety` loses it.

This file is outside the production library and is not imported by `Dovetail.lean`. -/

noncomputable section
namespace DovetailAudit.SnapshotSafety
open Dovetail Dovetail.Verification

/-- A deterministic counter with no players: start at `a`, every step goes to `b`. -/
def counterArena (a b : ℕ) : Arena 0 where
  State := ℕ
  Event := Unit
  Action := fun _ => Unit
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := Unit
  initial := fun _ => PMF.pure a
  step := fun _ _ _ => PMF.pure (b, [])
  observe := fun _ _ => ()
  envObserve := fun _ => ()

def counter (a b : ℕ) : Model 0 where
  arena := counterArena a b
  context :=
    { prior := PMF.pure (fun i => i.elim0)
      environments := Set.univ
      environments_nonempty := ⟨fun _ => PMF.pure (), trivial⟩
      horizon := 0
      utility := fun _ _ _ => 0
      outside := fun i => i.elim0
      integrable := fun _ _ _ _ i => i.elim0 }
  honest := fun i => i.elim0
  substrate := "audit counterexample: one deterministic counter"

/-- States of a history in chronological order (rounds are stored newest first). -/
def statesOf {S EA JA E : Type} (h : History S EA JA E) : List S :=
  h.1 :: h.2.reverse.map (fun r => r.2.2.2)

/-- Safety over whole histories: the same quantifiers as `Model.Safety`,
    without projecting to `History.current`. -/
def HistSafety {n : ℕ} (M : Model n) (P : M.arena.Hist → Prop) : Prop :=
  ∀ θ σ η, η ∈ M.context.environments → ∀ t,
    ∀ h ∈ (M.arena.run θ σ η t).support, P h

/-- No rollback: along every reachable history the counter never decreases. -/
def NoRollback (a b : ℕ) : Prop :=
  HistSafety (counter a b) (fun h => (statesOf h).Chain' (fun x y : ℕ => x ≤ y))

/-! ## Every reachable history is `a` followed by `t` copies of `b` -/

theorem mem_run {a b : ℕ} {θ σ η} {t : ℕ} {h : (counter a b).arena.Hist}
    (hh : h ∈ ((counter a b).arena.run θ σ η t).support) :
    h.1 = a ∧ h.2.length = t ∧ ∀ r ∈ h.2, r.2.2.2 = b := by
  induction t generalizing h with
  | zero =>
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
      have : s = a := by simpa [counter, counterArena] using hs
      exact ⟨this, rfl, by simp [History.start]⟩
  | succ t ih =>
      obtain ⟨h₀, h₀mem, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
      obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp hstep
      obtain ⟨act, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
      obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      have hout : out = (b, []) := by simpa [counter, counterArena] using ho
      obtain ⟨h1, hlen, hrec⟩ := ih h₀mem
      subst hout
      refine ⟨h1, by simp [History.advance, hlen], ?_⟩
      intro r hr
      simp only [History.advance, List.mem_cons] at hr
      rcases hr with rfl | hr
      · rfl
      · exact hrec r hr

/-- Concrete witnesses for the quantifiers (there are no players). -/
def θ₀ (a b : ℕ) : (counter a b).arena.Types := fun i => i.elim0
def σ₀ (a b : ℕ) : (counter a b).arena.Profile := fun i => i.elim0
def η₀ (a b : ℕ) : (counter a b).arena.Environment := fun _ => PMF.pure ()

theorem η₀_mem (a b : ℕ) : η₀ a b ∈ (counter a b).context.environments := trivial

/-- After one round, every supported history is exactly `[a, b]`. -/
theorem exists_run_one (a b : ℕ) :
    ∃ h ∈ ((counter a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 1).support,
      History.current h = b ∧ statesOf h = [a, b] := by
  obtain ⟨h, hh⟩ := PMF.support_nonempty
    ((counter a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 1)
  obtain ⟨h1, hlen, hrec⟩ := mem_run hh
  refine ⟨h, hh, ?_⟩
  obtain ⟨s, l⟩ := h
  match l, hlen, hrec with
  | [r], _, hrec =>
      have hr : r.2.2.2 = b := hrec r (by simp)
      simp only at h1
      exact ⟨by simpa [History.current] using hr, by simp [statesOf, h1, hr]⟩

theorem exists_run_zero (a b : ℕ) :
    ∃ h ∈ ((counter a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 0).support,
      History.current h = a := by
  obtain ⟨h, hh⟩ := PMF.support_nonempty
    ((counter a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 0)
  obtain ⟨h1, hlen, _⟩ := mem_run hh
  refine ⟨h, hh, ?_⟩
  obtain ⟨s, l⟩ := h
  have : l = [] := List.eq_nil_of_length_eq_zero hlen
  subst this
  simpa [History.current] using h1

/-! ## What each notion of safety sees -/

/-- `Model.Safety` sees only the reachable set `{a, b}`. -/
theorem safety_iff (a b : ℕ) (I : ℕ → Prop) :
    (counter a b).Safety I ↔ I a ∧ I b := by
  constructor
  · intro hs
    obtain ⟨h₀, hh₀, hc₀⟩ := exists_run_zero a b
    obtain ⟨h₁, hh₁, hc₁, _⟩ := exists_run_one a b
    have ha := hs (θ₀ a b) (σ₀ a b) (η₀ a b) (η₀_mem a b) 0 h₀ hh₀
    have hb := hs (θ₀ a b) (σ₀ a b) (η₀ a b) (η₀_mem a b) 1 h₁ hh₁
    rw [hc₀] at ha
    rw [hc₁] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩ θ σ η _ t h hh
    obtain ⟨h1, _, hrec⟩ := mem_run hh
    obtain ⟨s, l⟩ := h
    cases l with
    | nil => simpa [History.current, ← h1] using ha
    | cons r l =>
        have hr : r.2.2.2 = b := hrec r (by simp)
        simpa [History.current, hr] using hb

theorem chain_of_const {a b : ℕ} (hab : a ≤ b) :
    ∀ l : List ℕ, (∀ x ∈ l, x = b) → (a :: l).Chain' (fun x y : ℕ => x ≤ y) := by
  intro l
  induction l generalizing a with
  | nil => intro _; simp
  | cons x l ih =>
      intro hl
      have hx : x = b := hl x (by simp)
      subst hx
      exact List.chain'_cons.mpr
        ⟨hab, ih le_rfl (fun y hy => hl y (List.mem_cons_of_mem _ hy))⟩

/-- The history-level requirement sees the order: it holds exactly when `a ≤ b`. -/
theorem noRollback_iff (a b : ℕ) : NoRollback a b ↔ a ≤ b := by
  constructor
  · intro hn
    obtain ⟨h, hh, _, hs⟩ := exists_run_one a b
    have := hn (θ₀ a b) (σ₀ a b) (η₀ a b) (η₀_mem a b) 1 h hh
    simp only [hs] at this
    simpa using this
  · intro hab θ σ η _ t h hh
    obtain ⟨h1, _, hrec⟩ := mem_run hh
    unfold statesOf
    rw [h1]
    refine chain_of_const hab _ ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hrec r (List.mem_reverse.mp hr)

/-! ## The counterexample -/

theorem counter01_safe : NoRollback 0 1 := (noRollback_iff 0 1).mpr (by decide)
theorem counter10_unsafe : ¬ NoRollback 1 0 := fun h => by
  have := (noRollback_iff 1 0).mp h
  omega

/-- Same reachable states, same verdict from every snapshot invariant. -/
theorem same_snapshot_verdict (I : ℕ → Prop) :
    (counter 0 1).Safety I ↔ (counter 1 0).Safety I := by
  rw [safety_iff, safety_iff, and_comm]

/-- **Main result.** No state invariant makes `Model.Safety` coincide with no rollback,
    uniformly over models with state type `ℕ`. -/
theorem no_snapshot_invariant :
    ¬ ∃ I : ℕ → Prop, ∀ a b : ℕ, (counter a b).Safety I ↔ NoRollback a b := by
  rintro ⟨I, hI⟩
  have h01 : (counter 0 1).Safety I := (hI 0 1).mpr counter01_safe
  exact counter10_unsafe ((hI 1 0).mp ((same_snapshot_verdict I).mp h01))

/-! ## A passing certificate with a false safety label -/

/-- The descending run stays within a genuine, nontrivial state bound. -/
theorem rollback_bounded : (counter 1 0).Safety (fun (s : ℕ) => s ≤ 1) :=
  (safety_iff 1 0 _).mpr ⟨by omega, by omega⟩

/-- The name is only a report label; the checked statement is the state bound. -/
def rollbackBundle : Bundle 0 where
  model := counter 1 0
  requirements := [{ name := "safety/no-rollback",
                     statement := (counter 1 0).Safety (fun (s : ℕ) => s ≤ 1) }]
  nonempty := by simp
  unique_names := by simp

theorem rollbackCertificate : Certificate rollbackBundle := by
  intro requirement listed
  simp only [rollbackBundle, List.mem_singleton] at listed
  subst requirement
  exact rollback_bounded

/-- Certification does not imply the safety property advertised by its label. -/
theorem certified_but_rollback :
    Certificate rollbackBundle ∧ ¬ NoRollback 1 0 :=
  ⟨rollbackCertificate, counter10_unsafe⟩

theorem certificate_not_no_rollback :
    ¬ (Certificate rollbackBundle → NoRollback 1 0) :=
  fun implication => counter10_unsafe (implication rollbackCertificate)

/-! ## The fix: a history variable in the arena state

`logged a b` is the same counter, but its state is `(prev, cur)`. The step updates
`cur` exactly as `counter a b` does and records the old `cur` in `prev`; nothing
reads `prev` (`logged_step`). Now one state invariant, `prev ≤ cur`, captures
no rollback of the original counter for every `a b` (`logged_expresses`). -/

def loggedArena (a b : ℕ) : Arena 0 where
  State := ℕ × ℕ
  Event := Unit
  Action := fun _ => Unit
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := Unit
  initial := fun _ => PMF.pure (a, a)
  step := fun s _ _ => PMF.pure ((s.2, b), [])
  observe := fun _ _ => ()
  envObserve := fun _ => ()

def logged (a b : ℕ) : Model 0 where
  arena := loggedArena a b
  context :=
    { prior := PMF.pure (fun i => i.elim0)
      environments := Set.univ
      environments_nonempty := ⟨fun _ => PMF.pure (), trivial⟩
      horizon := 0
      utility := fun _ _ _ => 0
      outside := fun i => i.elim0
      integrable := fun _ _ _ _ i => i.elim0 }
  honest := fun i => i.elim0
  substrate := "audit counterexample: counter with a previous-value history variable"

/-- History-variable discipline: the logged step is the original step on `cur`,
    plus recording the old `cur`; the original dynamics never read `prev`. -/
theorem logged_step (a b : ℕ) (s : ℕ × ℕ) (e : Unit) (act : Joint (fun _ : Fin 0 => Unit)) :
    (loggedArena a b).step s e act =
      ((counterArena a b).step s.2 e act).map (fun o => ((s.2, o.1), o.2)) := by
  simp [loggedArena, counterArena, PMF.pure_map]

/-- The snapshot invariant: the counter did not decrease in the last step. -/
def NoDrop (p : ℕ × ℕ) : Prop := p.1 ≤ p.2

/-- Strengthened inductive invariant needed to prove `NoDrop` (see `Arena.Invariant`). -/
def Reach (a b : ℕ) (p : ℕ × ℕ) : Prop := p = (a, a) ∨ (p.2 = b ∧ (p.1 = a ∨ p.1 = b))

theorem reach_invariant (a b : ℕ) (θ : (logged a b).arena.Types) :
    (logged a b).arena.Invariant θ (Reach a b) := by
  constructor
  · intro s hs
    have : s = (a, a) := by simpa [logged, loggedArena] using hs
    exact Or.inl this
  · rintro s s' hs ⟨e, act, events, he⟩
    have hp : (s', events) = ((s.2, b), ([] : List Unit)) := by
      simpa [logged, loggedArena] using he
    have hs' : s' = (s.2, b) := congrArg Prod.fst hp
    subst hs'
    refine Or.inr ⟨rfl, ?_⟩
    rcases hs with rfl | ⟨h2, _⟩
    · exact Or.inl rfl
    · exact Or.inr h2

theorem logged_run_one (a b : ℕ) :
    ∃ h ∈ ((logged a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 1).support,
      History.current h = ((a, b) : ℕ × ℕ) := by
  obtain ⟨h, hh⟩ := PMF.support_nonempty
    ((logged a b).arena.run (θ₀ a b) (σ₀ a b) (η₀ a b) 1)
  refine ⟨h, hh, ?_⟩
  obtain ⟨h₀, h₀mem, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₀mem
  have hs : s = (a, a) := by simpa [logged, loggedArena] using hs
  subst hs
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp hstep
  obtain ⟨act, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  have hout : out = ((a, b), []) := by simpa [logged, loggedArena] using ho
  subst hout
  rfl

/-- With the history variable, plain `Model.Safety` decides no rollback. -/
theorem logged_safety_iff (a b : ℕ) : (logged a b).Safety NoDrop ↔ a ≤ b := by
  constructor
  · intro hs
    obtain ⟨h, hh, hc⟩ := logged_run_one a b
    have := hs (θ₀ a b) (σ₀ a b) (η₀ a b) trivial 1 h hh
    rw [hc] at this
    exact this
  · intro hab
    have hsafe : (logged a b).Safety (Reach a b) :=
      (logged a b).safety_of_invariant _ (reach_invariant a b)
    intro θ σ η hη t h hh
    rcases hsafe θ σ η hη t h hh with hc | ⟨h2, h1 | h1⟩
    · simp [NoDrop, hc]
    · simp [NoDrop, h1, h2, hab]
    · simp [NoDrop, h1, h2]

/-- **Contrast with `no_snapshot_invariant`.** One state invariant now works
    uniformly: the logged model's `Model.Safety` coincides with no rollback of the
    original counter, for every `a b`. -/
theorem logged_expresses :
    ∃ I : ℕ × ℕ → Prop, ∀ a b : ℕ, (logged a b).Safety I ↔ NoRollback a b :=
  ⟨NoDrop, fun a b => (logged_safety_iff a b).trans (noRollback_iff a b).symm⟩

theorem logged01_safe : (logged 0 1).Safety NoDrop := (logged_safety_iff 0 1).mpr (by decide)
theorem logged10_unsafe : ¬ (logged 1 0).Safety NoDrop := fun h => by
  have := (logged_safety_iff 1 0).mp h
  omega

end DovetailAudit.SnapshotSafety

#print axioms DovetailAudit.SnapshotSafety.no_snapshot_invariant
#print axioms DovetailAudit.SnapshotSafety.logged_expresses
#print axioms DovetailAudit.SnapshotSafety.certificate_not_no_rollback
