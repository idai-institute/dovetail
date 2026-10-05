import Dovetail.Protocol.Verification

/-! # Audit: `Model.Safety` cannot see what a protocol outputs

**Review status: not checked by Angelo.**

`Model.Safety I` checks `I (History.current h)`, which drops the arena's emitted
`Event`s, i.e. the protocol's outputs.

Two replicas share a commit slot (first commit wins). An adversarial scheduler
picks which replica serves each client request; the reply is an `Event`.
`correct` replies with the committed value. `buggy` replies with the replica's
own proposal. Both have the same states and transitions; only replies differ.

* `buggy_safe`: `buggy.Safety Agreement` (replica states agree);
* `buggy_cross_time`: states agree across every reachable history, the extra
  requirement the repo's use cases add against snapshot loopholes;
* `buggy_conflicting_replies`: yet one execution replies `false`, then `true`;
* `correct_replies_agree`: the reply requirement is satisfiable.

Lean proves no false proposition: the false part is reading `buggy.Safety` as
"the service is safe". -/

noncomputable section
namespace DovetailAudit.InvisibleOutputs
open Dovetail Dovetail.Verification

/-! ## Generic history tools -/

def statesOf {S EA JA E : Type} (h : History S EA JA E) : List S :=
  h.1 :: h.2.reverse.map (fun r => r.2.2.2)

def eventsOf {S EA JA E : Type} (h : History S EA JA E) : List E :=
  h.2.flatMap (fun r => r.2.2.1)

@[simp] theorem statesOf_start {S EA JA E : Type} (s : S) :
    statesOf (History.start (EA := EA) (JA := JA) (E := E) s) = [s] := rfl
@[simp] theorem eventsOf_start {S EA JA E : Type} (s : S) :
    eventsOf (History.start (EA := EA) (JA := JA) (E := E) s) = [] := rfl
@[simp] theorem statesOf_advance {S EA JA E : Type} (h : History S EA JA E) e a
    (out : S × List E) : statesOf (History.advance h e a out) = statesOf h ++ [out.1] := by
  simp [statesOf, History.advance]
@[simp] theorem eventsOf_advance {S EA JA E : Type} (h : History S EA JA E) e a
    (out : S × List E) : eventsOf (History.advance h e a out) = out.2 ++ eventsOf h := by
  simp [eventsOf, History.advance]

/-- Safety over whole histories (same quantifiers as `Model.Safety`). -/
def HistSafety {n : ℕ} (M : Model n) (P : M.arena.Hist → Prop) : Prop :=
  ∀ θ σ η, η ∈ M.context.environments → ∀ t,
    ∀ h ∈ (M.arena.run θ σ η t).support, P h

/-- Induction over reachable histories: holds at start, preserved by every possible step. -/
theorem run_hist_induction {n : ℕ} {A : Arena n} {θ : A.Types} {σ : A.Profile}
    {η : A.Environment} (P : A.Hist → Prop)
    (h0 : ∀ s ∈ (A.initial θ).support, P (History.start s))
    (hs : ∀ h e a out, P h → out ∈ (A.step (History.current h) e a).support →
      P (History.advance h e a out)) :
    ∀ t, ∀ h ∈ (A.run θ σ η t).support, P h := by
  intro t
  induction t with
  | zero =>
      intro h hh
      obtain ⟨s, hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
      exact h0 s hs'
  | succ t ih =>
      intro h hh
      obtain ⟨h₀, h₀mem, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
      obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp hstep
      obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
      obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      exact hs h₀ e a out (ih h₀ h₀mem) ho

theorem run_succ_mem {n : ℕ} {A : Arena n} {θ : A.Types} {σ : A.Profile}
    {η : A.Environment} {t : ℕ} {h : A.Hist} (hh : h ∈ (A.run θ σ η t).support)
    {e : A.EnvAction} {a : Joint A.Action} {out : A.State × List A.Event}
    (he : e ∈ (η (A.envObserve h)).support)
    (ha : a ∈ (independent (fun i => σ i (θ i) (A.observe i h))).support)
    (ho : out ∈ (A.step (History.current h) e a).support) :
    History.advance h e a out ∈ (A.run θ σ η (t + 1)).support := by
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨h, hh, ?_⟩
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨e, he, ?_⟩
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨a, ha, ?_⟩
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out, ho, rfl⟩

/-! ## The replicated commit service -/

def proposal (i : Fin 2) : Bool := decide (i = 1)

/-- Shared commit slot, and each replica's applied value. -/
abbrev St := Option Bool × (Fin 2 → Option Bool)

/-- Replica `i` handles a request: the first commit wins, and `i` applies it. -/
def commit (s : St) (i : Fin 2) : St :=
  (some (s.1.getD (proposal i)), Function.update s.2 i (some (s.1.getD (proposal i))))

def correctReply (s : St) (i : Fin 2) : Bool := s.1.getD (proposal i)
/-- The bug: reply with the replica's own proposal, not the committed value. -/
def buggyReply (_ : St) (i : Fin 2) : Bool := proposal i

def replicaArena (reply : St → Fin 2 → Bool) : Arena 0 where
  State := St
  Event := Fin 2 × Bool                       -- (replica, value replied to the client)
  Action := fun _ => Unit
  EnvAction := Fin 2                          -- adversarial scheduler picks the replica
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := St
  initial := fun _ => PMF.pure (none, fun _ => none)
  step := fun s i _ => PMF.pure (commit s i, [(i, reply s i)])
  observe := fun _ _ => ()
  envObserve := History.current

def replicas (reply : St → Fin 2 → Bool) : Model 0 where
  arena := replicaArena reply
  context :=
    { prior := PMF.pure (fun i => i.elim0)
      environments := Set.univ
      environments_nonempty := ⟨fun _ => PMF.pure (0 : Fin 2), trivial⟩
      horizon := 0
      utility := fun _ _ _ => 0
      outside := fun i => i.elim0
      integrable := fun _ _ _ _ i => i.elim0 }
  honest := fun i => i.elim0
  substrate := "audit: two replicas, shared first-commit slot, arbitrary scheduling"

def buggy : Model 0 := replicas buggyReply
def correct : Model 0 := replicas correctReply

/-! ## State-level requirements all hold for `buggy` -/

/-- Snapshot agreement of replica state. -/
def Agreement (s : St) : Prop := ∀ i j v w, s.2 i = some v → s.2 j = some w → v = w

/-- Every applied value equals the committed one. -/
def Consistent (s : St) : Prop := ∀ i v, s.2 i = some v → s.1 = some v

theorem consistent_commit {s : St} (hs : Consistent s) (i : Fin 2) : Consistent (commit s i) := by
  intro j v hj
  by_cases hji : j = i
  · subst hji
    simpa [commit] using hj
  · have hj' : s.2 j = some v := by simpa [commit, Function.update_of_ne hji] using hj
    simp [commit, hs j v hj']

theorem step_eq {reply : St → Fin 2 → Bool} {s : St} {e : Fin 2} {a}
    {out : St × List (Fin 2 × Bool)}
    (ho : out ∈ ((replicas reply).arena.step s e a).support) :
    out = (commit s e, [(e, reply s e)]) := by
  simpa [replicas, replicaArena] using ho

theorem safe (reply : St → Fin 2 → Bool) : (replicas reply).Safety Agreement := by
  have inv : (replicas reply).Safety Consistent := by
    refine (replicas reply).safety_of_invariant _ (fun θ => ⟨?_, ?_⟩)
    · intro s hs i v hv
      have : s = (none, fun _ => none) := by simpa [replicas, replicaArena] using hs
      subst this
      simp at hv
    · rintro s s' hs ⟨e, a, events, he⟩
      have := step_eq he
      simp only [Prod.mk.injEq] at this
      rw [this.1]
      exact consistent_commit hs e
  intro θ σ η hη t h hh i j v w hv hw
  have hc := inv θ σ η hη t h hh
  have h1 := hc i v hv
  have h2 := hc j w hw
  rw [h1] at h2
  exact Option.some.inj h2

theorem buggy_safe : buggy.Safety Agreement := safe buggyReply

/-- Agreement across every pair of states in a reachable history (cross-time). -/
def CrossTimeAgreement (h : List St) : Prop :=
  ∀ s ∈ h, ∀ s' ∈ h, ∀ i j v w, s.2 i = some v → s'.2 j = some w → v = w

theorem cross_time (reply : St → Fin 2 → Bool) :
    HistSafety (replicas reply) (fun h => CrossTimeAgreement (statesOf h)) := by
  intro θ σ η _ t
  -- Strengthened history invariant: every state is consistent, and any value
  -- committed earlier is still the committed value now.
  let K : (replicas reply).arena.Hist → Prop := fun h =>
    Consistent (History.current h) ∧
      ∀ s ∈ statesOf h, Consistent s ∧ ∀ v, s.1 = some v → (History.current h).1 = some v
  have hK : ∀ h ∈ ((replicas reply).arena.run θ σ η t).support, K h := by
    refine run_hist_induction K ?_ ?_ t
    · intro s hs
      have : s = (none, fun _ => none) := by simpa [replicas, replicaArena] using hs
      subst this
      refine ⟨fun i v hv => by simp at hv, ?_⟩
      intro s' hs'
      simp only [statesOf_start, List.mem_singleton] at hs'
      subst hs'
      exact ⟨fun i v hv => by simp at hv, fun v hv => hv⟩
    · intro h e a out hk ho
      have hout := step_eq ho
      subst hout
      obtain ⟨hcur, hold⟩ := hk
      have hnew : History.current (History.advance h e a
          (commit (History.current h) e, [(e, reply (History.current h) e)])) =
          commit (History.current h) e := History.current_advance _ _ _ _
      refine ⟨by rw [hnew]; exact consistent_commit hcur e, ?_⟩
      intro s hs
      rw [hnew]
      simp only [statesOf_advance, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · obtain ⟨hcs, hcv⟩ := hold s hs
        refine ⟨hcs, fun v hv => ?_⟩
        simp [commit, hcv v hv]
      · exact ⟨consistent_commit hcur e, fun v hv => hv⟩
  intro h hh s hs s' hs' i j v w hv hw
  obtain ⟨_, hold⟩ := hK h hh
  obtain ⟨hcs, hcv⟩ := hold s hs
  obtain ⟨hcs', hcv'⟩ := hold s' hs'
  have e1 := hcv v (hcs i v hv)
  have e2 := hcv' w (hcs' j w hw)
  rw [e1] at e2
  exact Option.some.inj e2

theorem buggy_cross_time : HistSafety buggy (fun h => CrossTimeAgreement (statesOf h)) :=
  cross_time buggyReply

/-! ## ...but clients of `buggy` receive conflicting replies -/

/-- Output agreement: all replies sent to clients in one execution carry the same value. -/
def RepliesAgree (M : Model 0) (val : M.arena.Event → Bool) : Prop :=
  HistSafety M (fun h => ∀ x ∈ eventsOf h, ∀ y ∈ eventsOf h, val x = val y)

/-- Scheduler: replica 0 serves the first request, replica 1 every later one. -/
def sched : buggy.arena.Environment :=
  fun (s : St) => if s.1 = none then PMF.pure (0 : Fin 2) else PMF.pure (1 : Fin 2)

theorem buggy_conflicting_replies : ¬ RepliesAgree buggy (fun x : Fin 2 × Bool => x.2) := by
  intro hra
  let θ : buggy.arena.Types := fun i => i.elim0
  let σ : buggy.arena.Profile := fun i => i.elim0
  let a : Joint buggy.arena.Action := fun i => i.elim0
  have ha : ∀ h : buggy.arena.Hist,
      a ∈ (independent (fun i => σ i (θ i) (buggy.arena.observe i h))).support := by
    intro h
    simp only [independent, PMF.mem_support_pure_iff]
    funext i
    exact i.elim0
  let s₀ : St := (none, fun _ => none)
  let h₀ : buggy.arena.Hist := History.start s₀
  have m₀ : h₀ ∈ (buggy.arena.run θ σ sched 0).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨s₀, by simp [buggy, replicas, replicaArena, s₀], rfl⟩
  let h₁ := History.advance h₀ (0 : Fin 2) a (commit s₀ 0, [((0 : Fin 2), buggyReply s₀ 0)])
  have m₁ : h₁ ∈ (buggy.arena.run θ σ sched 1).support :=
    run_succ_mem m₀ (by simp [sched, buggy, replicas, replicaArena, h₀, s₀])
      (ha h₀) (by simp [buggy, replicas, replicaArena, h₀])
  let s₁ : St := commit s₀ 0
  let h₂ := History.advance h₁ (1 : Fin 2) a (commit s₁ 1, [((1 : Fin 2), buggyReply s₁ 1)])
  have m₂ : h₂ ∈ (buggy.arena.run θ σ sched 2).support :=
    run_succ_mem m₁ (by simp [sched, buggy, replicas, replicaArena, h₁, s₀, commit])
      (ha h₁) (by simp [buggy, replicas, replicaArena, h₁, s₁])
  have := hra θ σ sched trivial 2 h₂ m₂ ((0 : Fin 2), false) (by simp [h₂, h₁, buggyReply, proposal])
    ((1 : Fin 2), true) (by simp [h₂, h₁, buggyReply, proposal])
  simp at this

/-! ## The output requirement is satisfiable: `correct` meets it -/

theorem correct_replies_agree : RepliesAgree correct (fun x : Fin 2 × Bool => x.2) := by
  intro θ σ η _ t
  let L : correct.arena.Hist → Prop := fun h =>
    ∀ x ∈ eventsOf h, (History.current h).1 = some x.2
  have hL : ∀ h ∈ (correct.arena.run θ σ η t).support, L h := by
    refine run_hist_induction L ?_ ?_ t
    · intro s _ x hx
      simp at hx
    · intro h e a out hl ho
      have hout := step_eq (reply := correctReply) ho
      subst hout
      intro x hx
      rw [History.current_advance]
      simp only [eventsOf_advance, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx
      · simp [commit, correctReply]
      · simp [commit, hl x hx]
  intro h hh x hx y hy
  have e1 := hL h hh x hx
  have e2 := hL h hh y hy
  rw [e1] at e2
  exact Option.some.inj e2

end DovetailAudit.InvisibleOutputs

#print axioms DovetailAudit.InvisibleOutputs.buggy_safe
#print axioms DovetailAudit.InvisibleOutputs.buggy_cross_time
#print axioms DovetailAudit.InvisibleOutputs.buggy_conflicting_replies
#print axioms DovetailAudit.InvisibleOutputs.correct_replies_agree
