import Dovetail.Protocol.Concurrent
namespace Dovetail.Protocol.Concurrent
open scoped Classical
variable {I : Interface} (S : Service I) {Message Value : Type}
theorem resume_fresh (s : State S Message Value) (actor : ℕ) (code : Code I Message Value)
    (fresh : Fresh S s) (live : actor < s.nextTask) : Fresh S (resume S s actor code) := by
  constructor
  · intro id beyond
    change s.nextTask ≤ id at beyond
    have different : id ≠ actor := by omega
    simpa [resume, Function.update_of_ne different] using fresh.1 id beyond
  · exact fresh.2

theorem step_fresh (s : State S Message Value) (actor : ℕ) (fresh : Fresh S s) :
    ∀ next ∈ (step S s actor).support, Fresh S next := by
  intro next supported
  cases current : s.tasks actor with
  | none =>
    have eq : next = s := by simpa [step, current] using supported
    subst next; exact fresh
  | some code =>
    have live : actor < s.nextTask := by
      by_contra h
      have absent := (fresh.1 actor (Nat.le_of_not_gt h)).1
      simp [current] at absent
    cases code with
    | done value =>
      have eq : next = {s with
          tasks := Function.update s.tasks actor none
          completed := Function.update s.completed actor (some value)} := by simpa [step, current] using supported
      subst next
      constructor
      · intro id beyond
        change s.nextTask ≤ id at beyond
        have different : id ≠ actor := by omega
        simpa [Function.update_of_ne different] using fresh.1 id beyond
      · exact fresh.2
    | call request continuation =>
      rw [step, current] at supported
      obtain ⟨out, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact resume_fresh S s actor (continuation out.2) fresh live
    | random count law continuation =>
      rw [step, current] at supported
      obtain ⟨out, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact resume_fresh S s actor (continuation out) fresh live
    | yield continuation =>
      have eq : next = resume S s actor continuation := by simpa [step, current] using supported
      subst next; exact resume_fresh S s actor continuation fresh live
    | iterate value body again continuation =>
      have eq : next = resume S s actor ((body value).bind (fun result => if again result then
          .iterate result body again continuation else continuation result)) := by simpa [step, current] using supported
      subst next; exact resume_fresh S s actor _ fresh live
    | spawn child continuation =>
      simp only [step, current, PMF.mem_support_pure_iff] at supported
      subst next
      constructor
      · intro id beyond
        change s.nextTask + 1 ≤ id at beyond
        have neActor : id ≠ actor := by omega
        have neFresh : id ≠ s.nextTask := by omega
        simpa [resume, Function.update_of_ne neActor, Function.update_of_ne neFresh] using fresh.1 id (by omega)
      · intro id channel member
        by_cases same : id = s.nextTask
        · subst id
          exact fresh.2 actor channel (by simpa using member)
        · exact fresh.2 id channel (by simpa [Function.update_of_ne same] using member)
    | newChannel continuation =>
      simp only [step, current, PMF.mem_support_pure_iff] at supported
      subst next
      constructor
      · exact (resume_fresh S s actor _ fresh live).1
      · intro id channel member
        change channel < s.nextChannel + 1
        by_cases same : id = actor
        · subst id
          have cases : channel = s.nextChannel ∨ channel ∈ s.capabilities actor := by simpa using member
          rcases cases with rfl | previous
          · omega
          · have := fresh.2 actor channel previous; omega
        · have previous : channel ∈ s.capabilities id := by simpa [Function.update_of_ne same] using member
          have := fresh.2 id channel previous; omega
    | grant channel recipient continuation =>
      by_cases allowed : channel ∈ s.capabilities actor ∧ recipient < s.nextTask
      · simp only [step, current, if_pos allowed, PMF.mem_support_pure_iff] at supported
        subst next
        constructor
        · exact (resume_fresh S s actor _ fresh live).1
        · intro id c member
          by_cases same : id = recipient
          · subst id
            have cases : c = channel ∨ c ∈ s.capabilities recipient := by simpa using member
            rcases cases with rfl | previous
            · exact fresh.2 actor _ allowed.1
            · exact fresh.2 recipient c previous
          · exact fresh.2 id c (by simpa [Function.update_of_ne same] using member)
      · have eq : next = resume S s actor (continuation false) := by simpa [step, current, allowed] using supported
        subst next; exact resume_fresh S s actor _ fresh live
    | send channel message continuation =>
      by_cases allowed : channel ∈ s.capabilities actor
      · have eq : next = {resume S s actor (continuation true) with
            queues := Function.update s.queues channel (s.queues channel ++ [message])} := by simpa [step, current, allowed] using supported
        subst next; exact resume_fresh S s actor _ fresh live
      · have eq : next = resume S s actor (continuation false) := by simpa [step, current, allowed] using supported
        subst next; exact resume_fresh S s actor _ fresh live
    | receive channel continuation =>
      by_cases allowed : channel ∈ s.capabilities actor
      · cases queue : s.queues channel with
        | nil =>
          have eq : next = resume S s actor (continuation none) := by simpa [step, current, allowed, queue] using supported
          subst next; exact resume_fresh S s actor _ fresh live
        | cons message tail =>
          have eq : next = {resume S s actor (continuation (some message)) with
              queues := Function.update s.queues channel tail} := by simpa [step, current, allowed, queue] using supported
          subst next; exact resume_fresh S s actor _ fresh live
      · have eq : next = resume S s actor (continuation none) := by simpa [step, current, allowed] using supported
        subst next; exact resume_fresh S s actor _ fresh live
    | join child continuation =>
      by_cases owned : s.parent child = some actor
      · cases completed : s.completed child with
        | some value =>
          have eq : next = resume S s actor (continuation (some value)) := by simpa [step, current, owned, completed] using supported
          subst next; exact resume_fresh S s actor _ fresh live
        | none =>
          by_cases pending : (s.tasks child).isSome
          · have eq : next = s := by simpa [step, current, owned, completed, pending] using supported
            subst next; exact fresh
          · have eq : next = resume S s actor (continuation none) := by simpa [step, current, owned, completed, pending] using supported
            subst next; exact resume_fresh S s actor _ fresh live
      · have eq : next = resume S s actor (continuation none) := by simpa [step, current, owned] using supported
        subst next; exact resume_fresh S s actor _ fresh live
theorem execute_fresh (state : State S Message Value) (schedule : List ℕ) (fresh : Fresh S state) :
    ∀ final ∈ (execute S state schedule).support, Fresh S final := by
  induction schedule generalizing state with
  | nil => intro final possible; have eq : final = state := by simpa [execute] using possible
           subst final; exact fresh
  | cons actor rest ih =>
    intro final possible
    obtain ⟨middle, transition, tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
    exact ih middle (step_fresh S state actor fresh middle transition) final tail

theorem principalStep_fresh (state : State S Message Value) (principal actor : ℕ) (fresh : Fresh S state) :
    ∀ next ∈ (principalStep S state principal actor).support, Fresh S next := by
  unfold principalStep
  split
  · exact step_fresh S state actor fresh
  · intro next possible
    have eq : next = state := by simpa using possible
    subst next; exact fresh

theorem arena_invariant (n : ℕ) (roots : Fin n → Code I Message Value) (values : (arena S n roots).Types) :
    (arena S n roots).Invariant values (Fresh S) := by
  constructor
  · intro state possible
    obtain ⟨service, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    exact initial_fresh S service _
  · intro state next fresh possible
    obtain ⟨principal, actions, events, possible⟩ := possible
    obtain ⟨result, support, equal⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    have same : result = next := congrArg Prod.fst equal
    subst next
    exact principalStep_fresh S state principal.val (actions principal) fresh result support

theorem all_arena_fresh (n : ℕ) (roots : Fin n → Code I Message Value)
    (values : (arena S n roots).Types) (profile : (arena S n roots).Profile)
    (environment : (arena S n roots).Environment) (time : ℕ) :
    ∀ history ∈ ((arena S n roots).run values profile environment time).support,
      Fresh S (History.current history) :=
  (arena S n roots).run_invariant (arena_invariant S n roots values) profile environment time
end Dovetail.Protocol.Concurrent
