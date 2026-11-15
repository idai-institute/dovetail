import Dovetail.Protocol.Language

/-! A concurrent theoretical DSL with dynamic tasks, fresh channels, delegation,
blocking joins and iteration. Task/channel identifiers are ordinary natural numbers;
a guessed name grants no authority. Freshness counters and runtime capability checks
supply the protection. External service calls retain the supplied service's semantics.
All tasks use the declared message/result types; scheduling is explicit. -/
noncomputable section
namespace Dovetail.Protocol.Concurrent
open scoped Classical

inductive Code (I : Interface) (Message Value : Type) where
  | done (value : Value)
  | call (request : I.Call) (next : I.Reply request → Code I Message Value)
  | random (count : ℕ) (law : PMF (Fin count)) (next : Fin count → Code I Message Value)
  | yield (next : Code I Message Value)
  | spawn (child : Code I Message Value) (next : ℕ → Code I Message Value)
  | join (child : ℕ) (next : Option Value → Code I Message Value)
  | newChannel (next : ℕ → Code I Message Value)
  | grant (channel recipient : ℕ) (next : Bool → Code I Message Value)
  | send (channel : ℕ) (message : Message) (next : Bool → Code I Message Value)
  | receive (channel : ℕ) (next : Option Message → Code I Message Value)
  | iterate (initial : Value) (body : Value → Code I Message Value)
      (again : Value → Bool) (next : Value → Code I Message Value)

namespace Code
variable {I : Interface} {Message Value : Type}
def bind (code : Code I Message Value) (next : Value → Code I Message Value) : Code I Message Value :=
  match code with
  | .done value => next value
  | .call request continuation => .call request (fun reply => (continuation reply).bind next)
  | .random count law continuation => .random count law (fun draw => (continuation draw).bind next)
  | .yield continuation => .yield (continuation.bind next)
  | .spawn child continuation => .spawn child (fun id => (continuation id).bind next)
  | .join child continuation => .join child (fun value => (continuation value).bind next)
  | .newChannel continuation => .newChannel (fun id => (continuation id).bind next)
  | .grant channel recipient continuation => .grant channel recipient (fun ok => (continuation ok).bind next)
  | .send channel message continuation => .send channel message (fun ok => (continuation ok).bind next)
  | .receive channel continuation => .receive channel (fun reply => (continuation reply).bind next)
  | .iterate initial body again continuation => .iterate initial body again (fun value => (continuation value).bind next)

/-- Sequential DSL programs embed without changing their calls or random choices. -/
def ofProgram : Program I Value → Code I Message Value
  | .pure value => .done value
  | .call request next => .call request (fun reply => ofProgram (next reply))
  | .sample count law next => .random count law (fun draw => ofProgram (next draw))
end Code

structure State {I : Interface} (S : Service I) (Message Value : Type) where
  service : S.State
  tasks : ℕ → Option (Code I Message Value)
  completed : ℕ → Option Value
  parent : ℕ → Option ℕ
  owner : ℕ → Option ℕ
  capabilities : ℕ → Finset ℕ
  queues : ℕ → List Message
  nextTask : ℕ
  nextChannel : ℕ

variable {I : Interface} (S : Service I) {Message Value : Type}

def initial (service : S.State) (roots : List (Code I Message Value)) : State S Message Value where
  service := service
  tasks id := roots[id]?
  completed _ := none
  parent _ := none
  owner id := if id < roots.length then some id else none
  capabilities _ := ∅
  queues _ := []
  nextTask := roots.length
  nextChannel := 0

def resume (s : State S Message Value) (actor : ℕ) (code : Code I Message Value) : State S Message Value :=
  {s with tasks := Function.update s.tasks actor (some code)}

def step (s : State S Message Value) (actor : ℕ) : PMF (State S Message Value) :=
  match s.tasks actor with
  | none => PMF.pure s
  | some (.done value) => PMF.pure {s with
      tasks := Function.update s.tasks actor none
      completed := Function.update s.completed actor (some value)}
  | some (.call request next) => (S.invoke request s.service).map (fun result =>
      {resume S s actor (next result.2) with service := result.1})
  | some (.random _ law next) => law.map (fun draw => resume S s actor (next draw))
  | some (.yield next) => PMF.pure (resume S s actor next)
  | some (.spawn child next) => PMF.pure {
      resume S s actor (next s.nextTask) with
      tasks := Function.update (Function.update s.tasks actor (some (next s.nextTask))) s.nextTask (some child)
      parent := Function.update s.parent s.nextTask (some actor)
      owner := Function.update s.owner s.nextTask (s.owner actor)
      capabilities := Function.update s.capabilities s.nextTask (s.capabilities actor)
      nextTask := s.nextTask + 1}
  | some (.join child next) =>
      if s.parent child = some actor then
        match s.completed child with
        | some value => PMF.pure (resume S s actor (next (some value)))
        | none => if (s.tasks child).isSome then PMF.pure s else PMF.pure (resume S s actor (next none))
      else PMF.pure (resume S s actor (next none))
  | some (.newChannel next) => PMF.pure {
      resume S s actor (next s.nextChannel) with
      capabilities := Function.update s.capabilities actor (insert s.nextChannel (s.capabilities actor))
      queues := Function.update s.queues s.nextChannel []
      nextChannel := s.nextChannel + 1}
  | some (.grant channel recipient next) =>
      if channel ∈ s.capabilities actor ∧ recipient < s.nextTask then
        PMF.pure {resume S s actor (next true) with
          capabilities := Function.update s.capabilities recipient (insert channel (s.capabilities recipient))}
      else PMF.pure (resume S s actor (next false))
  | some (.send channel message next) =>
      if channel ∈ s.capabilities actor then
        PMF.pure {resume S s actor (next true) with
          queues := Function.update s.queues channel (s.queues channel ++ [message])}
      else PMF.pure (resume S s actor (next false))
  | some (.receive channel next) =>
      if channel ∈ s.capabilities actor then
        match s.queues channel with
        | [] => PMF.pure (resume S s actor (next none))
        | message :: tail => PMF.pure {resume S s actor (next (some message)) with
            queues := Function.update s.queues channel tail}
      else PMF.pure (resume S s actor (next none))
  | some (.iterate value body again next) => PMF.pure (resume S s actor
      ((body value).bind (fun result => if again result then .iterate result body again next else next result)))

/-- A principal may schedule its own tasks. Numeric identifiers alone do not
permit another principal to advance a task. Children retain the parent's owner. -/
def principalStep (s : State S Message Value) (principal actor : ℕ) : PMF (State S Message Value) :=
  if s.owner actor = some principal then step S s actor else PMF.pure s

/-- Schedules are executed in their listed order. -/
def execute (state : State S Message Value) : List ℕ → PMF (State S Message Value)
  | [] => PMF.pure state
  | actor :: rest => (step S state actor).bind (fun state => execute state rest)

def run (service : S.State) (roots : List (Code I Message Value)) (schedule : List ℕ) :
    PMF (State S Message Value) := execute S (initial S service roots) schedule

def Fresh (s : State S Message Value) : Prop :=
  (∀ id, s.nextTask ≤ id → s.tasks id = none ∧ s.completed id = none ∧ s.owner id = none) ∧
  (∀ id channel, channel ∈ s.capabilities id → channel < s.nextChannel)

theorem initial_fresh (state : S.State) (roots : List (Code I Message Value)) :
    Fresh S (initial S state roots) := by
  constructor
  · intro id beyond
    change roots.length ≤ id at beyond
    simp [initial, List.getElem?_eq_none_iff, Nat.not_lt.mpr beyond, beyond]
  · simp [initial]

theorem fresh_channel_unowned (s : State S Message Value) (fresh : Fresh S s) (actor : ℕ) :
    s.nextChannel ∉ s.capabilities actor := fun member => Nat.lt_irrefl _ (fresh.2 actor _ member)

theorem unauthorized_send (s : State S Message Value) (actor channel : ℕ) (message : Message)
    (next : Bool → Code I Message Value) (current : s.tasks actor = some (.send channel message next))
    (denied : channel ∉ s.capabilities actor) :
    step S s actor = PMF.pure (resume S s actor (next false)) := by simp [step, current, denied]

theorem unauthorized_receive (s : State S Message Value) (actor channel : ℕ)
    (next : Option Message → Code I Message Value) (current : s.tasks actor = some (.receive channel next))
    (denied : channel ∉ s.capabilities actor) :
    step S s actor = PMF.pure (resume S s actor (next none)) := by simp [step, current, denied]

theorem unauthorized_principal (s : State S Message Value) (principal actor : ℕ)
    (denied : s.owner actor ≠ some principal) : principalStep S s principal actor = PMF.pure s := by
  simp [principalStep, denied]

theorem join_waits (s : State S Message Value) (actor child : ℕ)
    (next : Option Value → Code I Message Value) (current : s.tasks actor = some (.join child next))
    (owned : s.parent child = some actor) (pending : s.completed child = none)
    (live : (s.tasks child).isSome = true) : step S s actor = PMF.pure s := by
  simp [step, current, owned, pending, live]

/-- The actor interface is a fixed set of principals; the tasks they own grow
without a fixed bound. Principal views contain the public task-allocation count and their own completed results. -/
abbrev arena (n : ℕ) (roots : Fin n → Code I Message Value) : Arena n where
  State := State S Message Value
  Event := Unit
  Action _ := ℕ
  EnvAction := Fin n
  PrivateType _ := Unit
  View _ := ℕ × (ℕ → Option Value)
  EnvView := ℕ × ℕ
  initial _ := S.initial.map (fun state => initial S state (List.ofFn roots))
  step state principal actions := (principalStep S state principal.val (actions principal)).map (fun state => (state, []))
  observe principal history := ((History.current history).nextTask, fun actor =>
    if (History.current history).owner actor = some principal.val then (History.current history).completed actor else none)
  envObserve history := ((History.current history).nextTask, (History.current history).nextChannel)
end Dovetail.Protocol.Concurrent
