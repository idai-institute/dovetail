import Dovetail.Consensus.ReliableBroadcast.Guarantees
import Dovetail.Consensus.ReliableBroadcast.Boundaries
import Dovetail.Protocol.Async.Arena

/-! The complete reliable-broadcast contract. Every obligation names the same
transition function, configuration and executions. There is no assumed agreement,
quorum uniqueness, eventual decision, or oracle-provided certificate. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

structure Correct (C : Config n Value) : Prop where
  agreement : ∀ run : Run C,
    Properties.Agreement (↑(honest C) : Set (Fin n)) (fun s i => s.delivered i) run.state
  integrity : ∀ (run : Run C) t i v, C.sender ∉ C.faults →
    (run.state t).delivered i = some v → v = C.input
  no_fabrication : ∀ (run : Run C) t i v, (run.state t).delivered i = some v →
    Sent C (run.state t) (message C C.sender .init v)
  external_validity : ∀ (run : Run C) t i v, (run.state t).delivered i = some v → C.valid v = true
  finality : ∀ (run : Run C) t u i v, t ≤ u → (run.state t).delivered i = some v →
    (run.state u).delivered i = some v
  validity : ∀ run : Run C, Fair run → C.sender ∉ C.faults → C.valid C.input = true →
    ∃ t, ∀ i ∈ honest C, (run.state t).delivered i = some C.input
  totality : ∀ run : Run C, Fair run → ∀ t i v, (run.state t).delivered i = some v →
    ∃ u, t ≤ u ∧ ∀ j ∈ honest C, (run.state u).delivered j = some v

/-- Fully symbolic: n, the fault set, payload type, predicate and scheduler are
arbitrary. Only `faults.card ≤ f` and `3*f < n` constrain the fault threshold. -/
theorem correct (C : Config n Value) (resilient : Resilient C) : Correct C where
  agreement := cross_time_agreement C resilient
  integrity run t i v honest delivered := integrity C resilient _ (run_safe C resilient.1 run t) honest i v delivered
  no_fabrication run t i v delivered := no_fabrication C resilient _ (run_safe C resilient.1 run t) i v delivered
  external_validity run t i v delivered := (run_safe C resilient.1 run t).delivered_valid i v delivered
  finality run _ _ i v le old := (run_extends C run le).delivered i v old
  validity := validity C resilient
  totality := totality C resilient

noncomputable abbrev arena (C : Config n Value) : Arena n := Protocol.Async.arena n initial (step C)

theorem arena_invariant (C : Config n Value) (bound : C.faults.card ≤ C.faultBound)
    (types : (arena C).Types) : (arena C).Invariant types (Safe C) :=
  Protocol.Async.arena_invariant n initial (step C) (Safe C) (initial_safe C) (step_safe C bound) types

noncomputable def ofArenaPath (C : Config n Value) (types : (arena C).Types)
    (players : (arena C).Profile) (environment : (arena C).Environment)
    (path : ℕ → (arena C).Hist) (valid : path ∈ (arena C).Executions types players environment) : Run C :=
  Protocol.Async.ofArenaPath n initial (step C) .idle types players environment path valid

/-- Safety for every full-history randomized scheduler in the actual arena. -/
theorem arena_agreement (C : Config n Value) (resilient : Resilient C)
    (types : (arena C).Types) (players : (arena C).Profile) (environment : (arena C).Environment)
    (t : ℕ) (h : (arena C).Hist) (possible : h ∈ ((arena C).run types players environment t).support) :
    Agreement (History.current h) :=
  agreement C resilient _ ((arena C).run_invariant (arena_invariant C resilient.1 types) players environment t h possible)

/-- Liveness is about the same supported arena paths, using their actual
recorded commands. Randomization adds no exception to the pathwise result. -/
theorem arena_totality (C : Config n Value) (resilient : Resilient C)
    (types : (arena C).Types) (players : (arena C).Profile) (environment : (arena C).Environment)
    (path : ℕ → (arena C).Hist) (valid : path ∈ (arena C).Executions types players environment)
    (fair : Fair (ofArenaPath C types players environment path valid))
    (t : ℕ) (i : Fin n) (v : Value) (accepted : (History.current (path t)).delivered i = some v) :
    ∃ u, t ≤ u ∧ ∀ j ∈ honest C, (History.current (path u)).delivered j = some v :=
  totality C resilient (ofArenaPath C types players environment path valid) fair t i v accepted
end Dovetail.Consensus.ReliableBroadcast
