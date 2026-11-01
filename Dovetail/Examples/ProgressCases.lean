import Dovetail.Examples.TokenRing
import Dovetail.Examples.TwoPC
import Dovetail.Examples.GCounter
import Dovetail.Online
import Mathlib.Data.Fin.VecNotation

namespace Dovetail.Examples.ProgressCases
open FiniteSystems
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def ringRun (order : Fin 4 → Fin 4) : ℕ → RingState
  | 0 => TokenRing.machine.initial
  | t + 1 => ringAction (ringRun order t) (order ⟨t % 4, Nat.mod_lt _ (by decide)⟩).val

theorem all_periodic_orders_finish : ∀ order : Fin 4 → Fin 4, Function.Bijective order →
    (ringRun order 41).done = [1, 1, 1, 1] := by decide +kernel

theorem unfair_ring_stalls : ringAction TokenRing.machine.initial 1 = TokenRing.machine.initial := by decide

def blockedCommit : CommitState := ⟨[1, 1], "", true⟩
def blockingPath : List CommitState :=
  [TwoPC.machine.initial, ⟨[1, 0], "", false⟩, ⟨[1, 1], "", false⟩, blockedCommit]
theorem reachable_block :
    blockingPath.head? = some TwoPC.machine.initial ∧ blockingPath.IsChain TwoPC.machine.Step := by decide

theorem coordinator_crash_blocks : commitNext false blockedCommit = [] ∧
    blockedCommit.participants = [1, 1] := by decide

/-- Generic unbounded semilattice laws, beyond the two-replica finite certificate. -/
def merge {Index : Type} (a b : Index → ℕ) : Index → ℕ := fun i => max (a i) (b i)
theorem merge_idempotent {Index : Type} (a : Index → ℕ) : merge a a = a := by
  funext i; simp [merge]
theorem merge_commutative {Index : Type} (a b : Index → ℕ) : merge a b = merge b a := by
  funext i; exact max_comm _ _
theorem merge_associative {Index : Type} (a b c : Index → ℕ) :
    merge (merge a b) c = merge a (merge b c) := by
  funext i; exact max_assoc _ _ _
theorem merge_monotone {Index : Type} (a b : Index → ℕ) (i : Index) : a i ≤ merge a b i := le_max_left _ _

theorem quiescent_merge : ∀ s ∈ GCounter.certificateStates,
    join (row s.values 0) (row s.values 1) = s.incremented := by decide

theorem forged_snapshot_breaks_validity :
    gCounterSafe ⟨[[99, 99], [0, 0]], [0, 0]⟩ = false := by decide

/-- A bounded amount of internal work has an explicit progress-preserving clock. -/
def twiceClock : ClockedRefinement (fun n : ℕ => n / 2) (fun t => t) (fun t => t) where
  clock := fun t => t / 2
  starts := rfl
  monotone := fun _ _ h => Nat.div_le_div_right h
  no_skip := fun t => by omega
  covers_future := by
    intro t k h
    refine ⟨max t (2 * k), le_max_left _ _, ?_⟩
    omega
  correspondence := fun _ => rfl

theorem twiceClock_liveness : Temporal.Eventually (fun n : ℕ => n / 2 ≥ 10) (fun t => t) :=
  twiceClock.liveness ⟨10, le_rfl⟩
end Dovetail.Examples.ProgressCases
