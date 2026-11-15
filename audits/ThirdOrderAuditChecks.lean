import Dovetail.Examples.AuctionServer
import Dovetail.GameTheory
import Mathlib.Data.Fin.VecNotation

/-! Witnesses for THIRD_ORDER_META_AUDIT_2026-10-12.md.
Audit artifacts only; not production imports or production proof counts. -/
noncomputable section
namespace DovetailThirdOrderAudit
open Dovetail
open scoped Classical BigOperators

/-- Over-approximating deviations is a sound sufficient method for a universal
no-gain claim. Even a payoff upper bound suffices; exact simulation is stronger.
This does not establish completeness when the over-approximation rejects a claim. -/
theorem no_member_gain_of_coverage {Player : Type} {G : StrategicGame Player}
    (precise wide : CoalitionModel G) (profile : G.Profile) (k : Nat)
    (coverage : ∀ C (d : precise.Deviation C), ∃ e : wide.Deviation C,
      ∀ i ∈ C, precise.payoff profile C d i ≤ wide.payoff profile C e i)
    (safe : wide.NoMemberGain k profile) : precise.NoMemberGain k profile := by
  intro C size d i member
  obtain ⟨e, bound⟩ := coverage C d
  exact (bound i member).trans (safe C size e i member)

namespace WrongPayer
open Examples.Auction

/-- A specific mutation of materialized replay output: exchange bidder accounts
0 and 1, preserving auction state and seller receipts. This is not a mutation
claim about every requirement or about an unspecified transfer routine. -/
def swapAccounts (s : Server.Snapshot) : Server.Snapshot :=
  {s with ledger := ⟨![s.ledger.bidder 1, s.ledger.bidder 0,
    s.ledger.bidder 2, s.ledger.bidder 3], s.ledger.seller⟩}

def mutatedReplay (log : List Server.Request) : Server.Snapshot :=
  swapAccounts (Server.replay log)

theorem swap_preserves_total (s : Server.Snapshot) :
    (swapAccounts s).ledger.seller + ∑ i, (swapAccounts s).ledger.bidder i =
      s.ledger.seller + ∑ i, s.ledger.bidder i := by
  simp [swapAccounts, Fin.sum_univ_succ]
  omega

/-- The exact shape of the named materialized-ledger conservation requirement
has a new valid proof after this wrong-account mutation. -/
theorem mutated_conservation (s : Server.State) :
    (mutatedReplay s.durable).ledger.seller +
      ∑ i, (mutatedReplay s.durable).ledger.bidder i = 12 := by
  unfold mutatedReplay
  rw [swap_preserves_total]
  exact Server.ledger_conservation s

def bids : Player → Action :=
  ![.submit 0 3, .submit 0 2, .silence, .silence]

def sampleLog : List Server.Request :=
  [(true, bids), (true, fun _ => .silence), (true, fun _ => .silence)]

/-- Winner 0 should pay 2, but after the mutation bidder 1 is charged instead. -/
theorem wrong_account_on_concrete_log :
    (mutatedReplay sampleLog).ledger.bidder 0 = 3 ∧
    (mutatedReplay sampleLog).ledger.bidder 1 = 1 ∧
    wallet (mutatedReplay sampleLog).auction 0 = 1 := by decide +kernel

/-- The stronger existing per-account contract, unlike the total, rejects it. -/
theorem mutated_replay_not_consistent : ¬ Server.Consistent (mutatedReplay sampleLog) := by
  intro consistent
  have account := congrFun consistent.1 0
  have computed := wrong_account_on_concrete_log
  rw [computed.1, computed.2.2] at account
  contradiction

end WrongPayer
end DovetailThirdOrderAudit

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailThirdOrderAudit && !info.isUnsafe then
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected third-order audit axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Third-order audit witness axiom audit passed for {checked} declarations."
