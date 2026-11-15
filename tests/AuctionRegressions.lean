import Dovetail.Examples.AuctionAssurance
import Dovetail.Protocol.AuditBackend

noncomputable section
namespace DovetailAuctionTests
open Dovetail Dovetail.Examples.Auction
open scoped Classical

/-- Large domains instantiate the symbolic theorem without exhaustive checking. -/
theorem nine_bidder_million_unit_dominance (r : Examples.AuctionMechanism.Reports 9)
    (i : Fin 9) (deviation : Option ℕ) :
    Examples.AuctionMechanism.utility 1000000 (Function.update r i deviation) i ≤
      Examples.AuctionMechanism.utility 1000000 (Function.update r i (some 1000000)) i :=
  Examples.AuctionMechanism.truthful_dominant r i 1000000 deviation

def failedFirst : List Server.Interruption := [.prepare (true, fun _ => .submit 0 0), .crash]
def values : Player → Bid := ![3, 2, 0, 0]
def faults : Fin 3 → List Server.Interruption := fun k => if k = 0 then failedFirst else []

theorem aborted_zero_bid_does_not_bind :
    (Server.project (Server.run Server.initial (Server.honestTrace values faults))).admissions 0 = some (0, 3) := by
  decide +kernel

theorem recovered_payment_is_single :
    let result := Server.run Server.initial (Server.honestTrace values faults)
    (Server.replay (Server.commit (Server.recover (Server.crash result))).durable).ledger.seller = 2 := by
  decide +kernel

def poisonedCache : Server.State :=
  { Server.initial with cache := some ⟨initial, ⟨fun _ => 999, 999⟩⟩ }

theorem recovery_ignores_poisoned_volatile_cache :
    (Server.recover poisonedCache).cache = some Server.genesis := rfl

theorem late_abort_cannot_refund :
    let result := Server.run Server.initial (Server.honestTrace values faults)
    let aborted := Server.execute result (true, fun _ => .abort)
    (Server.replay aborted.durable).ledger.seller = 2 ∧
      (Server.replay aborted.durable).ledger.bidder 0 = 1 := by decide +kernel

def counterProcess (i : Player) : Protocol.Process (arena.PrivateType i) (arena.View i) (arena.Action i) ℕ where
  initial _ := PMF.pure 0
  resume _ memory := .emit (.submit 0 3) (memory + 1)

def inactive : arena.Activation := ⟨fun _ _ => false, fun _ => .silence⟩

/-- Hidden inactive slots cannot advance private code or secretly consume randomness. -/
theorem inactive_preserves_memory (types : arena.Types) :
    (Protocol.Processes.run arena types counterProcess service inactive 1).map Prod.snd =
      PMF.pure (fun _ => 0) := by
  simp [Protocol.Processes.run, Protocol.Processes.next, counterProcess, inactive,
    arena, service, independent_pure, PMF.pure_bind, PMF.pure_map]

theorem no_release_query_before_close (left right : Disclosure.ReleaseOracle (Set.univ : Set Player))
    (a : (i : (Set.univ : Set Player)) → Action) :
    Disclosure.advance left (Disclosure.erase initial) a =
      Disclosure.advance right (Disclosure.erase initial) a := rfl

theorem no_release_query_after_close (left right : Disclosure.ReleaseOracle (Set.univ : Set Player))
    (s : Disclosure.Visible (Set.univ : Set Player)) (closed : 3 ≤ s.clock)
    (a : (i : (Set.univ : Set Player)) → Action) :
    Disclosure.advance left s a = Disclosure.advance right s a := by
  simp [Disclosure.advance, closed]

def forgedIdentity : Complete.Deployment :=
  { Complete.referenceDeployment with platform :=
      { Complete.referencePlatform with route := fun _ a => (1, a) } }

theorem identity_forgery_fails_contract : ¬ Complete.authentic forgedIdentity := by
  intro auth
  have bad := congrArg Prod.fst (auth 0 .silence)
  change (1 : Player) = 0 at bad
  exact (by decide : (1 : Player) ≠ 0) bad

def lostAppend : Complete.Deployment :=
  { Complete.referenceDeployment with platform :=
      { Complete.referencePlatform with append := fun log _ => log } }

theorem lost_write_fails_contract : ¬ Complete.durable lostAppend := by
  intro storage
  have bad := congrArg List.length (storage.1 [] (true, fun _ => .silence))
  exact (by decide : (0 : ℕ) ≠ 1) bad

theorem fee_changes_participation :
    Server.netUtility Server.feeExample 3 1 0 (Server.honestTrace Server.feeExample (fun _ => [])) <
      Server.netUtility Server.feeExample 3 1 0 Server.abstainingTrace := by
  rw [Server.positive_fee_breaks_participation.1, Server.positive_fee_breaks_participation.2]
  norm_num

theorem absent_contract_cannot_be_used (argument : Verification.Argument Complete.Deployment Complete.premises)
    (bad : "undeclared-contract" ∈ argument.dependencies) : False := by
  obtain ⟨premise, member, named⟩ := argument.known _ bad
  simp [Complete.premises] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> contradiction

end DovetailAuctionTests

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailAuctionTests && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected auction regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Auction regression audit passed for {checked} declarations."
