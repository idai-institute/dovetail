import Dovetail.Examples.AuctionProtocol
import Dovetail.Protocol.Refinement

/-! Executable reference service over a durable append-only transaction log.
An atomic durable append is the explicit storage primitive. Preparing is volatile;
crashing discards uncommitted work; recovery replays committed transactions. Each
committed record applies admission or one atomic escrow settlement. The server is
trusted with bids. Authentication supplies port identity, never a payload field. -/
namespace Dovetail.Examples.Auction.Server
open scoped BigOperators
abbrev Request := Bool × (Player → Action)

structure Ledger where
  bidder : Player → ℕ
  seller : ℕ

structure Snapshot where
  auction : State
  ledger : Ledger

def genesis : Snapshot := ⟨initial, ⟨fun _ => 3, 0⟩⟩

/-- Materialize settlement balances in the committed snapshot. This function is
executable and separate from the abstract state's derived balance definitions. -/
def applyRecord (s : Snapshot) (request : Request) : Snapshot :=
  let next := transition s.auction request.1 request.2
  let ledger := if 3 ≤ s.auction.clock then s.ledger
    else if 3 ≤ next.clock then
      match chooseWinner (reports next) with
      | none => s.ledger
      | some i => ⟨Function.update s.ledger.bidder i (s.ledger.bidder i - price (reports next)),
          s.ledger.seller + price (reports next)⟩
    else s.ledger
  ⟨next, ledger⟩

def Consistent (s : Snapshot) : Prop :=
  s.ledger.bidder = wallet s.auction ∧ s.ledger.seller = seller s.auction

theorem genesis_consistent : Consistent genesis := by
  constructor <;> rfl

theorem apply_consistent (s : Snapshot) (request : Request) (safe : Consistent s) :
    Consistent (applyRecord s request) := by
  rcases request with ⟨enabled, actions⟩
  by_cases closed : 3 ≤ s.auction.clock
  · simp [applyRecord, settlement_final s.auction closed, closed, Consistent, safe.1, safe.2]
  · have beforeWallet : s.ledger.bidder = fun _ => 3 := by
      rw [safe.1]; funext i; simp [wallet, closed]
    have beforeSeller : s.ledger.seller = 0 := by simp [safe.2, seller, closed]
    by_cases done : 3 ≤ (transition s.auction enabled actions).clock
    · cases hw : chooseWinner (reports (transition s.auction enabled actions)) with
      | none =>
        simp [applyRecord, closed, done, hw, Consistent, beforeWallet, beforeSeller, wallet, seller]
        funext i
        simp [wallet, done, hw]
      | some i =>
        constructor
        · funext j
          by_cases eq : j = i
          · subst j
            simp [applyRecord, closed, done, hw, beforeWallet, wallet]
          · simp [applyRecord, closed, done, hw, beforeWallet, wallet, eq, Ne.symm eq]
        · simp [applyRecord, closed, done, hw, beforeSeller, seller]
    · simp [applyRecord, closed, done, Consistent, beforeWallet, beforeSeller, wallet, seller]
      funext i
      simp [wallet, done]

/-- Replaying the same durable log reconstructs both auction and ledger state. -/
def replay : List Request → Snapshot
  | [] => genesis
  | request :: tail => tail.foldl applyRecord (applyRecord genesis request)

theorem replay_eq_fold (log : List Request) : replay log = log.foldl applyRecord genesis := by
  cases log <;> rfl

theorem replay_append (log : List Request) (request : Request) :
    replay (log ++ [request]) = applyRecord (replay log) request := by
  simp [replay_eq_fold, List.foldl_append]

/-- The ledger rebuilt by replaying any durable log is consistent. -/
theorem replay_consistent (log : List Request) : Consistent (replay log) := by
  induction log using List.reverseRecOn with
  | nil => exact genesis_consistent
  | append_singleton log request ih =>
    rw [replay_append]
    exact apply_consistent _ _ ih

structure State where
  durable : List Request
  pending : Option Request
  cache : Option Snapshot
  online : Bool

def initial : State := ⟨[], none, some genesis, true⟩
def project (s : State) : Auction.State := (replay s.durable).auction

def prepare (s : State) (request : Request) : State :=
  if s.online then {s with pending := some request} else s

def commit (s : State) : State :=
  if s.online then
    match s.pending with
    | none => s
    | some request =>
      let log := s.durable ++ [request]
      ⟨log, none, some (replay log), true⟩
  else s

def crash (s : State) : State := ⟨s.durable, none, none, false⟩
def recover (s : State) : State := ⟨s.durable, none, some (replay s.durable), true⟩

/-- A crash does not change the projected auction state. -/
theorem crash_preserves (s : State) : project (crash s) = project s := rfl
/-- Recovery does not change the projected auction state. -/
theorem recover_preserves (s : State) : project (recover s) = project s := rfl
theorem prepare_preserves (s : State) (request : Request) : project (prepare s request) = project s := by
  simp only [prepare]; split <;> rfl

theorem crash_discards_uncommitted (s : State) (request : Request) :
    project (recover (crash (prepare s request))) = project s := by
  simp only [recover_preserves, crash_preserves, prepare_preserves]

theorem commit_once (s : State) : commit (commit s) = commit s := by
  simp only [commit]
  split
  · split
    · simp_all
    · simp [commit]
  · simp_all

/-- Complete one service operation using recovery, prepare and durable commit.
The scheduler may interrupt those steps; successful uninterrupted completion is
what the atomic high-level service call represents. -/
def execute (s : State) (request : Request) : State := commit (prepare (recover s) request)

theorem execute_projects (s : State) (request : Request) :
    project (execute s request) = transition (project s) request.1 request.2 := by
  simp [execute, commit, prepare, recover, project, replay_append, applyRecord]

/-- A committed request survives a crash: executing it, crashing and recovering gives the auction
state after that request. -/
theorem committed_survives_crash (s : State) (request : Request) :
    project (recover (crash (execute s request))) = transition (project s) request.1 request.2 :=
  execute_projects s request

/-- Money is conserved: in the ledger rebuilt from the durable log, the seller's and bidders'
balances total 12. -/
theorem ledger_conservation (s : State) :
    (replay s.durable).ledger.seller + ∑ i, (replay s.durable).ledger.bidder i = 12 := by
  have safe := replay_consistent s.durable
  rw [safe.1, safe.2]
  exact derived_ledger_identity _

/-- Raw per-bidder payload. Identity comes from the authenticated port. Submitting
on one port cannot write a different bidder's slot. Delivery/retry policy is explicit. -/
def deliver (buffer : Player → Action) (authenticated : Player) (payload : Action) : Player → Action :=
  Function.update buffer authenticated payload

theorem port_isolation (buffer : Player → Action) (i j : Player) (different : j ≠ i) (a : Action) :
    deliver buffer i a j = buffer j := by simp [deliver, different]

/-- Only the authenticated bidder's reply is exported; log/cache contents stay on
this trusted server. The public result is part of the abstract view. -/
def reply (s : State) (authenticated : Player) := view (project s) authenticated

noncomputable section

abbrev service : Protocol.Service roundInterface where
  State := State
  initial := PMF.pure initial
  invoke request s := PMF.pure (execute s request, ())

/-- Covers every client program over the round interface, not only honest calls. -/
def refinement : Protocol.ServiceRefinement service roundService where
  project := project
  initial := by simp [service, roundService, PMF.pure_map]; rfl
  invoke request s := by
    simp [service, roundService, PMF.pure_map, execute_projects]

theorem all_programs (p : Protocol.Program roundInterface Unit) :
    (p.run service).map (fun out => (project out.1, out.2)) = p.run roundService :=
  refinement.run p
end
end Dovetail.Examples.Auction.Server
