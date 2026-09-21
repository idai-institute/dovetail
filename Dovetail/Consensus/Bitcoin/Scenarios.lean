import Dovetail.Consensus.Bitcoin.Network

/-! Explicitly synthetic hash/script backend for inexpensive executable attack
scenarios. It does not mine actual Bitcoin blocks or realize authentication.
Concrete SHA256d is supplied separately by Encoding. -/
namespace Dovetail.Consensus.Bitcoin.Scenarios
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def digest (n : ℕ) : Digest := ⟨n % hashSpace, Nat.mod_lt _ (by decide)⟩
def primitives : Primitives where
  headerHash h := digest h.nonce.toNat
  transactionId tx := digest ((tx.inputs.headD ⟨(digest 0, 0), [], 0, []⟩).scriptSig.headD 0).toNat
  merkleRoot _ := (digest 0, false)
  scripts _ _ _ _ _ _ := true
  blockWeight _ := 1000
  sigopCost _ _ _ := 0
  witnessCommitment _ _ := true

def now : ℕ := 2000000000
def coinbase (tag : UInt8) (amount : ℕ := 10) : Transaction :=
  ⟨1, [⟨(digest 0, 0xffffffff), [tag, 0], 0xffffffff, []⟩], [⟨amount, [tag]⟩], 0⟩

def makeBlock (s : ChainState) (tag : UInt8) (transactions : List Transaction := []) : Block :=
  ⟨⟨4, primitives.headerHash (tip s), digest 0,
      UInt32.ofNat ((tip s).time.toNat + 600), (tip s).bits, tag.toUInt32⟩,
    coinbase tag, transactions⟩

def blockA := makeBlock initialState 1
def blockB := makeBlock initialState 2
def stateA := (connect primitives now initialState blockA).getD initialState
def stateB := (connect primitives now initialState blockB).getD initialState
def blockC := makeBlock stateB 3
def nodeA := (submit primitives now [blockA] initialNode).1
def reorganized := (submit primitives now [blockB, blockC] nodeA).1

theorem nonvacuous_branches : (replay primitives now [blockA]).isSome = true ∧
    (replay primitives now [blockB, blockC]).isSome = true := by decide

theorem valid_reorganization : reorganized.chain = [blockB, blockC] ∧
    (digest 1, 0) ∉ reorganized.state.utxo.map Prod.fst ∧
    (digest 1, 0) ∈ nodeA.state.utxo.map Prod.fst := by decide

theorem equal_work_keeps_incumbent : submit primitives now [blockB] nodeA = (nodeA, .retained) := by decide

def overpaid : Block := { blockA with coinbase := coinbase 1 (initialSubsidy + 1) }
theorem overpaid_rejected : replay primitives now [overpaid] = none := by decide

def spendFirst (tag : UInt8) : Transaction :=
  ⟨2, [⟨(digest 1, 0), [tag], 0xffffffff, []⟩], [⟨7, [tag]⟩], 0⟩
theorem same_block_coinbase_rejected :
    replay primitives now [{blockA with transactions := [spendFirst 200]}] = none := by decide

theorem wrong_difficulty_rejected :
    replay primitives now [{blockA with header.bits := 0x1c00ffff}] = none := by decide

def partitioned : Fin 2 → Node :=
  Network.deliver primitives now (some (1, [blockB]))
    (Network.deliver primitives now (some (0, [blockA])) (fun _ => initialNode))

theorem partition_disagreement :
    (partitioned 0).chain ≠ (partitioned 1).chain ∧
    Validated primitives now (partitioned 0) ∧ Validated primitives now (partitioned 1) := by
  constructor
  · decide
  · constructor <;> unfold Validated <;> decide

/-- Per-header work comparison, not a claim these target lists are separately
valid branches from the real genesis with contextual retargeting. -/
theorem height_is_not_work : 3 * blockWork (2 ^ 224 - 1) < 2 * blockWork (2 ^ 223 - 1) := by decide

def grow : ℕ → ChainState → List Block × ChainState
  | 0, s => ([], s)
  | fuel + 1, s =>
      let b := makeBlock s (UInt8.ofNat s.headers.length)
      let next := (connect primitives now s b).getD s
      let rest := grow fuel next
      (b :: rest.1, rest.2)

/-- A maturity-respecting conflicting-spend/reorganization example for the
native demo. The generic replay and all-client proofs cover these executions;
runtime regression additionally checks the concrete outcomes. -/
def common := grow 100 initialState
def alice := makeBlock common.2 101 [spendFirst 200]
def bob := makeBlock common.2 102 [spendFirst 201]
def bobState := (connect primitives now common.2 bob).getD common.2
def bobExtension := makeBlock bobState 103
def paidAlice := (submit primitives now (common.1 ++ [alice]) initialNode).1
def paidBob := (submit primitives now (common.1 ++ [bob, bobExtension]) paidAlice).1

def reorgProgram : Protocol.Program api (Header × ℕ × UTXO) :=
  .call (.submit [blockA]) fun _ =>
  .call (.submit [blockB, blockC]) fun _ =>
  .call .tip fun reply => .pure reply

end Dovetail.Consensus.Bitcoin.Scenarios
