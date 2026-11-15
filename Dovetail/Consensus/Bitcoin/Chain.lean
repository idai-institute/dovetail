import Dovetail.Consensus.Bitcoin.Locks
import Dovetail.Consensus.Bitcoin.Supply
import Dovetail.Consensus.Bitcoin.Sigops

/-! Mainnet-shaped contextual validation and full replay for reorganizations.
The interface boundary is explicit. Encoding realizes hashing, serialization,
weight and witness commitments; Script realization can be supplied by ScriptVerify.
The actual candidate block hash is passed to the checker for historical flags.
Sigop counting is concrete and follows the evolving transaction UTXO view. -/
namespace Dovetail.Consensus.Bitcoin

structure Header where
  version : Int32
  parent : Digest
  merkleRoot : Digest
  time : UInt32
  bits : UInt32
  nonce : UInt32
  deriving Repr, DecidableEq

structure Block where
  header : Header
  coinbase : Transaction
  transactions : List Transaction
  deriving Repr, DecidableEq

/-- No proofs in this interface and no assumed hash injectivity. Changing these
functions changes the modeled protocol. Full Core equivalence is not proved. -/
structure Primitives where
  headerHash : Header → Digest
  transactionId : Transaction → Digest
  merkleRoot : List Transaction → Digest × Bool
  scripts : ℕ → ℕ → Digest → UTXO → ScriptChecker
  blockWeight : Block → ℕ
  witnessCommitment : ℕ → Block → Bool

def genesis : Header :=
  ⟨1, ⟨0, by decide⟩,
   ⟨0x4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b, by decide⟩,
   1231006505, 0x1d00ffff, 2083236893⟩

structure ChainState where
  /-- Newest first, including the anchor. The anchor's coinbase is unspendable. -/
  headers : List Header
  utxo : UTXO
  work : ℕ
  allowance : ℕ
  deriving Repr, DecidableEq

def initialState : ChainState := ⟨[genesis], [], blockWork (decodeCompact genesis.bits).value, 0⟩
def tip (s : ChainState) : Header := s.headers.headD genesis
def medianTime (headers : List Header) : ℕ :=
  let times := ((headers.take 11).map (fun h => h.time.toNat)).insertionSort (· ≤ ·)
  times[times.length / 2]?.getD 0

def versionValid (height : ℕ) (version : Int32) : Bool :=
  decide ((227931 ≤ height → 2 ≤ version.toInt) ∧
    (363725 ≤ height → 3 ≤ version.toInt) ∧ (388381 ≤ height → 4 ≤ version.toInt))

def headerValid (p : Primitives) (now : ℕ) (s : ChainState) (h : Header) : Bool :=
  h.parent == p.headerHash (tip s) &&
  h.bits == nextBits s.headers.length (tip s).bits (tip s).time.toNat
    ((s.headers[2015]?).getD genesis).time.toNat &&
  checkPoW powLimit h.bits (p.headerHash h) &&
  decide (medianTime s.headers < h.time.toNat ∧ h.time.toNat ≤ now + 7200 ∧ s.headers.length < 2 ^ 31) &&
  versionValid s.headers.length h.version

def coinbaseValid (height time : ℕ) (tx : Transaction) : Bool :=
  match tx.inputs with
  | [i] => decide (i.previous.1.val = 0 ∧ i.previous.2 = 0xffffffff ∧
      2 ≤ i.scriptSig.length ∧ i.scriptSig.length ≤ 100) &&
      !tx.outputs.isEmpty && isFinal tx height time &&
      (decide (height < 227931) || checkCoinbaseHeight height i.scriptSig)
  | _ => false

/-- BIP113 switches absolute transaction locks to parent median time. -/
def lockTimeCutoff (s : ChainState) (blockTime : ℕ) : ℕ :=
  if s.headers.length < 419328 then blockTime else medianTime s.headers

def coinMedianTime (s : ChainState) (height : ℕ) : ℕ :=
  medianTime (s.headers.drop (s.headers.length - 1 - (height - 1)))

def bodyValid (p : Primitives) (s : ChainState) (b : Block) : Bool :=
  b.header.merkleRoot == (p.merkleRoot (b.coinbase :: b.transactions)).1 &&
  !(p.merkleRoot (b.coinbase :: b.transactions)).2 &&
  decide (p.blockWeight b ≤ 4000000 ∧ Sigops.blockCost p.transactionId (Script.mainnetFlags s.headers.length (p.headerHash b.header))
    s.headers.length s.utxo b.coinbase b.transactions ≤ 80000) &&
  p.witnessCommitment s.headers.length b && coinbaseValid s.headers.length (lockTimeCutoff s b.header.time.toNat) b.coinbase &&
  freshId (p.transactionId b.coinbase) s.utxo &&
  b.transactions.all (fun tx => freshId (p.transactionId tx) s.utxo)

/-- Sequence locks need the coin heights at each transaction's actual turn;
same-block dependencies therefore use the evolving UTXO, not the parent UTXO. -/
def executeTransactions (p : Primitives) (s : ChainState) (blockTime : ℕ) (blockHash : Digest) :
    List Transaction → UTXO → Option (UTXO × ℕ)
  | [], u => some (u, 0)
  | tx :: txs, u => do
      if !sequenceValid s.headers.length (medianTime s.headers) (coinMedianTime s) tx u then none
      else
        let (next, fee) ← applyTransaction p.transactionId
          (p.scripts s.headers.length (medianTime s.headers) blockHash u) s.headers.length (lockTimeCutoff s blockTime) tx u
        let (final, fees) ← executeTransactions p s blockTime blockHash txs next
        if fee + fees ≤ maxMoney then some (final, fee + fees) else none

theorem execution_conservation (p : Primitives) (s : ChainState) (blockTime : ℕ) (blockHash : Digest) (txs : List Transaction)
    (u final : UTXO) (fees : ℕ) (hu : unique u)
    (h : executeTransactions p s blockTime blockHash txs u = some (final, fees)) :
    balance final + fees + transactionBurns txs = balance u ∧ unique final := by
  induction txs generalizing u final fees with
  | nil => simp only [executeTransactions, Option.some.injEq, Prod.mk.injEq] at h
           rcases h with ⟨rfl,rfl⟩; exact ⟨by simp [transactionBurns], hu⟩
  | cons tx txs ih =>
    simp only [executeTransactions] at h
    split at h
    · contradiction
    · cases e : applyTransaction p.transactionId (p.scripts s.headers.length (medianTime s.headers) blockHash u)
          s.headers.length (lockTimeCutoff s blockTime) tx u with
      | none => simp [e] at h
      | some out =>
        simp only [e, bind, Option.bind] at h
        cases f : executeTransactions p s blockTime blockHash txs out.1 with
        | none => simp [f] at h
        | some tail =>
          simp only [f, bind, Option.bind] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            have hc := transaction_conservation _ _ _ _ tx u out.1 out.2 e
            have ht := ih out.1 tail.1 tail.2 hc.2 f
            exact ⟨by simp only [transactionBurns, List.map_cons, List.sum_cons] at *; omega, ht.2⟩
          · contradiction

/-- The separate counting pass agrees with the actual accepted UTXO transitions,
including same-block dependent spends and pruned outputs. -/
theorem execution_sigops (p : Primitives) (s : ChainState) (blockTime : ℕ) (blockHash : Digest) (flags : Script.Flags)
    (txs : List Transaction) (u final : UTXO) (fees : ℕ)
    (h : executeTransactions p s blockTime blockHash txs u = some (final, fees)) :
    Sigops.ExecutionCost p.transactionId (p.scripts s.headers.length (medianTime s.headers) blockHash)
      s.headers.length (lockTimeCutoff s blockTime) flags txs u final
      (Sigops.transactionsCost p.transactionId flags s.headers.length txs u) := by
  induction txs generalizing u final fees with
  | nil => cases h; exact .nil u
  | cons tx txs ih =>
      simp only [executeTransactions] at h
      split at h
      · contradiction
      · cases e : applyTransaction p.transactionId (p.scripts s.headers.length (medianTime s.headers) blockHash u)
            s.headers.length (lockTimeCutoff s blockTime) tx u with
        | none => simp [e] at h
        | some out =>
            simp only [e, bind, Option.bind] at h
            cases f : executeTransactions p s blockTime blockHash txs out.1 with
            | none => simp [f] at h
            | some tail =>
                simp only [f, bind, Option.bind] at h
                split at h
                · cases h
                  have view := Sigops.transactionView_agrees _ _ _ _ tx u out.1 out.2 e
                  simp only [Sigops.transactionsCost, view]
                  exact .cons tx txs u out.1 tail.1 out.2 _ e (ih out.1 tail.1 tail.2 f)
                · contradiction

/-- Core inserts the coinbase first. It cannot be spent in the same block,
because its actual coin metadata is subject to the 100-block maturity rule. -/
def seedCoinbase (p : Primitives) (s : ChainState) (b : Block) : Option UTXO :=
  let base := createOutputs (p.transactionId b.coinbase) s.headers.length true b.coinbase.outputs ++ s.utxo
  if unique base ∧ outputValue b.coinbase ≤ maxMoney then some base else none

theorem seedCoinbase_accounting (p : Primitives) (s : ChainState) (b : Block) (base : UTXO)
    (h : seedCoinbase p s b = some base) :
    balance base + burnedValue b.coinbase.outputs = balance s.utxo + outputValue b.coinbase ∧ unique base := by
  unfold seedCoinbase at h
  dsimp only at h
  split at h
  · rename_i valid
    cases h
    refine ⟨?_, valid.1⟩
    have ho := createOutputs_balance (p.transactionId b.coinbase) s.headers.length true b.coinbase.outputs
    simp only [balance, List.map_append, List.sum_append] at *
    unfold outputValue
    omega
  · contradiction

def connect (p : Primitives) (now : ℕ) (s : ChainState) (b : Block) : Option ChainState := do
  if !(headerValid p now s b.header && bodyValid p s b) then none
  else
    let base ← seedCoinbase p s b
    let (final, fees) ← executeTransactions p s b.header.time.toNat (p.headerHash b.header) b.transactions base
    if outputValue b.coinbase ≤ subsidy s.headers.length + fees then
      some ⟨b.header :: s.headers, final,
        s.work + blockWork (decodeCompact b.header.bits).value,
        s.allowance + subsidy s.headers.length⟩
    else none

def Monetary (s : ChainState) : Prop := unique s.utxo ∧ balance s.utxo ≤ s.allowance

theorem initial_monetary : Monetary initialState := by constructor <;> decide

theorem connect_monetary (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (hs : Monetary s) (h : connect p now s b = some next) : Monetary next := by
  unfold connect at h
  split at h
  · contradiction
  · cases e : seedCoinbase p s b with
    | none => simp [e] at h
    | some base =>
      simp only [e, bind, Option.bind] at h
      cases f : executeTransactions p s b.header.time.toNat (p.headerHash b.header) b.transactions base with
      | none => simp [f] at h
      | some out =>
        simp only [f, bind, Option.bind] at h
        split at h
        · rename_i valid
          cases h
          have hb := seedCoinbase_accounting p s b base e
          have hc := execution_conservation p s b.header.time.toNat (p.headerHash b.header) b.transactions base out.1 out.2 hb.2 f
          refine ⟨hc.2, ?_⟩
          have hm := hs.2
          change balance out.1 ≤ s.allowance + subsidy s.headers.length
          omega
        · contradiction

theorem connect_header (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) : headerValid p now s b.header = true := by
  unfold connect at h
  split at h
  · contradiction
  · rename_i valid
    have hv : headerValid p now s b.header = true ∧ bodyValid p s b = true := by simpa using valid
    exact hv.1

theorem connect_body (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) : bodyValid p s b = true := by
  unfold connect at h
  split at h
  · contradiction
  · rename_i valid
    have hv : headerValid p now s b.header = true ∧ bodyValid p s b = true := by simpa using valid
    exact hv.2

/-- Every accepted block enforces the concrete contextual sigop limit. -/
theorem connect_sigop_limit (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) :
    Sigops.blockCost p.transactionId (Script.mainnetFlags s.headers.length (p.headerHash b.header))
      s.headers.length s.utxo b.coinbase b.transactions ≤ 80000 := by
  have hb := connect_body p now s next b h
  simp only [bodyValid, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.1.2.2

/-- Chronological full replay. A competing branch starts from the anchor, never
from the old tip's UTXO, so rollback does not retain orphaned payments. -/
def replayFrom (p : Primitives) (now : ℕ) : ChainState → List Block → Option ChainState
  | s, [] => some s
  | s, b :: bs => (connect p now s b).bind fun next => replayFrom p now next bs

def replay (p : Primitives) (now : ℕ) (blocks : List Block) : Option ChainState :=
  replayFrom p now initialState blocks

theorem replayFrom_monetary (p : Primitives) (now : ℕ) (blocks : List Block)
    (s final : ChainState) (hs : Monetary s) (h : replayFrom p now s blocks = some final) : Monetary final := by
  induction blocks generalizing s with
  | nil => cases h; exact hs
  | cons b bs ih =>
    simp only [replayFrom] at h
    cases e : connect p now s b with
    | none => simp [e] at h
    | some next => exact ih next (connect_monetary p now s next b hs e) (by simpa [e] using h)

theorem replay_monetary (p : Primitives) (now : ℕ) (blocks : List Block) (s : ChainState)
    (h : replay p now blocks = some s) : Monetary s :=
  replayFrom_monetary p now blocks initialState s initial_monetary h

/-- The allowance field is linked to the actual chain height; it is not an
unconstrained budget that could make monetary safety vacuous. -/
def Scheduled (s : ChainState) : Prop :=
  s.allowance + initialSubsidy = subsidyPrefix s.headers.length

theorem initial_scheduled : Scheduled initialState := by unfold Scheduled; decide

theorem connect_scheduled (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (hs : Scheduled s) (h : connect p now s b = some next) : Scheduled next := by
  unfold connect at h
  split at h
  · contradiction
  · cases e : seedCoinbase p s b with
    | none => simp [e] at h
    | some base =>
      simp only [e, bind, Option.bind] at h
      cases f : executeTransactions p s b.header.time.toNat (p.headerHash b.header) b.transactions base with
      | none => simp [f] at h
      | some out =>
        simp only [f, bind, Option.bind] at h
        split at h
        · cases h
          simp only [Scheduled, List.length_cons, subsidyPrefix, Finset.sum_range_succ] at *
          omega
        · contradiction

theorem replayFrom_scheduled (p : Primitives) (now : ℕ) (blocks : List Block)
    (s final : ChainState) (hs : Scheduled s) (h : replayFrom p now s blocks = some final) : Scheduled final := by
  induction blocks generalizing s with
  | nil => cases h; exact hs
  | cons b bs ih =>
    simp only [replayFrom] at h
    cases e : connect p now s b with
    | none => simp [e] at h
    | some next => exact ih next (connect_scheduled p now s next b hs e) (by simpa [e] using h)

/-- Global supply bound for every accepted branch, excluding the genesis reward
from spendable UTXOs. Holds for arbitrary primitive functions, even permissive
script checkers, and for arbitrary block counts and reorganization depths. -/
theorem replay_supply_cap (p : Primitives) (now : ℕ) (blocks : List Block) (s : ChainState)
    (h : replay p now blocks = some s) : balance s.utxo + initialSubsidy ≤ scheduledSupply := by
  have hm := replay_monetary p now blocks s h
  have hs := replayFrom_scheduled p now blocks initialState s initial_scheduled h
  have hb := subsidyPrefix_bounded s.headers.length
  unfold Scheduled at hs
  have hbalance := hm.2
  omega

/-- Value in a block's outputs that are pruned as provably unspendable at creation.
It depends only on the block, not on the UTXO set it is connected to. -/
def blockBurns (b : Block) : ℕ := burnedValue b.coinbase.outputs + transactionBurns b.transactions

/-- One accepted block's monetary record. `fees` comes from actual execution
against the evolving UTXO set; `claimed` is the coinbase output value. -/
structure BlockAccount where
  subsidy : ℕ
  fees : ℕ
  claimed : ℕ
  burned : ℕ
  deriving Repr, DecidableEq

/-- Issuance and fees that the coinbase did not claim. -/
def BlockAccount.unclaimed (a : BlockAccount) : ℕ := a.subsidy + a.fees - a.claimed

/-- The record computed by the same seeding and execution steps as `connect`. -/
def blockAccount (p : Primitives) (s : ChainState) (b : Block) : Option BlockAccount := do
  let base ← seedCoinbase p s b
  let out ← executeTransactions p s b.header.time.toNat (p.headerHash b.header) b.transactions base
  pure ⟨subsidy s.headers.length, out.2, outputValue b.coinbase, blockBurns b⟩

/-- Exact per-block accounting: the new UTXO balance plus burns plus unclaimed
reward equals the old balance plus this height's subsidy. The claim bound shows
that `unclaimed` is a true difference, not truncated subtraction. -/
theorem connect_accounting (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) :
    ∃ a, blockAccount p s b = some a ∧ a.subsidy = subsidy s.headers.length ∧
      a.burned = blockBurns b ∧ a.claimed ≤ a.subsidy + a.fees ∧
      balance next.utxo + a.burned + a.unclaimed = balance s.utxo + a.subsidy ∧
      next.allowance = s.allowance + a.subsidy := by
  unfold connect at h
  split at h
  · contradiction
  · cases e : seedCoinbase p s b with
    | none => simp [e] at h
    | some base =>
      simp only [e, bind, Option.bind] at h
      cases f : executeTransactions p s b.header.time.toNat (p.headerHash b.header) b.transactions base with
      | none => simp [f] at h
      | some out =>
        simp only [f, bind, Option.bind] at h
        split at h
        · rename_i claim
          cases h
          have hb := seedCoinbase_accounting p s b base e
          have hc := execution_conservation p s b.header.time.toNat (p.headerHash b.header)
            b.transactions base out.1 out.2 hb.2 f
          refine ⟨⟨subsidy s.headers.length, out.2, outputValue b.coinbase, blockBurns b⟩,
            by simp [blockAccount, e, f], rfl, rfl, claim, ?_, rfl⟩
          simp only [BlockAccount.unclaimed, blockBurns]
          omega
        · contradiction

/-- Full replay that also returns each accepted block's record, chronologically. -/
def replayAccountsFrom (p : Primitives) (now : ℕ) :
    ChainState → List Block → Option (ChainState × List BlockAccount)
  | s, [] => some (s, [])
  | s, b :: bs => do
      let next ← connect p now s b
      let a ← blockAccount p s b
      let rest ← replayAccountsFrom p now next bs
      pure (rest.1, a :: rest.2)

def replayAccounts (p : Primitives) (now : ℕ) (blocks : List Block) :
    Option (ChainState × List BlockAccount) :=
  replayAccountsFrom p now initialState blocks

/-- The recording replay accepts exactly the chains of `replayFrom`. -/
theorem replayAccountsFrom_state (p : Primitives) (now : ℕ) (blocks : List Block)
    (s final : ChainState) (accounts : List BlockAccount)
    (h : replayAccountsFrom p now s blocks = some (final, accounts)) :
    replayFrom p now s blocks = some final := by
  induction blocks generalizing s accounts with
  | nil => simp only [replayAccountsFrom, Option.some.injEq, Prod.mk.injEq] at h; simp [replayFrom, h.1]
  | cons b bs ih =>
    simp only [replayAccountsFrom] at h
    cases e : connect p now s b with
    | none => simp [e] at h
    | some next =>
      cases ea : blockAccount p s b with
      | none => simp [e, ea] at h
      | some a =>
        cases r : replayAccountsFrom p now next bs with
        | none => simp [e, ea, r] at h
        | some rest =>
          simp only [e, ea, r, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
          simp only [replayFrom, e, Option.bind]
          exact ih next rest.2 (by rw [r, ← h.1])

/-- Telescoped accounting over an accepted branch from any starting state. -/
theorem replayAccountsFrom_accounting (p : Primitives) (now : ℕ) (blocks : List Block)
    (s final : ChainState) (h : replayFrom p now s blocks = some final) :
    ∃ accounts, replayAccountsFrom p now s blocks = some (final, accounts) ∧
      accounts.length = blocks.length ∧
      (∀ a ∈ accounts, a.claimed ≤ a.subsidy + a.fees) ∧
      (accounts.map BlockAccount.burned).sum = (blocks.map blockBurns).sum ∧
      balance final.utxo + (accounts.map BlockAccount.burned).sum +
        (accounts.map BlockAccount.unclaimed).sum + s.allowance =
        balance s.utxo + final.allowance := by
  induction blocks generalizing s with
  | nil =>
    simp only [replayFrom, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp [replayAccountsFrom]⟩
  | cons b bs ih =>
    simp only [replayFrom] at h
    cases e : connect p now s b with
    | none => simp [e] at h
    | some next =>
      obtain ⟨a, ea, -, burned, claim, step, allowance⟩ := connect_accounting p now s next b e
      obtain ⟨rest, r, len, claims, burns, tail⟩ := ih next (by simpa [e] using h)
      refine ⟨a :: rest, ?_, by simp [len], ?_, ?_, ?_⟩
      · simp [replayAccountsFrom, e, ea, r]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact claim
        · exact claims x hx
      · simp only [List.map_cons, List.sum_cons, burns, burned]
      · simp only [List.map_cons, List.sum_cons]
        omega

/-- Exact chain-level supply accounting for every accepted branch. Each unit of
scheduled issuance after the unspendable genesis reward is in exactly one place:
the UTXO set, an output pruned as unspendable, or reward the coinbase did not
claim. Burns are a function of the blocks alone; unclaimed reward is determined
by the recorded replay. `replay_supply_cap` is the inequality this refines.
Coin identity and repeated consumption are not addressed here. -/
theorem replay_exact_supply (p : Primitives) (now : ℕ) (blocks : List Block) (s : ChainState)
    (h : replay p now blocks = some s) :
    ∃ accounts, replayAccounts p now blocks = some (s, accounts) ∧
      accounts.length = blocks.length ∧
      (∀ a ∈ accounts, a.claimed ≤ a.subsidy + a.fees) ∧
      balance s.utxo + (blocks.map blockBurns).sum +
        (accounts.map BlockAccount.unclaimed).sum + initialSubsidy =
        subsidyPrefix s.headers.length := by
  obtain ⟨accounts, r, len, claims, burns, total⟩ :=
    replayAccountsFrom_accounting p now blocks initialState s h
  have scheduled := replayFrom_scheduled p now blocks initialState s initial_scheduled h
  refine ⟨accounts, r, len, claims, ?_⟩
  unfold Scheduled at scheduled
  rw [← burns]
  have start : balance initialState.utxo = 0 ∧ initialState.allowance = 0 := by decide
  omega

end Dovetail.Consensus.Bitcoin
