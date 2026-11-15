import Dovetail.Consensus.Bitcoin.Scenarios
import Dovetail.Consensus.Bitcoin.HashVectors
import Dovetail.Consensus.Bitcoin.InfiniteRace
import Dovetail.Consensus.Bitcoin.Wire
import Dovetail.Consensus.Bitcoin.WireRoundtrip
import Dovetail.Consensus.Bitcoin.Concrete
import Dovetail.Consensus.Bitcoin.SecpArithmetic
import Dovetail.Consensus.Bitcoin.SecpPrimes
import Dovetail.Consensus.Bitcoin.ScriptNumberRoundtrip
import Dovetail.Consensus.Bitcoin.TransactionAuthorization
import Dovetail.Consensus.Bitcoin.MiningGrowth
import Dovetail.Protocol.CertificateBuilders

noncomputable section
namespace Dovetail.Examples.Bitcoin
open Consensus.Bitcoin Verification
open scoped ENNReal

def model := Network.model 2 Scenarios.primitives Scenarios.now

def requirements : List (Requirement model) := [
  ⟨"mining/finite-experiment-validity", ∀ (nodes : ℕ) (Seed Memory : Type)
    [Fintype Seed] [Nonempty Seed] p now
    (controller : Mining.Session nodes Memory → Mining.Plan nodes Seed Memory) trials s,
    Mining.ValidSession p now s →
    ∀ out ∈ (Mining.experiment p now controller trials s).support,
      Mining.ValidSession p now out.1 ∧ out.2 ≤ trials⟩,
  ⟨"mining/delivered-work-per-accepted-discovery", ∀ (nodes : ℕ) (Seed Memory : Type)
    [Fintype Seed] [Nonempty Seed] p now
    (controller : Mining.Session nodes Memory → Mining.Plan nodes Seed Memory) trials s,
    Mining.ValidSession p now s →
    ∀ out ∈ (Mining.experiment p now controller trials s).support, ∀ i,
      Mining.workFloor s.views + minimumBlockWork * out.2 ≤ (out.1.views i).state.work⟩,
  ⟨"mining/finite-query-chainwork-lower-tail", ∀ (nodes : ℕ) (Seed Memory : Type)
    [Fintype Seed] [Nonempty Seed] p now
    (controller : Mining.Session nodes Memory → Mining.Plan nodes Seed Memory) trials k s,
    Mining.ValidSession p now s → ∀ δ z : ℝ≥0∞, z ≠ 0 → z ≤ 1 →
    Mining.QueryCoverage p now controller δ trials s →
    (Mining.experiment p now controller trials s).toOuterMeasure
      {out | ∃ i, (out.1.views i).state.work < Mining.workFloor s.views + minimumBlockWork * k} ≤
      AdaptiveMining.factor δ z ^ trials / z ^ k⟩,
  ⟨"mining/half-coverage-quarter-rate", ∀ (nodes : ℕ) (Seed Memory : Type)
    [Fintype Seed] [Nonempty Seed] p now
    (controller : Mining.Session nodes Memory → Mining.Plan nodes Seed Memory) r s,
    Mining.ValidSession p now s → Mining.QueryCoverage p now controller (1 / 2) (4 * r) s →
    (Mining.experiment p now controller (4 * r) s).toOuterMeasure
      {out | ∃ i, (out.1.views i).state.work < Mining.workFloor s.views + minimumBlockWork * r} ≤
      (81 / 128 : ℝ≥0∞) ^ r⟩,
  ⟨"mining/every-outcome-supply-cap", ∀ (nodes : ℕ) (Seed Memory : Type)
    [Fintype Seed] [Nonempty Seed] p now
    (controller : Mining.Session nodes Memory → Mining.Plan nodes Seed Memory) trials s,
    Mining.ValidSession p now s →
    ∀ out ∈ (Mining.experiment p now controller trials s).support, ∀ i,
      balance (out.1.views i).state.utxo + initialSubsidy ≤ scheduledSupply⟩,
  ⟨"script/signed-number-roundtrip", ∀ n, Script.decodeNumber (Script.encodeNumber n) = n⟩,
  ⟨"script/minimal-byte-roundtrip", ∀ bytes, Script.minimallyEncoded bytes = true →
    Script.encodeNumber (Script.decodeNumber bytes) = bytes⟩,
  ⟨"script/encoded-numbers-minimal", ∀ n, Script.minimallyEncoded (Script.encodeNumber n) = true⟩,
  ⟨"script/encoded-number-length-boundary", ∀ limit minimal n,
    Script.number limit minimal (Script.encodeNumber n) = some n ↔
      (Script.encodeNumber n).length ≤ limit⟩,
  ⟨"utxo/every-accepted-input-checked", ∀ identify verify height time tx u final fee,
    applyTransaction identify verify height time tx u = some (final, fee) →
    ∀ index input, tx.inputs[index]? = some input →
      ∃ coin, (input.previous, coin) ∈ u ∧ mature height coin = true ∧ verify tx index coin = true⟩,
  ⟨"authorization/taproot-key-path-transaction-signature",
    ∀ (identify : Transaction → Digest) (flags : Script.VerifyFlags) height time
      (tx : Transaction) (u final : UTXO) fee index (input : Input) (coin : Coin) key signature annex,
    unique u → flags.witness = true → flags.taproot = true →
    tx.inputs[index]? = some input → (input.previous, coin) ∈ u →
    key.length = 32 → coin.output.script = [0x51, 0x20] ++ key →
    Script.KeyPathWitness input.witness signature annex →
    applyTransaction identify (Script.checker flags u) height time tx u = some (final, fee) →
    input.scriptSig = [] ∧ Script.KeyPathAuthorized tx index u key signature annex⟩,
  ⟨"signature/field-modulus-prime", Nat.Prime Secp256k1.p⟩,
  ⟨"signature/scalar-modulus-prime", Nat.Prime Secp256k1.n⟩,
  ⟨"script/tapscript-recognized-key-verification-and-budget", ∀ (c : Script.Context) script state next sig key valid,
    sig.isEmpty = false → key.length = 32 →
    Script.checkSig {c with version := .tapscript} script state sig key = some (valid, next) →
    valid = true ∧ Script.schnorrCheck {c with version := .tapscript} state sig key = true ∧
      next.budget + 50 = state.budget⟩,
  ⟨"script/fuel-independent-execution", ∀ c script fuel bytes state final, bytes.length ≤ fuel →
    (Script.runFuel c script fuel bytes state = some final ↔ Script.Evaluation c script bytes state final)⟩,
  ⟨"script/execution-stack-bound", ∀ c script bytes state final,
    Script.Evaluation c script bytes state final → state.stack.length + state.alt.length ≤ 1000 →
    final.stack.length + final.alt.length ≤ 1000⟩,
  ⟨"script/pruned-outputs-cannot-verify", ∀ c scriptSig output witness, unspendable output = true →
    Script.verify c scriptSig output.script witness = false⟩,
  ⟨"signature/modular-exponentiation-correct", ∀ a modulus exponent,
    Secp256k1.powMod a modulus exponent = a ^ exponent % modulus⟩,
  ⟨"concrete/script-context", ∀ height time blockHash utxo,
    Concrete.primitives.scripts height time blockHash utxo =
      Script.checker {toFlags := Script.mainnetFlags height blockHash} utxo⟩,
  ⟨"concrete/every-adaptive-byte-client-supply-cap", ∀ now (X : Type) (program : Protocol.Program Wire.api X),
    ∀ out ∈ (program.run (Wire.service Concrete.primitives now)).support,
    balance out.1.state.utxo + initialSubsidy ≤ scheduledSupply⟩,
  ⟨"issuance/eventually-zero", ∀ h, 33 * halvingInterval ≤ h → subsidy h = 0⟩,
  ⟨"issuance/exact-rounded-schedule", scheduledSupply = 2099999997690000⟩,
  ⟨"issuance/every-height-prefix", ∀ h, subsidyPrefix h ≤ scheduledSupply⟩,
  ⟨"pow/positive-work", ∀ target, target < hashSpace → 0 < blockWork target⟩,
  ⟨"pow/harder-target-no-less-work", ∀ a b, a ≤ b → blockWork b ≤ blockWork a⟩,
  ⟨"pow/clamped-retarget-time", ∀ elapsed, targetTimespan / 4 ≤ clampTimespan elapsed ∧
    clampTimespan elapsed ≤ targetTimespan * 4⟩,
  ⟨"encoding/header-size", ∀ h, (Encoding.serializeHeader h).length = 80⟩,
  ⟨"encoding/actual-genesis-hash", (Encoding.headerHash genesis).val =
    0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f⟩,
  ⟨"pow/actual-genesis-validation", checkPoW powLimit genesis.bits (Encoding.headerHash genesis) = true⟩,
  ⟨"wire/every-header-roundtrip", ∀ h rest,
    Wire.header (Encoding.serializeHeader h ++ rest) = some (h, rest)⟩,
  ⟨"wire/decoded-transaction-byte-integrity", ∀ raw tx, Wire.decodeTransaction raw = some tx →
    Encoding.serializeTransaction true tx = raw⟩,
  ⟨"wire/decoded-block-byte-integrity", ∀ raw b, Wire.decodeBlock raw = some b →
    Encoding.blockBytes true b = raw⟩,
  ⟨"wire/representable-transaction-prefix-completeness", ∀ tx rest, Wire.TransactionRepresentable tx →
    Wire.transaction (Encoding.serializeTransaction true tx ++ rest) = some (tx, rest)⟩,
  ⟨"wire/representable-block-prefix-completeness", ∀ b rest, Wire.BlockRepresentable b →
    Wire.block (Encoding.blockBytes true b ++ rest) = some (b, rest)⟩,
  ⟨"wire/representable-transaction-roundtrip", ∀ tx, Wire.TransactionRepresentable tx →
    (Encoding.serializeTransaction true tx).length ≤ 4000000 →
    Wire.decodeTransaction (Encoding.serializeTransaction true tx) = some tx⟩,
  ⟨"wire/representable-block-roundtrip", ∀ b, Wire.BlockRepresentable b →
    (Encoding.blockBytes true b).length ≤ 4000000 →
    Wire.decodeBlock (Encoding.blockBytes true b) = some b⟩,
  ⟨"wire/representable-transaction-encoding-injective", ∀ a b, Wire.TransactionRepresentable a →
    Wire.TransactionRepresentable b → Encoding.serializeTransaction true a = Encoding.serializeTransaction true b → a = b⟩,
  ⟨"wire/representable-block-encoding-injective", ∀ a b, Wire.BlockRepresentable a →
    Wire.BlockRepresentable b → Encoding.blockBytes true a = Encoding.blockBytes true b → a = b⟩,
  ⟨"wire/encoded-submission-refines-structured-submission", ∀ p now blocks n,
    (∀ b ∈ blocks, Wire.BlockRepresentable b) →
    (∀ b ∈ blocks, (Encoding.blockBytes true b).length ≤ 4000000) →
    Wire.submit p now (blocks.map (Encoding.blockBytes true)) n = submit p now blocks n⟩,
  ⟨"wire/every-adaptive-client-supply-cap", ∀ p now (X : Type) (program : Protocol.Program Wire.api X),
    ∀ out ∈ (program.run (Wire.service p now)).support,
    balance out.1.state.utxo + initialSubsidy ≤ scheduledSupply⟩,
  ⟨"utxo/pruned-output-burn-accounting", ∀ id height cb outputs,
    balance (createOutputs id height cb outputs) + burnedValue outputs = (outputs.map Output.value).sum⟩,
  ⟨"utxo/no-syntactically-unspendable-created-coins", ∀ id height cb outputs x,
    x ∈ createOutputs id height cb outputs → unspendable x.2.output = false⟩,
  ⟨"utxo/removed-output-unavailable", ∀ key u c rest, unique u → takeCoin key u = some (c, rest) →
    key ∉ rest.map Prod.fst⟩,
  ⟨"utxo/transaction-conservation", ∀ identify verify height time tx u final fee,
    applyTransaction identify verify height time tx u = some (final, fee) →
    balance final + fee + burnedValue tx.outputs = balance u ∧ unique final⟩,
  ⟨"utxo/block-transaction-conservation", ∀ p s time blockHash txs u final fees, unique u →
    executeTransactions p s time blockHash txs u = some (final, fees) →
    balance final + fees + transactionBurns txs = balance u ∧ unique final⟩,
  ⟨"chain/global-supply-cap-excludes-genesis", ∀ p now blocks s, replay p now blocks = some s →
    balance s.utxo + initialSubsidy ≤ scheduledSupply⟩,
  ⟨"chain/exact-issuance-accounting", ∀ p now blocks s, replay p now blocks = some s →
    ∃ accounts, replayAccounts p now blocks = some (s, accounts) ∧
      accounts.length = blocks.length ∧
      (∀ a ∈ accounts, a.claimed ≤ a.subsidy + a.fees) ∧
      balance s.utxo + (blocks.map blockBurns).sum +
        (accounts.map BlockAccount.unclaimed).sum + initialSubsidy = subsidyPrefix s.headers.length⟩,
  ⟨"chain/accepted-block-has-valid-header", ∀ p now s next b, connect p now s b = some next →
    headerValid p now s b.header = true⟩,
  ⟨"script/instruction-count-specification", ∀ accurate script n,
    Sigops.count accurate script = n ↔ Sigops.Scan accurate 0xff script n⟩,
  ⟨"script/counting-follows-accepted-utxo-execution", ∀ p s time blockHash flags txs u final fees,
    executeTransactions p s time blockHash txs u = some (final, fees) →
    Sigops.ExecutionCost p.transactionId (p.scripts s.headers.length (medianTime s.headers) blockHash)
      s.headers.length (lockTimeCutoff s time) flags txs u final
      (Sigops.transactionsCost p.transactionId flags s.headers.length txs u)⟩,
  ⟨"chain/concrete-contextual-sigop-limit", ∀ p now s next b, connect p now s b = some next →
    Sigops.blockCost p.transactionId (Script.mainnetFlags s.headers.length (p.headerHash b.header))
      s.headers.length s.utxo b.coinbase b.transactions ≤ 80000⟩,
  ⟨"fork-choice/selected-work-monotone", ∀ p now candidate n,
    n.state.work ≤ (submit p now candidate n).1.state.work⟩,
  ⟨"fork-choice/maximum-valid-received-work", ∀ p now cs n c, c ∈ cs → ∀ s,
    replay p now c = some s → s.work ≤ (receiveAll p now cs n).state.work⟩,
  ⟨"fork-choice/delivery-order-work-agreement", ∀ p now cs ds n, cs.Perm ds →
    (receiveAll p now cs n).state.work = (receiveAll p now ds n).state.work⟩,
  ⟨"fork-choice/invalid-branches-cannot-replace", ∀ p now candidate n,
    replay p now candidate = none → submit p now candidate n = (n, .invalid)⟩,
  ⟨"dsl/every-adaptive-client-validates", ∀ p now (X : Type) (program : Protocol.Program api X) n,
    Validated p now n → ∀ out ∈ (program.eval (service p now) n).support, Validated p now out.1⟩,
  ⟨"network/every-scheduler-supply-cap", ∀ nodes p now θ σ η t,
    ∀ h ∈ ((Network.arena nodes p now).run θ σ η t).support, ∀ i,
    balance (History.current h i).state.utxo + initialSubsidy ≤ scheduledSupply⟩,
  ⟨"race/pmf-recurrence", ∀ q (hq : q ≤ 1) t z,
    MiningRace.probability q hq (t + 1) (z + 1) =
      q.toReal * MiningRace.probability q hq t z +
      (1 - q.toReal) * MiningRace.probability q hq t (z + 2)⟩,
  ⟨"race/minority-catchup-bound", ∀ q (hq : q ≤ 1), q.toReal < 1 / 2 → ∀ t z,
    MiningRace.probability q hq t z ≤ (q.toReal / (1 - q.toReal)) ^ z⟩,
  ⟨"race/finite-margin-positive-risk", ∀ q (hq : q ≤ 1), 0 < q.toReal → ∀ z,
    0 < MiningRace.probability q hq z z⟩,
  ⟨"race/infinite-endpoint-law", ∀ q (hq : q ≤ 1) z t,
    (MiningRace.infiniteRace q hq z).map (fun path => path t) = (MiningRace.run q hq t z).toMeasure⟩,
  ⟨"race/infinite-finite-hitting-agreement", ∀ q (hq : q ≤ 1) z t,
    MiningRace.infiniteRace q hq z {path | ∃ i ≤ t, path i = 0} = MiningRace.run q hq t z 0⟩,
  ⟨"race/ever-catchup-bound", ∀ q (hq : q ≤ 1), q.toReal < 1 / 2 → ∀ z,
    MiningRace.infiniteRace q hq z MiningRace.everCatchup ≤ ENNReal.ofReal ((q.toReal / (1 - q.toReal)) ^ z)⟩,
  ⟨"race/ever-catchup-lower-bound", ∀ q (hq : q ≤ 1) z,
    ENNReal.ofReal (q.toReal ^ z) ≤ MiningRace.infiniteRace q hq z MiningRace.everCatchup⟩,
  ⟨"scenario/nonempty-accepted-forks", (replay Scenarios.primitives Scenarios.now [Scenarios.blockA]).isSome = true ∧
    (replay Scenarios.primitives Scenarios.now [Scenarios.blockB, Scenarios.blockC]).isSome = true⟩,
  ⟨"boundary/valid-reorganization-removes-output", Scenarios.reorganized.chain = [Scenarios.blockB, Scenarios.blockC] ∧
    (Scenarios.digest 1, 0) ∉ Scenarios.reorganized.state.utxo.map Prod.fst ∧
    (Scenarios.digest 1, 0) ∈ Scenarios.nodeA.state.utxo.map Prod.fst⟩,
  ⟨"boundary/partition-disagreement", (Scenarios.partitioned 0).chain ≠ (Scenarios.partitioned 1).chain ∧
    Validated Scenarios.primitives Scenarios.now (Scenarios.partitioned 0) ∧
    Validated Scenarios.primitives Scenarios.now (Scenarios.partitioned 1)⟩,
  ⟨"boundary/height-is-not-work", 3 * blockWork (2 ^ 224 - 1) < 2 * blockWork (2 ^ 223 - 1)⟩,
  ⟨"validation/excess-coinbase-rejected", replay Scenarios.primitives Scenarios.now [Scenarios.overpaid] = none⟩,
  ⟨"validation/same-block-coinbase-rejected", replay Scenarios.primitives Scenarios.now
    [{Scenarios.blockA with transactions := [Scenarios.spendFirst 200]}] = none⟩,
  ⟨"validation/wrong-difficulty-rejected", replay Scenarios.primitives Scenarios.now
    [{Scenarios.blockA with header.bits := 0x1c00ffff}] = none⟩]

abbrev bundle : Bundle 2 where
  model := model
  requirements := requirements
  nonempty := by intro h; cases h
  unique_names := by decide

theorem certificate : Certificate bundle := by
  refine certify_cons ?_ ?_
  · intro nodes Seed Memory _ _
    exact Mining.experiment_invariant
  refine certify_cons ?_ ?_
  · intro nodes Seed Memory _ _
    exact Mining.experiment_growth
  refine certify_cons ?_ ?_
  · intro nodes Seed Memory _ _
    exact Mining.chainwork_lower_tail
  refine certify_cons ?_ ?_
  · intro nodes Seed Memory _ _
    exact Mining.quarter_rate
  refine certify_cons ?_ ?_
  · intro nodes Seed Memory _ _
    exact Mining.experiment_supply
  apply certify_cons Script.decodeNumber_encodeNumber
  apply certify_cons Script.encodeNumber_decodeNumber
  apply certify_cons Script.encodeNumber_minimal
  apply certify_cons Script.number_encodeNumber_iff
  apply certify_cons transaction_checked_input
  apply certify_cons Script.transaction_keyPath_authorized
  apply certify_cons Secp256k1.p_prime
  apply certify_cons Secp256k1.n_prime
  apply certify_cons Script.tapscript_signature_checked
  apply certify_cons Script.runFuel_iff
  apply certify_cons (fun _ _ _ _ _ => Script.Evaluation.stack_bound)
  apply certify_cons Script.verify_unspendable
  apply certify_cons Secp256k1.powMod_eq
  apply certify_cons Concrete.script_context
  apply certify_cons (fun now _ => Concrete.every_program_supply now)
  apply certify_cons subsidy_eventually_zero
  apply certify_cons scheduledSupply_exact
  apply certify_cons subsidyPrefix_bounded
  apply certify_cons blockWork_positive
  apply certify_cons (fun _ _ => blockWork_antitone)
  apply certify_cons clamp_bounds
  apply certify_cons Encoding.header_bytes_80
  apply certify_cons Encoding.genesis_hash
  apply certify_cons Encoding.genesis_proof_of_work
  apply certify_cons Wire.header_append
  apply certify_cons Wire.decodeTransaction_bytes
  apply certify_cons Wire.decodeBlock_bytes
  apply certify_cons Wire.transaction_append
  apply certify_cons Wire.block_append
  apply certify_cons Wire.decodeTransaction_roundtrip
  apply certify_cons Wire.decodeBlock_roundtrip
  apply certify_cons Wire.transaction_encoding_injective
  apply certify_cons Wire.block_encoding_injective
  apply certify_cons Wire.submit_encoded
  apply certify_cons (fun p now _ => Wire.every_program_supply_cap p now)
  apply certify_cons createOutputs_balance
  apply certify_cons createOutputs_spendable
  apply certify_cons takeCoin_absent
  apply certify_cons transaction_conservation
  apply certify_cons execution_conservation
  apply certify_cons replay_supply_cap
  apply certify_cons replay_exact_supply
  apply certify_cons connect_header
  apply certify_cons Sigops.count_specification
  apply certify_cons execution_sigops
  apply certify_cons connect_sigop_limit
  apply certify_cons submit_work_monotone
  apply certify_cons maximum_valid_work
  apply certify_cons delivery_order_work_agreement
  apply certify_cons invalid_cannot_replace
  apply certify_cons (fun p now _ => every_program_validated p now)
  apply certify_cons Network.all_nodes_supply_cap
  apply certify_cons MiningRace.recurrence
  apply certify_cons MiningRace.catchup_bound
  apply certify_cons MiningRace.finite_margin_risk
  apply certify_cons MiningRace.infiniteRace_marginal
  apply certify_cons MiningRace.infiniteRace_hitWithin
  apply certify_cons MiningRace.ever_catchup_bound
  apply certify_cons MiningRace.ever_catchup_lower_bound
  apply certify_cons Scenarios.nonvacuous_branches
  apply certify_cons Scenarios.valid_reorganization
  apply certify_cons Scenarios.partition_disagreement
  apply certify_cons Scenarios.height_is_not_work
  apply certify_cons Scenarios.overpaid_rejected
  apply certify_cons Scenarios.same_block_coinbase_rejected
  apply certify_cons Scenarios.wrong_difficulty_rejected
  exact certify_nil

end Dovetail.Examples.Bitcoin
