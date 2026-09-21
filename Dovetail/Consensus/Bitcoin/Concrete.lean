import Dovetail.Consensus.Bitcoin.ScriptSemantics
import Dovetail.Consensus.Bitcoin.Wire

/-! The concrete Bitcoin evaluator: hashing, wire formats, resource accounting
and Script/signature checking are executable definitions. Historical validation
and external algorithm correspondence remain documented proof obligations. -/
namespace Dovetail.Consensus.Bitcoin.Concrete

def primitives : Primitives := Encoding.realize fun height _ blockHash utxo =>
  Script.checker {toFlags := Script.mainnetFlags height blockHash} utxo

def submitBytes (now : ℕ) (candidate : List Bytes) (node : Node) : Node × Admission :=
  Wire.submit primitives now candidate node

theorem replay_supply (now : ℕ) (blocks : List Block) (s : ChainState)
    (h : replay primitives now blocks = some s) :
    balance s.utxo + initialSubsidy ≤ scheduledSupply := replay_supply_cap primitives now blocks s h

theorem every_program_supply (now : ℕ) {X : Type} (program : Protocol.Program Wire.api X) :
    ∀ out ∈ (program.run (Wire.service primitives now)).support,
      balance out.1.state.utxo + initialSubsidy ≤ scheduledSupply :=
  Wire.every_program_supply_cap primitives now program

theorem script_context (height time : ℕ) (blockHash : Digest) (utxo : UTXO) :
    primitives.scripts height time blockHash utxo =
      Script.checker {toFlags := Script.mainnetFlags height blockHash} utxo := rfl

end Dovetail.Consensus.Bitcoin.Concrete
