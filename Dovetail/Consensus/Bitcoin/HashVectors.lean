import Dovetail.Consensus.Bitcoin.Encoding

/-! Kernel-checked computation on standard and Bitcoin genesis vectors.
Finite vectors do not establish full FIPS or serialization refinement. -/
namespace Dovetail.Consensus.Bitcoin.Encoding
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem sha256_empty : sha256 [] =
    [227,176,196,66,152,252,28,20,154,251,244,200,153,111,185,36,
     39,174,65,228,100,155,147,76,164,149,153,27,120,82,184,85] := by decide

theorem genesis_hash : (headerHash genesis).val =
    0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f := by decide

theorem genesis_proof_of_work : checkPoW powLimit genesis.bits (headerHash genesis) = true := by
  have hv : headerHash genesis =
      ⟨0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f, by decide⟩ :=
    Fin.ext genesis_hash
  rw [hv]
  decide

end Dovetail.Consensus.Bitcoin.Encoding
