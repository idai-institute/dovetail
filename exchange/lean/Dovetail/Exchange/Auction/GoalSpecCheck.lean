import Dovetail.Exchange.Auction.GoalSpec
import Dovetail.Exchange.Auction.Goals

/-! Round 3 calibration (hidden from X8 authors): the X8 request is satisfiable. `Goals.lossFeeCode` (VCG with a
bonus of 5 when the client wins nothing) is certified against `GoalSpec.requestG`, via the auction kit. -/
namespace Dovetail.Exchange.Auction.GoalSpecCheck
open Dovetail.Protocol Dovetail.Verification Dovetail.Exchange.Auction

theorem nearEfficient_iff (d : ℚ) (code : Code) : GoalSpec.NearEfficient d code ↔ Goals.NearEfficient d code :=
  Iff.rfl

theorem lossFeeCode_certificate :
    Certificate ((GoalSpec.requestG ["auction/truthful", "auction/individually-rational",
      "auction-g/near-efficient-5"] (by decide)).bundle (model Goals.lossFeeCode)) := by
  refine GoalSpec.certificate_ofG _ _ Goals.lossFeeCode ?_
  intro n hn
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact (GoalSpec.holdsNameG_name (.orig .truthful) _).mpr
      (GrovesKit.truthful menu Goals.lossFee (fun _ _ => rfl))
  · exact (GoalSpec.holdsNameG_name (.orig .individuallyRational) _).mpr
      (GrovesKit.individually_rational menu Goals.lossFee)
  · exact (GoalSpec.holdsNameG_name .nearEfficient _).mpr
      (Goals.near_efficient Goals.lossFee 0 5 Goals.lossFee_band (by norm_num [Goals.delta]))

end Dovetail.Exchange.Auction.GoalSpecCheck
