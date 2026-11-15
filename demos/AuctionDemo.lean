import Dovetail.Examples.AuctionEnvironment
import Lean.Data.Json.Basic

open Dovetail.Examples.Auction

def main (args : List String) : IO UInt32 := do
  let input := if args.isEmpty then ["3", "2", "0", "0"] else args
  if input.length != 4 then
    IO.eprintln "Usage: lake exe auction-demo [bid0 bid1 bid2 bid3]; bids must be integers 0..3."
    return 2
  let bids ← input.mapM fun word => do
    match word.toNat? with
    | none => throw (IO.userError s!"Invalid bid: {word}")
    | some value =>
      if h : value < 4 then pure (⟨value, h⟩ : Bid)
      else throw (IO.userError "This executable fixture accepts bids 0..3; the symbolic mechanism has no monetary cap.")
  let values : Player → Bid := fun i => bids[i.val]!
  let actions : Fin 3 → Player → Action := fun round i =>
    if round = 0 then .submit 0 (values i) else .silence
  let faults : Fin 3 → List Server.Interruption := fun round =>
    if round = 0 then [.prepare (true, fun _ => .submit 0 0), .crash, .delay] else []
  let commands := Server.session faults actions
  let result := Server.run Server.initial commands
  let recovered := Server.recover (Server.crash result)
  let snapshot := Server.replay recovered.durable
  let winner := chooseWinner (reports snapshot.auction)
  let wallets := (List.finRange 4).map snapshot.ledger.bidder
  let output := Lean.Json.mkObj [
    ("winner", match winner with | none => .null | some i => Lean.toJson i.val),
    ("price", Lean.toJson (price (reports snapshot.auction))),
    ("bidder_balances", Lean.toJson wallets),
    ("seller_balance", Lean.toJson snapshot.ledger.seller),
    ("clock", Lean.toJson snapshot.auction.clock),
    ("command_slots", Lean.toJson commands.length),
    ("storage", .str "modeled atomic durable log; demonstration runs in memory")]
  IO.println output.compress
  if snapshot.auction.clock != 3 || wallets.sum + snapshot.ledger.seller != 12 then return 1
  return 0
