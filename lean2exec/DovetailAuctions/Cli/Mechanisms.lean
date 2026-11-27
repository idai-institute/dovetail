import DovetailAuctions.Cli.Common

/-! # The ten mechanisms: descriptions, input parsing and result formatting

Not proved. Each `run…` function validates its inputs against the proved domain,
calls exactly one `DovetailAuctions.Core` entry point, and formats what it returns.
It never computes a mechanism result itself. -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)
open DovetailAuctions.Core

/-! ## Sealed-bid auction on the crash-recovering server -/

section Sealed
open Dovetail.Examples.Auction

instance : Inhabited Action := ⟨.silence⟩

def parseAction (j : Json) (what : String) : Parse Action :=
  match j with
  | .null => pure .silence
  | .num _ => do pure (.submit 0 (← finUpTo 3 j what))
  | .str s =>
    match (s.splitOn " ").filter (· ≠ "") with
    | ["submit", r, b] => do
      let r ← index 2 (← natOfStr r s!"{what} (request id)") s!"{what} (request id)"
      let b ← finUpTo 3 (← natOfStr b s!"{what} (bid)") s!"{what} (bid)"
      pure (.submit r b)
    | ["abstain"] => pure .abstain
    | ["abort"] => pure .abort
    | ["malformed"] => pure .malformed
    | ["silence"] => pure .silence
    | _ => throw s!"{what}: unknown action '{s}' (use \"submit R B\", \"abstain\", \"abort\", \"malformed\" or \"silence\")"
  | _ => throw s!"{what}: expected an action, got {j.compress}"

def parseFault (j : Json) (what : String) : Parse Server.Interruption :=
  match j with
  | .str "crash" => pure .crash
  | .str "recover" => pure .recover
  | .str "delay" => pure .delay
  | .str s => throw s!"{what}: unknown fault '{s}' (use crash, recover, delay or a prepare object)"
  | _ => do
    let o ← objInputs j what
    o.only ["prepare"]
    let p ← objInputs (← required o "prepare") s!"{what}.prepare"
    p.only ["service", "actions"]
    let service ← match p.get? "service" with
      | some b => getBool b s!"{what}.prepare.service"
      | none => pure true
    let actions ← vector 4 (← required p "actions") s!"{what}.prepare.actions" parseAction
    pure (.prepare (service, actions))

def parseFaults (j : Option Json) (what : String) : Parse (List Server.Interruption) :=
  match j with
  | none => pure []
  | some j => do
    let a ← getArr j what
    let fs ← a.mapIdxM fun i f => parseFault f s!"{what}[{i}]"
    pure fs.toList

/-- Faults and actions for the three rounds. -/
abbrev SealedSchedule := (Fin 3 → List Server.Interruption) × (Fin 3 → Player → Action)

def sealedSchedule (ins : Inputs) : Parse SealedSchedule := do
  match ins.get? "rounds" with
  | some rounds =>
    if (ins.get? "bids").isSome || (ins.get? "faults").isSome then
      throw "give either 'rounds', or 'bids' with optional 'faults', not both"
    let rs ← getArr rounds "rounds"
    unless rs.size ≤ 3 do throw s!"rounds: at most 3 rounds, got {rs.size}"
    let parsed ← rs.mapIdxM fun k r => do
      let o ← objInputs r s!"rounds[{k}]"
      o.only ["actions", "faults"]
      let acts ← match o.get? "actions" with
        | some a => vector 4 a s!"rounds[{k}].actions" parseAction
        | none => pure fun _ => Action.silence
      let fs ← parseFaults (o.get? "faults") s!"rounds[{k}].faults"
      pure (fs, acts)
    let at3 (k : Fin 3) : List Server.Interruption × (Player → Action) :=
      parsed[k.val]?.getD ([], fun _ => .silence)
    pure (fun k => (at3 k).1, fun k => (at3 k).2)
  | none =>
    let bids ← vector 4 (← required ins "bids") "bids" (label := fun i => s!"bid of bidder {i}") fun j w =>
      match j with
      | .null => pure Action.abstain
      | _ => do pure (Action.submit 0 (← finUpTo 3 j w))
    let fs ← parseFaults (ins.get? "faults") "faults"
    pure (fun k => if k = 0 then fs else [], fun k => if k = 0 then bids else fun _ => .silence)

def runSealed (ins : Inputs) : Parse Report := do
  ins.only ["bids", "faults", "rounds"]
  let (faults, actions) ← sealedSchedule ins
  let r := sealedRun faults actions
  let admitted := listOf (sealedReports r)
  let balances := listOf r.snapshot.ledger.bidder
  let seller := r.snapshot.ledger.seller
  let total := seller + balances.sum
  let clock := r.snapshot.auction.clock
  pure {
    lines := [
      s!"Admitted bids (rebuilt from the durable log after a crash and recovery): {showList (admitted.map showBid)}",
      (match sealedWinner r with
       | some i => s!"Winner: bidder {i.val} · price {sealedPrice r} (second-highest bid)"
       | none => "No sale: no bid was admitted"),
      s!"Balances: bidders {showList balances} · seller {seller} (total {total})",
      s!"Server: {r.commands.length} command slots executed · clock {clock}" ]
    json := [
      ("admitted_bids", toJson (admitted.map (·.map (·.val)))),
      ("winner", optionToJson (fun i => toJson i.val) (sealedWinner r)),
      ("price", toJson (sealedPrice r)),
      ("bidder_balances", toJson balances), ("seller_balance", toJson seller),
      ("clock", toJson clock), ("command_slots", toJson r.commands.length)]
    consistent := total == 12 && clock == 3
    check := "ledger total is 12 and the auction is settled (clock 3)" }

end Sealed

/-! ## Fixed-size mechanisms -/

def runVickrey (ins : Inputs) : Parse Report := do
  ins.only ["bids"]
  let bids ← vector 4 (← required ins "bids") "bids" (finUpTo 3) (label := fun i => s!"bid of bidder {i}")
  let (winner, price) := vickrey bids
  pure {
    lines := [s!"Bids: {showList (listOf bids)}",
              s!"Winner: bidder {winner.val} · price {price} (critical price)"]
    json := [("bids", toJson ((listOf bids).map (·.val))), ("winner", toJson winner.val),
             ("price", toJson price)]
    consistent := decide (price ≤ 3)
    check := "price is a valid bid" }

section Procurement
open Dovetail.Examples.UseCases.Procurement

def runProcurement (ins : Inputs) : Parse Report := do
  ins.only ["costs"]
  let costs ← vector 3 (← required ins "costs") "costs" (optFinUpTo 4) (label := fun i => s!"cost of supplier {i}")
  let out := procurement costs
  let suppliers := listOf (supplier out)
  let total := buyer out + suppliers.sum
  pure {
    lines := [s!"Reported costs: {showList ((listOf costs).map showBid)}",
              (match out.1 with
               | some i => s!"Winner: supplier {i.val} · paid {out.2.val} (critical threshold)"
               | none => "No contract: no supplier reported a cost"),
              s!"Balances: buyer {buyer out} · suppliers {showList suppliers} (total {total})"]
    json := [("costs", toJson ((listOf costs).map (·.map (·.val)))),
             ("winner", optionToJson (fun i => toJson i.val) out.1),
             ("payment", toJson out.2.val), ("buyer_balance", toJson (buyer out)),
             ("supplier_balances", toJson suppliers)]
    consistent := total == 4
    check := "buyer and suppliers hold 4 in total" }

end Procurement

section Sponsored
open Dovetail.Examples.UseCases.SponsoredSearch

def slotName : Nat → String
  | 2 => "top slot (2 clicks)"
  | 1 => "second slot (1 click)"
  | _ => "no slot"

def runSponsored (ins : Inputs) : Parse Report := do
  ins.only ["values", "compare-gsp"]
  let values ← vector 3 (← required ins "values") "values" (optFinUpTo 4) (label := fun i => s!"value of advertiser {i}")
  let compare ← match ins.get? "compare-gsp" with
    | some b => getBool b "compare-gsp"
    | none => pure false
  let out := sponsored values
  let clicks := listOf (fun i => (out.1 i).val)
  let charges := listOf (fun i => (out.2 i).val)
  let wallets := listOf (wallet out)
  let total := wallets.sum + platform out
  let gsp := listOf (sponsoredGsp values)
  let perBidder := (List.finRange 3).map fun i =>
    s!"  advertiser {i.val}: {slotName (out.1 i).val} · pays {(out.2 i).val} · wallet {wallet out i}"
  pure {
    lines := [s!"Values per click: {showList ((listOf values).map showBid)}"] ++ perBidder ++
      [s!"Platform revenue {platform out} (total {total})"] ++
      (if compare then [s!"For comparison, generalized second price would charge: {showList gsp} (not truthful; see the stated limit)"] else [])
    json := [("values", toJson ((listOf values).map (·.map (·.val)))), ("clicks", toJson clicks),
             ("charges", toJson charges), ("wallets", toJson wallets),
             ("platform", toJson (platform out))] ++
      (if compare then [("gsp_charges", toJson gsp)] else [])
    consistent := total == 24
    check := "wallets and platform hold 24 in total" }

end Sponsored

section Bandwidth
open Dovetail.Examples.UseCases.BandwidthMarket

def runBandwidth (ins : Inputs) : Parse Report := do
  ins.only ["bids"]
  let bids ← vector 2 (← required ins "bids") "bids" (optFinUpTo 2) (label := fun i => s!"bid of client {i}")
  let out := bandwidth bids
  let wallets := listOf (wallet out)
  let total := wallets.sum + demand out
  let perClient := (List.finRange 2).map fun i =>
    s!"  client {i.val}: pays {(out i).val} · share {share out i} · utility {payoff out i} · wallet {wallet out i}"
  pure {
    lines := [s!"Bids: {showList ((listOf bids).map showBid)} (an abstention counts as 0)"] ++ perClient ++
      [s!"Revenue {demand out} (total {total})"]
    json := [("bids", toJson ((listOf bids).map (·.map (·.val)))),
             ("payments", toJson (listOf (fun i => (out i).val))),
             ("shares", toJson (listOf (fun i => ratToJson (share out i)))),
             ("utilities", toJson (listOf (fun i => ratToJson (payoff out i)))),
             ("wallets", toJson wallets), ("revenue", toJson (demand out))]
    consistent := total == 4
    check := "wallets and revenue hold 4 in total" }

end Bandwidth

section PublicProject
open Dovetail.Examples.UseCases.PublicProject

def runPublicProject (ins : Inputs) : Parse Report := do
  ins.only ["values"]
  let values ← vector 3 (← required ins "values") "values" (optFinUpTo 4) (label := fun i => s!"value of resident {i}")
  let out := publicProject values
  let charges := listOf (fun i => (out.2 i).val)
  let res := listOf (residents out)
  let total := res.sum + sponsor out + operator out
  pure {
    lines := [s!"Reported values: {showList ((listOf values).map showBid)}",
              (if out.1 then "Decision: build (cost 4)" else "Decision: do not build"),
              s!"Charges (Clarke pivot): {showList charges} · sponsor subsidy {subsidy out}",
              s!"Balances: residents {showList res} · sponsor {sponsor out} · operator {operator out} (total {total})"]
    json := [("values", toJson ((listOf values).map (·.map (·.val)))), ("build", toJson out.1),
             ("charges", toJson charges), ("subsidy", toJson (subsidy out)),
             ("resident_balances", toJson res), ("sponsor_balance", toJson (sponsor out)),
             ("operator_balance", toJson (operator out))]
    consistent := total == 16
    check := "residents, sponsor and operator hold 16 in total" }

end PublicProject

section Bilateral
open Dovetail.Examples.UseCases.BilateralTrade

def runBilateral (ins : Inputs) : Parse Report := do
  ins.only ["buyer", "seller"]
  let b ← optFinUpTo 4 (← required ins "buyer") "buyer"
  let s ← optFinUpTo 4 (← required ins "seller") "seller"
  let t := bilateral ![b, s]
  pure {
    lines := [s!"Buyer value {showBid b} · seller value {showBid s} · price 2",
              (if t then "Trade at price 2" else "No trade"),
              s!"Buyer: money {buyerMoney t}, items {buyerItem t} · seller: money {sellerMoney t}, items {sellerItem t}"]
    json := [("buyer", optionToJson (fun v => toJson v.val) b),
             ("seller", optionToJson (fun v => toJson v.val) s), ("trade", toJson t),
             ("buyer_money", toJson (buyerMoney t)), ("buyer_items", toJson (buyerItem t)),
             ("seller_money", toJson (sellerMoney t)), ("seller_items", toJson (sellerItem t))]
    consistent := buyerMoney t + sellerMoney t == 4 && buyerItem t + sellerItem t == 1
    check := "money 4 and one item in total" }

end Bilateral

section PostedPrice
open Dovetail.Examples.PostedPrice

def runPostedPrice (ins : Inputs) : Parse Report := do
  ins.only ["value", "cost"]
  let v ← finUpTo 4 (← required ins "value") "value"
  let c ← finUpTo 4 (← required ins "cost") "cost"
  let choices := postedPrice v c
  let trade := choices 0 && choices 1
  pure {
    lines := [s!"Buyer value {v.val} · seller cost {c.val} · posted price 2",
              s!"Recommended: buyer {if choices 0 then "accepts" else "rejects"} · seller {if choices 1 then "accepts" else "rejects"}",
              (if trade then "Trade at price 2" else "No trade"),
              s!"Utilities: buyer {utility v c choices 0} · seller {utility v c choices 1}"]
    json := [("value", toJson v.val), ("cost", toJson c.val),
             ("buyer_accepts", toJson (choices 0)), ("seller_accepts", toJson (choices 1)),
             ("trade", toJson trade),
             ("utilities", toJson [ratToJson (utility v c choices 0), ratToJson (utility v c choices 1)])]
    consistent := decide ((0 : ℚ) ≤ utility v c choices 0) && decide ((0 : ℚ) ≤ utility v c choices 1)
    check := "both utilities are nonnegative" }

end PostedPrice

/-! ## Combinatorial VCG -/

section Combinatorial
open Dovetail.Mechanisms.Combinatorial

/-- The run-time cap on the number of assignments examined. A resource limit, not a
proof limit (plan section 3). -/
def assignmentCap : Nat := 50000

def itemSet (m : Nat) (j : Json) (what : String) : Parse (Finset (Fin m)) := do
  let a ← getArr j what
  let items ← a.mapIdxM fun i x => index m x s!"{what}[{i}]"
  pure items.toList.toFinset

/-- One bidder's bid: `null` (abstain), `{"wants": [items], "value": v}` (value v for
any bundle containing those items) or `{"bundles": [{"items": [...], "value": v}, ...]}`
(exact bundles; unlisted bundles are worth 0). -/
def parseBundleBid (m bound : Nat) (j : Json) (what : String) : Parse (Option (Bid m bound)) := do
  match j with
  | .null => pure none
  | .obj _ =>
    let o ← objInputs j what
    match o.get? "wants", o.get? "bundles" with
    | some w, none => do
      o.only ["wants", "value"]
      let wanted ← itemSet m w s!"{what}.wants"
      let v ← finUpTo bound (← required o "value") s!"{what}.value"
      pure (some fun received => if wanted ⊆ received then v else 0)
    | none, some bs => do
      o.only ["bundles"]
      let entries ← (← getArr bs s!"{what}.bundles").mapIdxM fun i e => do
        let eo ← objInputs e s!"{what}.bundles[{i}]"
        eo.only ["items", "value"]
        let items ← itemSet m (← required eo "items") s!"{what}.bundles[{i}].items"
        let v ← finUpTo bound (← required eo "value") s!"{what}.bundles[{i}].value"
        pure (items, v)
      let sets := entries.toList.map (·.1)
      unless sets.length == sets.eraseDups.length do
        throw s!"{what}.bundles: a bundle is listed twice"
      pure (some fun received => ((entries.find? (fun e => decide (e.1 = received))).map (·.2)).getD 0)
    | _, _ => throw s!"{what}: give either 'wants' and 'value', or 'bundles'"
  | _ => throw s!"{what}: expected null or an object, got {j.compress}"

def showAssignment {n m : Nat} (a : Assignment n m) : List String :=
  (List.finRange m).map fun item => match a item with
    | none => s!"item {item.val}: unassigned"
    | some i => s!"item {item.val}: bidder {i.val}"

def combinatorialReport {n m bound : Nat} (allowedList : Option (List (Assignment n m)))
    (r : Submitted n m bound) : Report :=
  let out := combinatorial allowedList r
  let payments := listOf out.payments
  let bundles := (List.finRange n).map fun i =>
    ((bundle out.assignment i).sort (· ≤ ·)).map (·.val)
  { lines := [s!"{plural n "bidder"} · {plural m "item"} · values 0 to {bound} · " ++
                (if allowedList.isSome then "allowed assignments: given list (plus the empty one)"
                 else "all assignments allowed")] ++
      (showAssignment out.assignment).map ("  " ++ ·) ++
      ((List.finRange n).map fun i =>
        s!"  bidder {i.val}: receives {showItems bundles[i.val]!} · pays {out.payments i}") ++
      [s!"Reported welfare: {combinatorialWelfare r out.assignment}"]
    json := [("bidders", toJson n), ("items", toJson m), ("bound", toJson bound),
             ("assignment", toJson ((List.finRange m).map fun j => (out.assignment j).map (·.val))),
             ("bundles", toJson bundles), ("payments", toJson (payments.map ratToJson)),
             ("welfare", ratToJson (combinatorialWelfare r out.assignment))]
    consistent := allowed allowedList out.assignment
    check := "the chosen assignment is allowed" }

def runCombinatorial (ins : Inputs) : Parse Report := do
  ins.only ["preset", "bidders", "items", "bound", "bids", "allowed"]
  if let some p := ins.get? "preset" then
    let name ← getStr p "preset"
    unless name == "scenario" do throw s!"preset: unknown preset '{name}' (available: scenario)"
    unless ins.length == 1 do throw "preset: give no other inputs with a preset"
    return combinatorialReport none Dovetail.Mechanisms.Combinatorial.Scenarios.reports
  let n ← getNat (← required ins "bidders") "bidders"
  let m ← getNat (← required ins "items") "items"
  let bound ← getNat (← required ins "bound") "bound"
  unless (n + 1) ^ m ≤ assignmentCap do
    throw s!"{n} bidders and {m} items give {(n + 1) ^ m} possible assignments; this program examines at most {assignmentCap} (a run-time limit, not a proof limit)"
  let bids ← vector n (← required ins "bids") "bids" (parseBundleBid m bound) (label := fun i => s!"bid of bidder {i}")
  let allowedList ← match ins.get? "allowed" with
    | none | some .null => pure none
    | some l => do
      let rows ← getArr l "allowed"
      let parsed ← rows.mapIdxM fun k row => do
        let f ← vector m row s!"allowed[{k}]" fun x w =>
          match x with
          | .null => pure none
          | _ => some <$> index n x w
        pure (f : Assignment n m)
      pure (some parsed.toList)
  pure (combinatorialReport allowedList (bids : Submitted n m bound))

end Combinatorial

/-! ## Cost sharing -/

section CostSharing
open Dovetail.Mechanisms.CostSharing

def costSharingReport {n m bound : Nat} (D : Resources n m) (r : Submitted n bound) : Report :=
  let out := costSharing D r
  let served := (out.served.sort (· ≤ ·)).map (·.val)
  let paid := (List.finRange n).foldl (fun acc i => acc + out.payments i) (0 : ℚ)
  { lines := [s!"{plural n "participant"} · {plural m "resource"} · bids 0 to {bound}",
              s!"Bids: {showList ((listOf r).map showBid)}",
              s!"Served: {if served.isEmpty then "nobody" else showList served}",
              s!"Payments: {showList (listOf out.payments)} · cost of the used resources {out.totalCost}"]
    json := [("participants", toJson n), ("resources", toJson m), ("bound", toJson bound),
             ("bids", toJson ((listOf r).map (·.map (·.val)))), ("served", toJson served),
             ("payments", toJson ((listOf out.payments).map ratToJson)),
             ("total_cost", ratToJson out.totalCost)]
    consistent := paid == out.totalCost
    check := "payments add up to the cost of the used resources" }

def maxParticipants : Nat := 200
def maxResources : Nat := 200

def bidsOr {n : Nat} (bound : Nat) (ins : Inputs) (default : Submitted n bound) :
    Parse (Submitted n bound) :=
  match ins.get? "bids" with
  | none => pure default
  | some j => vector n j "bids" (optFinUpTo bound) (label := fun i => s!"bid of participant {i}")

def runCostSharing (ins : Inputs) : Parse Report := do
  ins.only ["preset", "participants", "resources", "needs", "costs", "bound", "bids"]
  if let some p := ins.get? "preset" then
    let name ← getStr p "preset"
    ins.only ["preset", "bids"]
    match name with
    | "infrastructure" =>
      let r ← bidsOr 10 ins Dovetail.Mechanisms.CostSharing.Scenarios.reports
      return costSharingReport Dovetail.Mechanisms.CostSharing.Scenarios.infrastructure r
    | "subscription" =>
      let r ← bidsOr 10 ins (fun i => some (![6, 2, 0] i))
      return costSharingReport Dovetail.Mechanisms.CostSharing.Scenarios.subscription r
    | _ => throw s!"preset: unknown preset '{name}' (available: infrastructure, subscription)"
  let n ← getNat (← required ins "participants") "participants"
  let m ← getNat (← required ins "resources") "resources"
  unless n ≤ maxParticipants && m ≤ maxResources do
    throw s!"at most {maxParticipants} participants and {maxResources} resources (a run-time limit, not a proof limit)"
  let bound ← getNat (← required ins "bound") "bound"
  let needs ← vector n (← required ins "needs") "needs" (label := fun i => s!"needs of participant {i}") fun j w => itemSet m j w
  let costs ← vector m (← required ins "costs") "costs" (label := fun i => s!"cost of resource {i}") fun j w => getNat j w
  let r ← vector n (← required ins "bids") "bids" (optFinUpTo bound) (label := fun i => s!"bid of participant {i}")
  pure (costSharingReport (resourcesOfNat (fun i res => decide (res ∈ needs i)) costs) r)

end CostSharing

/-! ## Descriptions -/

/-- What `list`, `info` and the user guide say about a mechanism. -/
structure Description where
  title : String
  summary : String
  rules : List String
  inputs : List String
  exampleCommand : String
  run : Inputs → Parse Report

def describe : MechanismId → Description
  | .sealed => {
      title := "Sealed-bid second-price auction (4 bidders, bids 0–3, crash-recovering server)"
      summary := "second-price auction run on a durable server with faults, crash and recovery"
      rules := [
        "Four bidders, each starting with 3. The item goes to the highest admitted bid (ties: lowest bidder number) at the second-highest bid.",
        "The server runs three rounds. Bids are admitted in rounds 1 and 2; round 3 closes and settles the auction.",
        "Faults (aborted prepare, crash, recover, delay) can be injected in any round. At the end the server crashes, recovers, and the result is rebuilt from its durable log.",
        "This demonstration runs in one process: you (the host) see all bids." ]
      inputs := [
        "--bids B0,B1,B2,B3   bids 0–3; '-' abstains. All bidders act in round 1.",
        "--faults F,...       faults in round 1: crash, recover, delay",
        "--input FILE         full form: {\"rounds\": [{\"actions\": [A0,A1,A2,A3], \"faults\": [...]}, ...]} with up to 3 rounds;",
        "                     an action is \"submit R B\" (request id 0–1, bid 0–3), \"abstain\", \"abort\", \"malformed\", \"silence\"",
        "                     or null (silence); a fault is \"crash\", \"recover\", \"delay\" or {\"prepare\": {\"service\": true, \"actions\": [...]}}" ]
      exampleCommand := "dovetail-auctions run sealed --bids 3,2,0,0 --faults crash,delay"
      run := runSealed }
  | .vickrey => {
      title := "Vickrey auction (4 bidders, bids 0–3)"
      summary := "single-item auction at the critical price"
      rules := ["Four bidders. The highest bid wins (ties: lowest bidder number) and pays the critical price: the lowest bid that would still have won."]
      inputs := ["--bids B0,B1,B2,B3   bids 0–3 (every bidder bids)"]
      exampleCommand := "dovetail-auctions run vickrey --bids 3,2,0,0"
      run := runVickrey }
  | .procurement => {
      title := "Procurement reverse auction (3 suppliers, costs 0–4, buyer's maximum price 4)"
      summary := "reverse second-price auction: the cheapest supplier wins"
      rules := ["Three suppliers report costs. The lowest cost wins (ties: lowest supplier number) and is paid the lowest competing cost, or the buyer's maximum price 4 if there is no competitor. The buyer starts with 4."]
      inputs := ["--costs C0,C1,C2   costs 0–4; '-' abstains"]
      exampleCommand := "dovetail-auctions run procurement --costs 2,1,-"
      run := runProcurement }
  | .sponsored => {
      title := "Sponsored search (3 advertisers, 2 slots, VCG payments)"
      summary := "ad-slot auction: top slot 2 clicks, second slot 1 click"
      rules := [
        "Three advertisers report a value per click. The top slot gives 2 clicks, the second 1 click. Higher values get better slots (ties: lowest number).",
        "Payments are VCG: the value the others lose. Each advertiser starts with a budget of 8.",
        "With --compare-gsp the generalized second-price charges for the same bids are also shown, for comparison only." ]
      inputs := ["--values V0,V1,V2   values per click 0–4; '-' abstains (counts as 0)",
                 "--compare-gsp       also show generalized second-price charges"]
      exampleCommand := "dovetail-auctions run sponsored --values 4,3,1 --compare-gsp"
      run := runSponsored }
  | .combinatorial => {
      title := "Combinatorial VCG auction (any number of bidders and items)"
      summary := "bundle auction with Clarke-pivot payments, any size"
      rules := [
        "Bidders report a value for each bundle of items. The program chooses the allowed assignment of items with the highest total reported value (ties: first found) and charges Clarke-pivot payments.",
        "Values are whole numbers from 0 to the bound; each bidder's deposit is the bound.",
        "Size limit: (bidders + 1)^items must be at most 50000 (run time, not a proof limit)." ]
      inputs := [
        "--preset scenario    the library's example: 3 bidders, 2 items (a CPU/GPU job and two single jobs)",
        "--input FILE         {\"bidders\": n, \"items\": m, \"bound\": B, \"bids\": [...], \"allowed\": [...]}",
        "                     a bid is null (abstain), {\"wants\": [items], \"value\": v} or",
        "                     {\"bundles\": [{\"items\": [...], \"value\": v}, ...]} (unlisted bundles are worth 0);",
        "                     \"allowed\" (optional) lists assignments, each a list over items of a bidder number or null" ]
      exampleCommand := "dovetail-auctions run combinatorial --preset scenario"
      run := runCombinatorial }
  | .costSharing => {
      title := "Moulin cost sharing over shared resources (any number of participants and resources)"
      summary := "who is served and how the cost of shared resources is split"
      rules := [
        "Each participant needs some resources; each resource has a cost, shared equally by the served participants who need it.",
        "Participants bid what service is worth to them. The program repeatedly removes participants whose share exceeds their bid; the rest are served and pay their shares. Abstaining participants are never served." ]
      inputs := [
        "--preset NAME        infrastructure (4 participants, 2 resources) or subscription (3 participants, 1 resource)",
        "--bids B0,B1,...     bids 0 to the bound; '-' abstains (optional with a preset)",
        "--participants N --resources M --bound B --costs C0,...,C(M-1)",
        "--needs \"R+R;R;...\" resources needed by each participant, ';' between participants, '+' within",
        "--input FILE         the same keys as JSON; needs is a list of lists" ]
      exampleCommand := "dovetail-auctions run cost-sharing --preset infrastructure"
      run := runCostSharing }
  | .bandwidth => {
      title := "Bandwidth market (2 clients, one unit, proportional shares)"
      summary := "proportional-share market for one bandwidth unit"
      rules := ["Two clients bid 0–2 and receive bandwidth in proportion to their bids, paying their bids. A full unit is worth 3 to each client; each starts with 2. The recommended bid is 1."]
      inputs := ["--bids B0,B1   bids 0–2; '-' abstains (counts as 0)"]
      exampleCommand := "dovetail-auctions run bandwidth --bids 1,1"
      run := runBandwidth }
  | .publicProject => {
      title := "Public project (3 residents, cost 4, Clarke-pivot funding)"
      summary := "decide whether to build a shared project and who pays"
      rules := ["Three residents report what the project is worth to them. It is built when the reported values total at least its cost 4. Each resident pays the Clarke-pivot charge; a sponsor covers the rest."]
      inputs := ["--values V0,V1,V2   values 0–4; '-' abstains (counts as 0)"]
      exampleCommand := "dovetail-auctions run public-project --values 3,2,1"
      run := runPublicProject }
  | .bilateral => {
      title := "Bilateral trade at a fixed price of 2"
      summary := "one buyer, one seller, fixed price"
      rules := ["A buyer and a seller report values 0–4. They trade at price 2 exactly when the buyer reports at least 2 and the seller at most 2. The buyer starts with 4, the seller with the item."]
      inputs := ["--buyer V --seller V   values 0–4; '-' abstains"]
      exampleCommand := "dovetail-auctions run bilateral --buyer 3 --seller 1"
      run := runBilateral }
  | .postedPrice => {
      title := "Posted-price exchange at a price of 2"
      summary := "accept or reject a posted price"
      rules := ["The price is posted at 2. The buyer (value 0–4) and the seller (cost 0–4) each accept or reject; trade happens if both accept. The program shows the recommended choices: accept exactly when it is profitable."]
      inputs := ["--value V --cost C   buyer value and seller cost, 0–4"]
      exampleCommand := "dovetail-auctions run posted-price --value 3 --cost 1"
      run := runPostedPrice }

end DovetailAuctions.Cli
