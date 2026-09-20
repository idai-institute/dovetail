import Dovetail.Examples.AuctionIncentives
import Dovetail.Protocol.ProcessGame

noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical

def bidderProcess (i : Player) :
    Protocol.Process (arena.PrivateType i) (arena.View i) (arena.Action i) Unit where
  initial _ := PMF.pure ()
  resume value _ := .observe fun reply =>
    if reply.1 = 0 then .emit (.submit 0 value) () else .wait ()

def processActivation : arena.Activation := ⟨fun _ _ => true, fun _ => .silence⟩

theorem bidder_uses_own_information (i : Player) (value : Bid) (observation : arena.View i) :
    (Protocol.Process.compile (A := arena) (i := i) Action.silence (bidderProcess i)).move value observation () =
      (honest i value observation).map (fun a => (a, ())) := by
  simp only [bidderProcess, Protocol.Process.compile, Protocol.Local.eval]
  split <;> simp_all [Protocol.Local.eval, honest, PMF.pure_map]

/-- The actual independently authored bidder programs execute the recommended
auction, with their private memories retained by the process interpreter. -/
theorem honest_process_execution (values : arena.Types) :
    Protocol.Processes.run arena values bidderProcess service processActivation 3 =
      PMF.pure (planHistory (recommendations values) 3, fun _ => ()) := by
  simp [Protocol.Processes.run, Protocol.Processes.next, bidderProcess, Protocol.Local.eval,
    processActivation, arena, service, independent_pure, PMF.pure_bind, PMF.pure_map,
    view, released, transition, initial, planHistory, runPlans, recommendations, honestPlan,
    History.current, History.advance, History.start, admit]

/-- Every source-level pooled attack is covered, with no bound on private memory. -/
theorem process_incentive (values : arena.Types) (i : Player) (Memory : Type)
    (code : Protocol.CoalitionProcess.Code arena ({i} : Set Player) Memory) :
    arena.coalitionPayoff values honest service
      (Protocol.CoalitionProcess.compile arena (fun _ => .silence) code)
      (fun _ => true) (fun _ => .silence) 3 (fun h => utility values h i)
      (Probability.bounded_summable _ _ 3 (fun w => utility_bounded values w.1 i)) ≤
        truthfulUtility values i :=
  arbitrary_memory_incentive values i Memory _
end Dovetail.Examples.Auction
