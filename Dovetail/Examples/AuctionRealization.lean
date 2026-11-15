import Dovetail.Examples.AuctionServer
import Dovetail.Examples.AuctionDisclosure
import Dovetail.Protocol.Realization
import Dovetail.Examples.AuctionProcesses

noncomputable section
namespace Dovetail.Examples.Auction.Server

abbrev realization : Protocol.Realization Auction.arena where
  State := State
  project := project
  initial _ := PMF.pure initial
  step s enabled actions := PMF.pure (execute s (enabled, actions), [])
  initial_eq _ := by simp [PMF.pure_map, Auction.arena]; rfl
  step_eq s enabled actions := by simp [PMF.pure_map, Auction.arena, execute_projects]

abbrev operationalArena := realization.arena

/-- Participant and adversary observations are preserved by actual server execution.
This theorem includes every pooled arbitrary-memory attack and every finite horizon. -/
theorem adversarial_execution {C : Set Player} {Memory : Type} (values : Auction.arena.Types)
    (attack : operationalArena.CoalitionPolicy C Memory) (time : ℕ) :
    (operationalArena.runCoalition values honest Auction.service attack (fun _ => true)
      (fun _ => .silence) time).map realization.world =
      Auction.arena.runCoalition values honest Auction.service (realization.policy attack)
        (fun _ => true) (fun _ => .silence) time :=
  realization.run_coalition values honest Auction.service attack (fun _ => true) (fun _ => .silence) time

/-- Full-lifetime privacy is inherited by the durable server, including the complete
permitted transcript, retained private memory, and the declared public disclosure. -/
theorem full_lifetime_privacy {C : Set Player} {Memory : Type} (values : Auction.arena.Types)
    (attack : operationalArena.CoalitionPolicy C Memory) (time : ℕ) :
    (operationalArena.runCoalition values honest Auction.service attack (fun _ => true)
      (fun _ => .silence) time).map (Disclosure.project ∘ realization.world) =
      Disclosure.simulate (fun i => values i.val) (realization.policy attack)
        (Disclosure.releaseOracle values) time := by
  rw [← PMF.map_comp, adversarial_execution]
  exact Disclosure.full_lifetime_simulation values _ time

theorem adversarial_settlement {C : Set Player} {Memory : Type} (values : Auction.arena.Types)
    (attack : operationalArena.CoalitionPolicy C Memory) :
    ∀ w ∈ (operationalArena.runCoalition values honest Auction.service attack (fun _ => true)
      (fun _ => .silence) 3).support, (project (History.current w.1)).clock = 3 := by
  intro w hw
  have member := (PMF.mem_support_map_iff realization.world _ (realization.world w)).mpr ⟨w, hw, rfl⟩
  rw [adversarial_execution] at member
  have clock := (coalition_admitted values (realization.policy attack) 3 (by decide) _ member).1
  change (History.current (realization.history w.1)).clock = 3 at clock
  rw [realization.current_history] at clock
  exact clock

theorem arbitrary_memory_gross_bound (values : Auction.arena.Types) (i : Player) (Memory : Type)
    (attack : operationalArena.CoalitionPolicy ({i} : Set Player) Memory) :
    ∀ w ∈ (operationalArena.runCoalition values honest Auction.service attack (fun _ => true)
      (fun _ => .silence) 3).support,
      (terminalUtility (values i) (project (History.current w.1)) i : ℝ) ≤ truthfulUtility values i := by
  intro w hw
  have member := (PMF.mem_support_map_iff realization.world _ (realization.world w)).mpr ⟨w, hw, rfl⟩
  rw [adversarial_execution] at member
  have bound := settled_utility_upper values i _
    (coalition_admitted values (realization.policy attack) 3 (by decide) _ member)
  change (terminalUtility (values i) (History.current (realization.history w.1)) i : ℝ) ≤ _ at bound
  rw [realization.current_history] at bound
  exact bound

/-- Independent local source programs execute against the durable server. The
bridge covers arbitrary private memories and every source profile, not only honest
bidders; observations and terminal utilities can be mapped from this exact law. -/
theorem all_participant_programs {Memory : Player → Type} (values : Auction.arena.Types)
    (programs : Protocol.Processes.Profile operationalArena Memory)
    (environment : Auction.arena.Environment) (schedule : Auction.arena.Activation) (time : ℕ) :
    (Protocol.Processes.run operationalArena values programs environment (realization.activation schedule) time).map
      realization.controllerWorld =
        Protocol.Processes.run Auction.arena values programs environment schedule time := by
  rw [Protocol.Processes.execution_agreement, realization.run_controllers,
    Protocol.Processes.execution_agreement]
  rfl

theorem honest_participant_execution (values : Auction.arena.Types) :
    (Protocol.Processes.run operationalArena values bidderProcess Auction.service
      (realization.activation processActivation) 3).map realization.controllerWorld =
        PMF.pure (planHistory (recommendations values) 3, fun _ => ()) := by
  rw [all_participant_programs, honest_process_execution]

end Dovetail.Examples.Auction.Server
