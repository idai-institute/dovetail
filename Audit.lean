import Dovetail

#print axioms Dovetail.Examples.Stablecoin.certificate
#print axioms Dovetail.Finance.Stablecoin.Run.reasonable_crash
#print axioms Dovetail.Finance.Stablecoin.Reserve.no_redemption_default
#print axioms Dovetail.Finance.Stablecoin.Collateral.frontier_funds_liquidation
#print axioms Dovetail.Finance.Stablecoin.Endogenous.conditional_no_default
#print axioms Dovetail.Examples.EconomicRisks.epayCertificate
#print axioms Dovetail.Examples.EconomicRisks.stableBaseCertificate
#print axioms Dovetail.Examples.EconomicRisks.juiceDollarCertificate
#print axioms Dovetail.Examples.EconomicRisks.goldfinchCertificate
#print axioms Dovetail.Examples.EconomicRisks.clearpoolCertificate
#print axioms Dovetail.Examples.EconomicRisks.wildcatCertificate
#print axioms Dovetail.Examples.EconomicRisks.fraxlendCertificate
#print axioms Dovetail.Examples.EconomicRisks.mapleMorphoCertificate
#print axioms Dovetail.Examples.EconomicRisks.usd3PendleMorphoCertificate
#print axioms Dovetail.Examples.EconomicRisks.fxsavePendleMorphoCertificate
#print axioms Dovetail.Examples.EconomicRisks.aguaMorphoCertificate
#print axioms Dovetail.Examples.EconomicRisks.moriniMorphoCertificate
#print axioms Dovetail.Examples.EconomicRisks.eutblMorphoCertificate

#print axioms Dovetail.Arena.run_invariant
#print axioms Dovetail.Arena.invariant_all_paths
#print axioms Dovetail.Temporal.rank_termination
#print axioms Dovetail.Probability.conditional_prefix
#print axioms Dovetail.Probability.infiniteLaw_probability
#print axioms Dovetail.StrategicGame.dominant_nash
#print axioms Dovetail.StrategicGame.nash_ir
#print axioms Dovetail.DecisionProblem.bellman_upper
#print axioms Dovetail.StrategicRefinement.transport
#print axioms Dovetail.Properties.privacy_of_coupling
#print axioms Dovetail.Examples.Assurance.arbitrary_strategies_ledger_identity
#print axioms Dovetail.Examples.Assurance.termination_within_four
#print axioms Dovetail.Examples.Assurance.payoff_matches_execution
#print axioms Dovetail.Examples.Assurance.honest_nash
#print axioms Dovetail.Examples.Assurance.transferable_coalition_resistance
#print axioms Dovetail.Examples.Assurance.spe_iff_all_join
#print axioms Dovetail.Examples.Assurance.unique_spe_outcome
#print axioms Dovetail.Examples.Assurance.honest_funding_law
#print axioms Dovetail.Examples.Assurance.randomized_transferable_resistance
#print axioms Dovetail.ExplicitMachine.safety_of_check
#print axioms Dovetail.ExplicitMachine.arena_safe
#print axioms Dovetail.Probability.infinite_marginal
#print axioms Dovetail.Probability.perpetual_failure_zero
#print axioms Dovetail.Primitives.Emulation.comp
#print axioms Dovetail.Primitives.Emulation.wrap
#print axioms Dovetail.Primitives.quorum_certificate_unique
#print axioms Dovetail.Properties.strongLinearization_of_events
#print axioms Dovetail.ClockedRefinement.response
#print axioms Dovetail.MeasureSemantics.discrete_comp
#print axioms Dovetail.MeasureSemantics.unitPrior_no_atoms
#print axioms Dovetail.Resources.interactiveRun_cost
#print axioms Dovetail.Resources.interactiveHalt
#print axioms Dovetail.CoalitionRefinement.transport
#print axioms Dovetail.FiniteUtility.error
#print axioms Dovetail.Implementation.transport_full
#print axioms Dovetail.Examples.Integration.auction_randomized_truthful
#print axioms Dovetail.Examples.Congestion.not_full_implementation
#print axioms Dovetail.Examples.Blockchain.byzantine_agreement
#print axioms Dovetail.Examples.Blockchain.chain_conservation
#print axioms Dovetail.Examples.HTTPS.matching_server_run
#print axioms Dovetail.Examples.OneTimePad.perfect_privacy
#print axioms Dovetail.Examples.Shamir.two_share_reconstruction
#print axioms Dovetail.Examples.RandomizedResponse.two_release_privacy
#print axioms Dovetail.Examples.LeaderElection.almost_sure_termination
#print axioms Dovetail.Examples.ProgressCases.all_periodic_orders_finish
#print axioms Dovetail.Examples.TEERollback.counterexample_valid

#print axioms Dovetail.Examples.Auction.private_memory_bound
#print axioms Dovetail.Examples.Auction.derived_ledger_identity
#print axioms Dovetail.Examples.Auction.arena_settlement
#print axioms Dovetail.Examples.HTTPS.matching_prior_server_event
#print axioms Dovetail.BayesianGame.bayesian_ic_ir
#print axioms Dovetail.Probability.expected_drift_completion
#print axioms Dovetail.Probability.path_law_of_prefixes
#print axioms Dovetail.best_response_equilibrium
#print axioms Dovetail.enforcement_deters

#print axioms Dovetail.Examples.Auction.certificate
#print axioms Dovetail.Examples.Auction.active_privacy_before_release
#print axioms Dovetail.Examples.Auction.arbitrary_memory_incentive
#print axioms Dovetail.Protocol.Program.run_link
#print axioms Dovetail.Protocol.ServiceRefinement.program_equilibrium
#print axioms Dovetail.MeasureSemantics.Plant.infinite_marginal
#print axioms Dovetail.MeasureSemantics.BayesianExecution.posterior_integrable
#print axioms Dovetail.Examples.CAS.all_execution_histories
#print axioms Dovetail.Properties.differential_adaptive

#print axioms Dovetail.Examples.ReliableBroadcastIntegration.certificate
#print axioms Dovetail.Examples.CombinatorialAuction.certificate
#print axioms Dovetail.Examples.PrivateSelection.certificate
#print axioms Dovetail.Protocol.PrivateService.run_privacy
#print axioms Dovetail.Privacy.PrivateSelection.rational_exact
#print axioms Dovetail.Examples.SharedInfrastructure.certificate
#print axioms Dovetail.Mechanisms.CostSharing.Rule.expected_group_strategyproof
#print axioms Dovetail.Mechanisms.CostSharing.Rule.arbitrary_memory_coalitions
#print axioms Dovetail.Mechanisms.CostSharing.Resources.secession_resistance
#print axioms Dovetail.Mechanisms.CostSharing.Rule.served_coalition_resistance
#print axioms Dovetail.Mechanisms.FragmentFunding.Aliases.group_false_name
#print axioms Dovetail.Mechanisms.FragmentFunding.expected_false_name
#print axioms Dovetail.Mechanisms.FragmentFunding.Aliases.arbitrary_memory_false_name
#print axioms Dovetail.Examples.FragmentFunding.certificate
#print axioms Dovetail.Examples.FragmentFunding.assumptionAudit

#print axioms Dovetail.Query.Program.indistinguishable
#print axioms Dovetail.Mechanisms.MultiUnit.better_half_forces_split
#print axioms Dovetail.Mechanisms.MultiUnit.maximalInRange_query_bound
#print axioms Dovetail.Mechanisms.MultiUnit.no_polynomial_maximalInRange
#print axioms Dovetail.Mechanisms.MultiUnit.bundled_dsic
#print axioms Dovetail.Mechanisms.MultiUnit.bundled_half
#print axioms Dovetail.Mechanisms.MultiUnit.bundled_not_better_half
#print axioms Dovetail.Mechanisms.MultiUnit.fixedThreshold_dsic
#print axioms Dovetail.Mechanisms.MultiUnit.normalization_not_dsic

#print axioms Dovetail.Examples.Bitcoin.certificate
#print axioms Dovetail.Examples.Bitcoin.assumptionAudit
#print axioms Dovetail.Consensus.Bitcoin.Network.all_nodes_supply_cap
#print axioms Dovetail.Consensus.Bitcoin.MiningRace.catchup_bound
#print axioms Dovetail.Consensus.Bitcoin.MiningRace.ever_catchup_bound
#print axioms Dovetail.Probability.infinite_ever_bound
#print axioms Dovetail.Consensus.Bitcoin.Wire.every_program_supply_cap
#print axioms Dovetail.Consensus.Bitcoin.Encoding.genesis_hash

#print axioms Dovetail.Institutions.ParticipatoryBudgeting.cappedPaymentList_ofFn
#print axioms Dovetail.Institutions.ParticipatoryBudgeting.Election.residualAllocate_spec
#print axioms Dovetail.Institutions.ParticipatoryBudgeting.Election.allocation_meets
#print axioms Dovetail.Institutions.ParticipatoryBudgeting.Election.approval_core_metered
#print axioms Dovetail.Institutions.ParticipatoryBudgeting.Election.candidate_count_le
#print axioms Dovetail.Institutions.ParticipatoryBudgeting.single_voter_fjr_optimal

/- keep: Audit all safe kernel declarations defined in Dovetail modules, including
   unreferenced private helpers and declarations outside the public namespace.
   Lean also generates unsafe compiler implementation stubs; these
   are not logical declarations available to proofs. Every dependency of every
   audited declaration is checked, including private helpers and imported results. -/
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let kernel := env.toKernelEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    let fromLibrary := match env.getModuleIdxFor? name with
      | none => false
      | some index => (env.header.moduleNames[index.toNat]!).getRoot == `Dovetail
    if (fromLibrary || name.getRoot == `Dovetail) && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms kernel name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Axiom audit passed for {checked} safe Dovetail declarations."
