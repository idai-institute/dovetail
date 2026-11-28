#!/usr/bin/env python3
"""Build a checked navigation catalog. This does not translate requirements to proofs."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
# keep: id, modules, positive theorem suffixes, negative/witness suffixes, scope
ROWS = [
 (1, ['Assurance'], ['Assurance.arbitrary_strategies_ledger_identity','Assurance.termination_within_four','Assurance.honest_nash','Assurance.randomized_transferable_resistance','Assurance.spe_iff_all_join'], ['Assurance.all_decline_is_nash'], 'Four principals, ideal authenticated escrow, four enabled decision rounds; pure reduced SPE; arbitrary PMF coalition payoff bound.'),
 (2, ['Vickrey','Integration','AuctionReports','Auction','AuctionAccounting','AuctionControllers','AuctionProtocol','AuctionPrivacy','AuctionIncentives','SealedAuction','AuctionMechanism','AuctionMechanismBridge','AuctionProcesses','AuctionDisclosure','AuctionServer','AuctionRealization','AuctionEnvironment','AuctionCosts','AuctionComplete','AuctionAssurance'], ['Vickrey.dominant_truthful','Vickrey.individual_rational','Vickrey.efficient','Integration.auction_execution','Integration.auction_randomized_truthful','Auction.operational_dominance','Auction.operational_ir','Auction.private_memory_bound','Auction.derived_ledger_identity','Auction.arena_settlement','Auction.admission_replay','Auction.settlement_final','Auction.actual_second_view','Auction.active_privacy_before_release','Auction.robust_nash','Auction.arbitrary_memory_incentive','Auction.adversarial_settlement','Auction.byzantine_derived_ledger_identity','Auction.interpreter_agreement','Auction.three_service_calls','Auction.certificate','AuctionMechanism.truthful_dominant','AuctionMechanism.funded_accounting_identity','Auction.winner_agreement','Auction.highest_bid_allocation','Auction.truthful_efficiency','Auction.exact_payment_balance','Auction.honest_process_execution','Auction.Disclosure.full_lifetime_simulation','Auction.Server.all_programs','Auction.Server.all_participant_programs','Auction.Server.full_lifetime_privacy','Auction.Server.crash_discards_uncommitted','Auction.Server.committed_survives_crash','Auction.Server.ledger_conservation','Auction.Server.deadline','Auction.Server.approximate_net_incentive','Auction.Server.timed_net_incentive','Auction.Complete.premises_satisfiable','Auction.Complete.certificate'], ['Vickrey.coalition_gain','Auction.collusion_profitable','Auction.collusion_execution_profitable','Auction.release_reveals','Auction.Server.permanent_outage','Auction.Server.positive_fee_breaks_participation'], 'Four bidders, values/reports 0..3, binding private admission over two service opportunities, explicit close and atomic settlement, genuine abstention, lowest-index ties; arbitrary-memory unilateral payoff bound, local-program and durable-server realization, full-lifetime disclosure simulation, bounded crash/recovery deadline and actual fee costs. Symbolic mechanism proofs separately cover arbitrary finite bidder counts and natural currency; physical platform contracts remain external.'),
 (3, ['PostedPrice'], ['PostedPrice.dominant','PostedPrice.individual_rational','PostedPrice.truthful_nash'], ['PostedPrice.gains_from_trade_missed'], 'Buyer value and seller cost 0..4, fixed price 2, accept/reject, quasilinear utility.'),
 (4, ['Beacon'], ['Beacon.honest_unbiased','Beacon.reveal_optimal','Beacon.reveal_strict'], ['Beacon.abort_bias','Beacon.weak_incentives_allow_bias','Beacon.no_penalty_profitable'], 'Four independent coins and last-revealer continuation game; binding commitments and collectible abort penalty; value of zero is 2.'),
 (5, ['Congestion','Integration'], ['Congestion.improvement_decreases','Integration.congestion_equilibria','Congestion.weak_implementation'], ['Congestion.not_full_implementation','Congestion.inefficient_equilibrium'], 'Four routers, latency A=load and B=3; finite pure equilibria and enabled strict-improvement steps.'),
 (6, ['TokenRing','ProgressCases'], ['TokenRing.all_executions','TokenRing.all_arena_strategies','ProgressCases.all_periodic_orders_finish'], ['ProgressCases.unfair_ring_stalls'], 'Four nodes, one token, one request each; unrestricted-scheduler safety and periodic-permutation completion bound.'),
 (7, ['CAS','LostUpdate','CASLinearizability'], ['CAS.all_executions','CAS.all_arena_strategies','CAS.certificate_linearizable','CAS.all_execution_histories'], ['LostUpdate.counterexample_valid'], 'Two increments, initial memory zero, atomic CAS versus separate read/write; state/return invariant and operation-history linearizability including pending calls; two calls are invoked before scheduling.'),
 (8, ['TwoPC','TwoPCTimeout','ProgressCases'], ['TwoPC.all_executions','TwoPC.all_arena_strategies'], ['TwoPCTimeout.counterexample_valid','ProgressCases.reachable_block','ProgressCases.coordinator_crash_blocks'], 'Two participants, crash-stop coordinator, explicit prepared/commit/abort states; agreement distinct from progress.'),
 (9, ['AtomicRPC','SplitRPC'], ['AtomicRPC.all_executions','AtomicRPC.all_arena_strategies'], ['SplitRPC.counterexample_valid'], 'Two IDs, durable effect and dedup marker, volatile pending marker; arbitrary retries and crash/recovery.'),
 (10, ['GCounter','ProgressCases'], ['GCounter.all_executions','ProgressCases.merge_idempotent','ProgressCases.merge_commutative','ProgressCases.merge_associative','ProgressCases.merge_monotone','ProgressCases.quiescent_merge'], ['ProgressCases.forged_snapshot_breaks_validity'], 'Finite model: two replicas with one increment each; general semilattice laws: arbitrary index type and natural components.'),
 (11, ['ForkLog'], ['ForkLog.no_join','ForkLog.concrete_no_join'], ['ForkLog.convergence_does_not_follow','ForkLog.unbound_silent_rejoin'], 'Generic authenticated inclusive-prefix binding; cryptographic realization and eventual comparison are external obligations.'),
 (12, ['LeaderElection'], ['LeaderElection.weights','LeaderElection.failure_after','LeaderElection.almost_sure_termination'], ['LeaderElection.nonterminating_support_path'], 'Four independent fair coins per round; successes absorb; expected-stopping-time integral identity is not proved here.'),
 (13, ['Blockchain'], ['Blockchain.byzantine_agreement','Blockchain.honest_validity_without_relays','Blockchain.wrong_height_rejected','Blockchain.late_single_signature_rejected','Blockchain.four_validator_quorums','Blockchain.chain_conservation','Blockchain.spent_output_replay'], ['Blockchain.two_fault_counterexample','Blockchain.ordering_coalition_profit'], 'Two synchronous authenticated-broadcast rounds, two proposal values, empty default, four validators/static one-fault abstraction, ideal signature provenance; not HotStuff.'),
 (14, ['HTTPS','HTTPSCorrespondence','TLSRecords'], ['HTTPS.matching_prior_server_event','HTTPS.matching_server_run','HTTPS.honest_acceptance','HTTPS.changed_nonce_rejected','TLSRecords.all_executions'], ['HTTPS.hostname_check_required'], 'Ideal tokens with chronological prior-server-event correspondence, finite certificate/nonce/ALPN domains, two record sequence numbers and context binding; no actual TLS cryptographic or parser realization.'),
 (15, ['EarlyDataReplay','EarlyDataDedup'], ['EarlyDataDedup.all_executions','EarlyDataDedup.all_arena_strategies'], ['EarlyDataReplay.counterexample_valid'], 'One replayable request and two instances; repaired model assumes shared atomic dedup plus effect.'),
 (16, ['OneTimePad'], ['OneTimePad.perfect_privacy','OneTimePad.alternative_opening','OneTimePad.fresh_pair_privacy'], ['OneTimePad.reuse_disjoint','OneTimePad.reuse_leaks'], 'Two-bit messages and uniform keys; independent fresh pads; ciphertext-only alternative openings.'),
 (17, ['Shamir'], ['Shamir.one_share_privacy','Shamir.two_share_reconstruction'], ['Shamir.unauthenticated_share_attack'], 'Degree-one sharing over F5 at coordinates 1,2,3; uniform slope; no malicious-share authentication.'),
 (18, ['RandomizedResponse'], ['RandomizedResponse.differential_privacy','RandomizedResponse.two_release_privacy','RandomizedResponse.three_release_privacy'], ['RandomizedResponse.original_budget_fails'], '3:1 randomized response, one/two/three independent releases; event-level DP, not general adaptive composition.'),
 (19, ['TEERollback','TEEDurable'], ['TEEDurable.all_executions','TEEDurable.all_arena_strategies'], ['TEERollback.counterexample_valid'], 'One-unit wallet, authentic snapshot replay; repair assumes globally scoped atomic version/state advancement gating receipt release; no physical TEE realization.'),
 (20, ['Sybil','Integration'], ['Sybil.sybil_equilibrium','Sybil.real_sybil_equilibrium','Sybil.aliases_jointly_controlled','Integration.unique_sybil_equilibrium'], ['Sybil.identity_splitting_profitable','Sybil.equilibrium_rent_dissipation'], 'Two economic principals, 1..4 identities each, pot 12, additional identity cost 1; pure equilibrium characterization.')
]

def generate():
    explorations = json.loads((ROOT/'stress/results.json').read_text())['examples']
    examples = []
    for idx, modules, positive, negative, scope in ROWS:
        examples.append({
            'id':idx, 'name':explorations[idx-1]['name'],
            'model_and_assumptions':scope,
            'sources':['Dovetail/Examples/'+m+'.lean' for m in modules],
            'positive_proofs':['Dovetail.Examples.'+p for p in positive],
            'counterexamples_or_boundaries':['Dovetail.Examples.'+p for p in negative],
            'exploration':explorations[idx-1]
        })
    catalog = {
        'schema':'dovetail-stress-coverage-v1',
        'meaning':'Navigation manifest, not a verified requirements compiler. Read theorem types and premises.',
        'lean_toolchain':'leanprover/lean4:v4.19.0',
        'mathlib_commit':'c44e0c8ee63ca166450922a373c7409c5d26b00b',
        'proof_evidence':'../review/audit-output.txt; ../review/build-output.txt; ../review/catalog-output.txt',
        'examples':examples,
        'extensions':[
            {'number':1,'name':'Interactive primitive contracts and contextual refinement','sources':['Dovetail/Primitives/Interface.lean','Dovetail/Primitives/Emulation.lean','Dovetail/Primitives/Hardware.lean','Dovetail/Interactive.lean']},
            {'number':2,'name':'Strong linearizability and progress-aware refinement','sources':['Dovetail/Online.lean','Dovetail/Progress.lean']},
            {'number':3,'name':'Measure-valued kernels and probability bridges','sources':['Dovetail/KernelArena.lean','Dovetail/InfiniteBridge.lean','Dovetail/Controllers.lean','Dovetail/Coupling.lean','Dovetail/ExpectedTime.lean','Dovetail/Continuous.lean','Dovetail/ContinuousBridge.lean','Dovetail/ContinuousBayesian.lean','Dovetail/ApproximatePrivacy.lean','Dovetail/AdaptivePrivacy.lean']},
            {'number':4,'name':'Explicit computational adversaries and resource/security parameters','sources':['Dovetail/Resources.lean','Dovetail/Computational.lean','Dovetail/Interactive.lean']},
            {'number':5,'name':'Economic principals and implementation requirements','sources':['Dovetail/Principals.lean','Dovetail/Utility.lean','Dovetail/Bayesian.lean','Dovetail/OperationalContext.lean','Dovetail/Enforcement.lean','Dovetail/ControllerGame.lean','Dovetail/Sequential.lean']},
            {'number':6,'name':'Agent-authored protocol verification pipeline','sources':['Dovetail/Protocol/Language.lean','Dovetail/Protocol/Network.lean','Dovetail/Protocol/Refinement.lean','Dovetail/Protocol/Game.lean','Dovetail/Protocol/Cost.lean','Dovetail/Protocol/Verification.lean','Dovetail/Protocol/Process.lean','Dovetail/Protocol/ProcessGame.lean','Dovetail/Protocol/Realization.lean','Dovetail/Protocol/Assurance.lean','Dovetail/Protocol/Metadata.lean','Dovetail/Protocol/KernelReplay.lean','Dovetail/Protocol/AuditBackend.lean','DovetailAudit.lean','scripts/dovetail.py','scripts/kernel_replay.py','protocols/sealed-auction.json']}
        ],
        'not_claimed':['Real TLS/SGX/SEV/HotStuff realization','A universal protocol solver or synthesis engine','A verified natural-language/JSON frontend','A general perfect-recall game compiler and converse','Optimal approximate-DP composition','General equilibrium-existence decidability']
    }
    (ROOT/'stress/coverage.json').write_text(json.dumps(catalog,indent=2)+'\n')
    names = sorted({name for e in examples for key in ['positive_proofs','counterexamples_or_boundaries'] for name in e[key]})
    (ROOT/'Catalog.lean').write_text('import Dovetail\n\n/-! Every named proof in stress/coverage.json must elaborate. -/\n'+''.join('#check '+name+'\n' for name in names))
    print(f'Catalog: {len(examples)} examples, {len(names)} named proofs/boundaries.')

if __name__ == '__main__':
    generate()
