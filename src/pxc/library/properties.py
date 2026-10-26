"""A curated Dovetail property vocabulary, so agents name properties the way Dovetail defines them.

Drawn from Dovetail's docs/PROPERTY_REFERENCE.md, docs/VERIFICATION.md and
docs/THREAT_PRIVACY_REFINEMENT.md; every `lean` name was checked against the Dovetail sources.
A name is navigation only: the proposition in a sealed specification is what gets checked.
"""
from __future__ import annotations

from pxc.core.models import Model


class Property(Model):
    name: str
    lean: str  # fully qualified Lean declaration
    module: str  # Lean module that defines it
    meaning: str
    scope: str  # what the statement quantifies over
    families: list[str]  # property kinds and the catalog families that use it


VERIFICATION = "Dovetail.Protocol.Verification"
THREAT = "Dovetail.ThreatContext"
ADAPTIVE = "Dovetail.Protocol.AdaptiveThreat"
TEMPORAL = "Dovetail.Temporal"
TRACE = "Dovetail.Properties.Trace"
HISTORIES = "Dovetail.Properties.Histories"
PRIVACY = "Dovetail.Properties.Privacy"
PRIVACY_SPEC = "Dovetail.Privacy.Specification"
GAMES = "Dovetail.GameTheory"

_ROWS: list[tuple[str, str, str, str, str, str]] = [
    # name, lean, module, meaning, scope, families (space separated)

    # requester-owned specifications
    ("Specification", "Dovetail.Verification.Specification", VERIFICATION,
     "A requester-owned requirement family indexed by the candidate model; sealed before any proposal.",
     "every candidate model M", "spec"),
    ("Certificate", "Dovetail.Verification.Certificate", VERIFICATION,
     "Proof that every requirement listed in a bundle holds; the exact type the checker replays.",
     "every requirement in the bundle", "spec"),
    ("FixedInterfaceRequest", "Dovetail.Verification.FixedInterfaceRequest", THREAT,
     "Fixes arena, operational context and substrate; only the candidate's honest code may vary.",
     "exists honest profile with M = fixed model and the requested predicate",
     "spec threat survey data-access"),

    # model adapters (Verification.Model)
    ("Safety", "Dovetail.Verification.Model.Safety", VERIFICATION,
     "An invariant holds on every reachable state, whatever any participant does.",
     "all types, all profiles incl. malicious, admitted environments, all horizons, every supported history",
     "model safety consensus broadcast auction bitcoin infra"),
    ("HonestTrace", "Dovetail.Verification.Model.HonestTrace", VERIFICATION,
     "A trace property holds on every execution of the honest profile.",
     "all types, admitted environments, every honest execution", "model trace"),
    ("Byzantine", "Dovetail.Verification.Model.Byzantine", VERIFICATION,
     "A property holds against up to f stateful Byzantine participants with private memory.",
     "fault sets of size <= f, arbitrary coalition memory and policies, activation rule",
     "model consensus broadcast auction"),
    ("Confidentiality", "Dovetail.Verification.Model.Confidentiality", VERIFICATION,
     "An active coalition's view law is the same for inputs with equal public information.",
     "fixed coalition, arbitrary memory and attacks, publicly equivalent types", "model privacy"),
    ("ConfidentialUntil", "Dovetail.Verification.Model.ConfidentialUntil", VERIFICATION,
     "Confidentiality against active coalitions at every horizon before a named release time.",
     "arbitrary memory and attacks, admitted environments, t < releaseTime, equal public/coalition inputs",
     "model privacy auction infra"),
    ("ViewIncentive", "Dovetail.Verification.Model.ViewIncentive", VERIFICATION,
     "Finite-horizon epsilon-Nash restricted to policies of the current view (weaker adapter).",
     "unilateral deviations that depend only on the current view", "model game-theory auction"),
    ("Incentive", "Dovetail.Verification.Model.Incentive", VERIFICATION,
     "Epsilon-Nash against randomized unilateral attacks with arbitrary private memory, always active.",
     "every player, every memory type and randomized attack, context environment and horizon",
     "model game-theory auction infra"),
    ("SupportedIncentive", "Dovetail.Verification.Model.SupportedIncentive", VERIFICATION,
     "The memory incentive property restricted to types in the prior's support (ex post on support).",
     "types in the prior support, memory attacks", "model game-theory"),
    ("FiniteProbability", "Dovetail.Verification.Model.FiniteProbability", VERIFICATION,
     "An event has probability at least a bound at a fixed time under honest play.",
     "all types, admitted environments, honest profile, fixed time", "model probability survey"),
    ("ResourceBound (model)", "Dovetail.Verification.Model.ResourceBound", VERIFICATION,
     "A declared cost of every reachable history stays below a bound at a fixed time.",
     "all types, all profiles, admitted environments, every supported history", "model resources"),

    # shared threat contexts
    ("ThreatContext.Safety", "Dovetail.Verification.ThreatContext.Safety", THREAT,
     "Invariant on every supported state for all admitted inputs, coalitions, memories and attacks.",
     "admitted types, environments, coalitions, memory types and coalition policies, all times",
     "threat safety"),
    ("ThreatContext.Byzantine", "Dovetail.Verification.ThreatContext.Byzantine", THREAT,
     "A coalition-indexed trace property on every execution under the shared threat context.",
     "admitted types, environments, coalitions, memory and policies, every coalition execution",
     "threat consensus broadcast"),
    ("ThreatContext.Confidentiality", "Dovetail.Verification.ThreatContext.Confidentiality", THREAT,
     "Full coalition transcript plus retained memory has the same law on publicly equivalent inputs.",
     "admitted coalitions, memory, attacks, environments, times up to the horizon", "threat privacy"),
    ("ThreatContext.Incentive", "Dovetail.Verification.ThreatContext.Incentive", THREAT,
     "Enabled-deviation payoff bound for every singleton coalition: an equilibrium-style claim.",
     "every player, memory and attack, admitted types and environments, deviations always enabled",
     "threat game-theory"),
    ("ThreatContext.ScheduledPayoffBound", "Dovetail.Verification.ThreatContext.ScheduledPayoffBound",
     THREAT, "Deviation payoff bound under an explicit schedule; not by itself an equilibrium claim.",
     "singleton coalitions under the declared activation", "threat game-theory"),
    ("Adaptive Request.Confidentiality", "Dovetail.Protocol.Adaptive.Machine.Request.Confidentiality",
     ADAPTIVE, "Confidentiality under adaptive, budgeted, permanent corruption with optional rushing.",
     "adaptive attackers within the corruption budget, request inputs and horizon", "threat privacy"),

    # temporal operators
    ("Always", "Dovetail.Temporal.Always", TEMPORAL, "P holds at every time of the trace.",
     "one trace, all t", "temporal safety"),
    ("Eventually", "Dovetail.Temporal.Eventually", TEMPORAL, "P holds at some time (liveness).",
     "one trace, some t", "temporal liveness"),
    ("LeadsTo", "Dovetail.Temporal.LeadsTo", TEMPORAL, "Every P state is followed by a Q state (response).",
     "one trace, all t, some u >= t", "temporal liveness"),
    ("Within", "Dovetail.Temporal.Within", TEMPORAL, "Bounded response: Q within k steps of every P.",
     "one trace, all t, some u in [t, t+k]", "temporal liveness resources"),

    # trace properties
    ("Agreement", "Dovetail.Properties.Agreement", TRACE,
     "Cross-time agreement: any two honest decisions, at any times, are equal.",
     "one trace, all t, u and honest i, j", "trace consensus broadcast"),
    ("Finality", "Dovetail.Properties.Finality", TRACE,
     "Each identified finalized value stays finalized at every later time.",
     "one trace, all t and u >= t", "trace consensus broadcast auction bitcoin"),
    ("EventualConsistency", "Dovetail.Properties.EventualConsistency", TRACE,
     "All honest views agree at every time after some point.", "one trace", "trace consensus"),
    ("AvailabilityOn", "Dovetail.Properties.AvailabilityOn", TRACE,
     "Every advertised request leads to acceptance; runs are nonempty and triggers reachable.",
     "advertised requests, nonempty run family", "trace liveness"),
    ("CensorshipResistanceOn", "Dovetail.Properties.CensorshipResistanceOn", TRACE,
     "Every valid pending request is eventually included; runs nonempty, triggers reachable.",
     "advertised requests, nonempty run family", "trace liveness bitcoin"),
    ("WeakFairness", "Dovetail.Properties.WeakFairness", TRACE,
     "Eventually-always enabled implies taken infinitely often.", "one trace", "trace fairness"),
    ("StrongFairness", "Dovetail.Properties.StrongFairness", TRACE,
     "Infinitely often enabled implies taken infinitely often.", "one trace", "trace fairness"),
    ("Authentication", "Dovetail.Properties.Authentication", TRACE,
     "Every commit(k) is preceded by a matching running(k) event.", "one event trace, every key",
     "trace security broadcast"),
    ("ReplayResistance", "Dovetail.Properties.ReplayResistance", TRACE,
     "Two effect events with the same key are the same event.", "one event trace, every key",
     "trace security broadcast"),
    ("Atomicity", "Dovetail.Properties.Atomicity", TRACE,
     "Participant effects are all-or-none; commit iff every effect; abort excludes both.",
     "one trace, every transaction and state", "trace transactions auction"),
    ("Accountability", "Dovetail.Properties.Accountability", TRACE,
     "Evidence blames only faulty identities, and a violation eventually yields evidence.",
     "nonempty execution family, every available evidence", "trace security consensus"),
    ("CounterfactualAccountability", "Dovetail.Properties.CounterfactualAccountability", TRACE,
     "Every violation yields exactly the minimal sets whose honest replacement repairs it.",
     "every violating behavior of the repair model", "trace security"),
    ("EquivocationResistance", "Dovetail.Properties.EquivocationResistance", TRACE,
     "Any two acceptances for the same key, by any parties at any times, carry one value.",
     "one trace, all t, u, parties i, j and key k", "trace consensus broadcast"),
    ("ByzantineResistance", "Dovetail.Properties.ByzantineResistance", TRACE,
     "Correctness for every fault set of size <= f over all its allowed traces (nonempty).",
     "fault sets |B| <= f, every allowed trace", "trace consensus broadcast"),
    ("Linearizable", "Dovetail.Properties.Linearizable", HISTORIES,
     "A history has a legal sequential completion respecting process and real-time order.",
     "one operation history, including pending operations", "trace data-access transactions"),
    ("Serializable", "Dovetail.Properties.Serializable", HISTORIES,
     "Committed transactions equal some legal serial order.", "one history",
     "trace data-access transactions"),

    # privacy
    ("PerfectPrivacy", "Dovetail.Properties.PerfectPrivacy", PRIVACY,
     "The specified observation has the same law on publicly equivalent inputs.",
     "all input pairs related by public equivalence", "privacy data-access survey aggregate"),
    ("StatisticalPrivacy", "Dovetail.Properties.StatisticalPrivacy", PRIVACY,
     "Observation laws of related inputs are within delta on every event.",
     "related input pairs, every event", "privacy"),
    ("DifferentialPrivacy", "Dovetail.Properties.DifferentialPrivacy", PRIVACY,
     "(epsilon, delta)-DP for an explicit adjacency, one direction per ordered pair.",
     "adjacent input pairs, every event", "privacy survey aggregate"),
    ("ComputationalIndistinguishable", "Dovetail.Properties.ComputationalIndistinguishable", PRIVACY,
     "Negligible advantage for a declared admissible distinguisher family.",
     "admissible distinguishers, all large security parameters", "privacy"),
    ("ReleasePolicy.Confidential", "Dovetail.Privacy.ReleasePolicy.Confidential", PRIVACY_SPEC,
     "Reviewed confidentiality: time-indexed public release, secret function, non-empty scopes.",
     "advertised coalition/time scopes of the shared threat context", "privacy data-access"),
    ("Adjacency.DifferentialPrivacy", "Dovetail.Privacy.Adjacency.DifferentialPrivacy", PRIVACY_SPEC,
     "DP over a reviewed symmetric adjacency with a meaningful neighbouring witness.",
     "neighbouring inputs in the declared domain, every event", "privacy survey aggregate data-access"),
    ("DirectedPrivacy", "Dovetail.Privacy.DirectedPrivacy", PRIVACY_SPEC,
     "An explicitly one-directional DP bound; does not imply the reverse.",
     "ordered related input pairs, every event", "privacy"),
    ("AdaptiveReleasePolicy.Confidential", "Dovetail.Privacy.AdaptiveReleasePolicy.Confidential",
     "Dovetail.Privacy.AdaptiveSpecification",
     "Release-policy confidentiality over the adaptive runtime's full observation log and memory.",
     "adaptive corruption within budget, the request's inputs and horizon", "privacy threat"),

    # game theory
    ("EpsilonNash", "Dovetail.StrategicGame.EpsilonNash", GAMES,
     "No unilateral deviation gains more than epsilon (epsilon = 0 is Nash).",
     "every player and alternative strategy", "game-theory auction infra"),
    ("Dominant", "Dovetail.StrategicGame.Dominant", GAMES,
     "A strategy is best against every profile of the others (DSIC when it is truth).",
     "every opponent profile and alternative strategy", "game-theory auction"),
    ("IndividuallyRational", "Dovetail.StrategicGame.IndividuallyRational", GAMES,
     "Every player's payoff is at least its explicit outside option.", "every player",
     "game-theory auction infra"),
    ("StrongNash", "Dovetail.StrategicGame.StrongNash", GAMES,
     "No nonempty coalition deviation makes every member strictly better off.",
     "every nonempty coalition, outsiders fixed", "game-theory coalitions"),
    ("ParetoCoalitionResistant", "Dovetail.StrategicGame.ParetoCoalitionResistant", GAMES,
     "No coalition deviation is a weak gain for all members and strict for one.",
     "every coalition, outsiders fixed", "game-theory coalitions infra"),
    ("TransferableCoalitionResistant", "Dovetail.StrategicGame.TransferableCoalitionResistant", GAMES,
     "No coalition of size <= k raises its summed utility (side transfers allowed).",
     "coalitions of size <= k, outsiders fixed", "game-theory coalitions infra"),
    ("CoalitionModel.NoParetoGain", "Dovetail.CoalitionModel.NoParetoGain", GAMES,
     "No Pareto gain under arbitrary (correlated, stateful) coalition deviations of size <= k.",
     "coalitions of size <= k, model-defined deviation space", "game-theory coalitions infra"),
    ("CoalitionModel.NoMemberGain", "Dovetail.CoalitionModel.NoMemberGain", GAMES,
     "Each member's attacked payoff is bounded individually; implies no Pareto or transferable gain.",
     "coalitions of size <= k, model-defined deviation space", "game-theory coalitions infra"),
    ("BayesianGame.ExPostIC", "Dovetail.BayesianGame.ExPostIC", GAMES,
     "The policy is a Nash equilibrium at every realized type profile.", "every type profile",
     "game-theory auction"),
    ("OperationalContext.MemoryNash", "Dovetail.OperationalContext.MemoryNash",
     "Dovetail.OperationalContext",
     "Operational epsilon-Nash against private-memory randomized deviations (behind Model.Incentive).",
     "every player, memory type and attack, admitted environments", "game-theory model"),

    # refinement
    ("ServiceRefinement", "Dovetail.Protocol.ServiceRefinement", "Dovetail.Protocol.Refinement",
     "A concrete service simulates an abstract one call by call with equal reply laws.",
     "every call on the shared interface", "refinement auction"),
    ("OpenRefinement", "Dovetail.Protocol.OpenRefinement", "Dovetail.Protocol.OpenRefinement",
     "Every concrete call, including extra ports, maps to an abstract program with equal law.",
     "every concrete client program, with all retained results", "refinement data-access"),
    ("StutteringSimulation", "Dovetail.StutteringSimulation", "Dovetail.Refinement.Stuttering",
     "Simulation allowing internal steps; with progress it transports liveness, not only safety.",
     "every concrete execution", "refinement"),
]

PROPERTIES: tuple[Property, ...] = tuple(
    Property(name=name, lean=lean, module=module, meaning=meaning, scope=scope, families=fams.split())
    for name, lean, module, meaning, scope, fams in _ROWS)
BY_LEAN: dict[str, Property] = {p.lean: p for p in PROPERTIES}


def properties(family: str = "") -> list[Property]:
    """The vocabulary, optionally filtered by a family tag (case-insensitive)."""
    family = family.strip().lower()
    return [p for p in PROPERTIES if not family or family in p.families]


def families() -> list[str]:
    return sorted({f for p in PROPERTIES for f in p.families})
