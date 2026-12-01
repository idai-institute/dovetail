"""A reproducible research revision followed by a separately approved supported runtime."""
from __future__ import annotations

from .errors import require

AGREEMENT = ("∀ (issued : Fin 3 → String → Prop) (a b : String) (honest : Fin 3), "
             "(∀ x y, issued honest x → issued honest y → x = y) → "
             "(∀ n, issued n a) → (∀ n, issued n b) → a = b")
PROOF = "by\n  intro issued a b honest unique left right\n  exact unique a b (left honest) (right honest)"
BOUNDARY = ("The research proof establishes a quorum inequality and conditional agreement of unanimous certificates. "
            "It does not prove liveness or compile a new network protocol. Deployment separately approves and builds "
            "voting-unanimous-v1: public plurality ballots with unanimous certification, not unanimous choice.")


def requirements(quorum):
    return [{"id": "quorum", "description": "Quorum overlap exceeds the assumed faulty-set bound.",
             "declaration": "Dovetail.Generated.Candidate.quorum", "formal_statement": f"2 * {quorum} > 3 + 1"},
            {"id": "agreement", "description": "One non-equivocating signer makes unanimous certificates agree.",
             "declaration": "Dovetail.Generated.Candidate.agreement", "formal_statement": AGREEMENT}]


def source():
    return ("import Dovetail.Generated.Requirements\nset_option autoImplicit false\n"
            "namespace Dovetail.Generated.Candidate\n"
            "/-- Three signatures among three nodes overlap beyond one faulty node. -/\n"
            "theorem quorum : Dovetail.Generated.Requirements.r0 := by decide\n"
            "/-- Unanimous certificates agree if one signer never signs different roots. -/\n"
            "theorem agreement : Dovetail.Generated.Requirements.r1 := " + PROOF + "\n"
            "end Dovetail.Generated.Candidate\n")


def advance(node, state, call, event):
    research = state.setdefault("research", {"stage": "baseline", "jobs": {}, "boundary": BOUNDARY})
    stage = research["stage"]
    if stage == "proved":
        return True
    found = node.invoke("identity.show", {"identity": "alice"})
    identity = found["result"] if found["ok"] else call(node, "identity.create", identity="alice")
    found = node.invoke("project.show", {"project": "research"})
    if found["ok"]:
        project = found["result"]
    else:
        profile = call(node, "profiles.show", profile="consensus-research-v1")
        project = call(node, "project.create", project="research", profile="consensus-research-v1",
                       goal="Three laboratories select their next shared experiment; conflicting certificates must be impossible.",
                       participants=[identity], parameters={"nodes": 3, "faulty": 1, "quorum": 2},
                       requirements=requirements(2), accepted_assumptions=list(profile["assumptions"]))
    if stage == "revised" and project["specification"]["parameters"]["quorum"] != 3:
        project = call(node, "project.revise", project="research", expected_spec_digest=project["spec_digest"],
                       parameters={"nodes": 3, "faulty": 1, "quorum": 3}, requirements=requirements(3))
        event(state, "Revised the research specification to require all three signatures; old approvals cannot authorize this revision.")
    call(node, "requirements.approve", project="research", spec_digest=project["spec_digest"])
    if not project["candidate_digest"]:
        call(node, "candidate.create", project="research")
    if stage == "proof" and stage not in research["jobs"]:
        existing = node.invoke("source.read", {"project": "research", "path": "Candidate.lean"})
        if not existing["ok"] or existing["result"]["content"] != source():
            candidate = call(node, "project.show", project="research")["candidate_digest"]
            call(node, "source.write", project="research", expected_candidate_digest=candidate, path="Candidate.lean", content=source())
    if stage not in research["jobs"]:
        job = call(node, "jobs.submit", project="research", kind="verify" if stage == "proof" else "experiment",
                   idempotency_key="research-demo-" + stage)["job"]
        research["jobs"][stage] = job["id"]
        return False
    job = call(node, "jobs.show", job=research["jobs"][stage])
    research["progress"] = job.get("progress")
    if job.get("interrupted"):
        call(node, "jobs.recover", job=job["id"])
        return False
    if job["state"] == "queued":
        call(node, "jobs.start", job=job["id"])
        return False
    if job["state"] == "running":
        return False
    require(job["state"] == "succeeded", "demo_research_failed", "Inspect the research job before continuing.", job=job["id"], error=job.get("error"))
    if stage == "baseline":
        result = job["result"]["experiment"]
        require(result["status"] == "counterexample", "demo_counterexample_missing", "The initial two-signature rule should admit conflicting certificates.")
        research.update(stage="revised", counterexample=result)
        event(state, "Found conflicting two-signature certificates: only the faulty signer needs to equivocate.")
    elif stage == "revised":
        require(job["result"]["experiment"]["status"] == "exhausted", "demo_exploration_incomplete", "Complete the finite exploration before proving the revised claim.")
        research.update(stage="proof", comparison=call(node, "research.compare", project="research",
                        jobs=[research["jobs"]["baseline"], job["id"]]))
        event(state, "The revised finite certificate search is exhausted; a separate Lean check is still required.")
    else:
        result = job["result"]
        require(not result["deployable"] and result["receipt"]["axes"]["requirements"]["status"] == "passed",
                "demo_research_boundary", "Research evidence must remain separate from deployment authority.")
        research.update(stage="proved", receipt_digest=result["receipt_digest"], spec_digest=project["spec_digest"],
                        candidate_digest=result["receipt"]["candidate_digest"])
        event(state, "The sealed research claims passed. Each participant must now approve and build a separate supported voting deployment.")
    return False


def submit(node, state, call):
    module = "Dovetail/Consensus/ExperimentSelection.lean"
    text = ("import Mathlib.Data.Nat.Basic\n\nset_option autoImplicit false\n\n"
            "namespace Dovetail.Consensus.ExperimentSelection\n\n"
            "/-- Three signatures among three laboratories overlap beyond one faulty laboratory. -/\n"
            "theorem quorum : 2 * 3 > 3 + 1 := by decide\n\n"
            "/-- Unanimous experiment certificates agree if one signer never signs different roots. -/\n"
            "theorem agreement : " + AGREEMENT + " := " + PROOF + "\n\n"
            "end Dovetail.Consensus.ExperimentSelection\n")
    submission = call(node, "library.submit", entry={"id": "three-lab-experiment-selection", "kind": "proof",
        "title": "Three-laboratory experiment selection", "meaning": "All three laboratories certify the same public plurality tally under one non-equivocating signer; ties choose the first option.",
        "boundary": BOUNDARY + " The proposed module must be checked again after namespace translation and library integration.",
        "lean": [{"name": "Dovetail.Consensus.ExperimentSelection.agreement", "module": module},
                 {"name": "Dovetail.Consensus.ExperimentSelection.quorum", "module": module},
                 {"name": "Dovetail.Consensus.UnanimousBallot.tally_valid", "module": "Dovetail/Consensus/UnanimousBallot.lean"},
                 {"name": "Dovetail.Consensus.UnanimousBallot.tally_tie_break", "module": "Dovetail/Consensus/UnanimousBallot.lean"}]},
        files={module: text}, rationale="Reproduce the two-signature counterexample, revise to unanimous certification, check the sealed research claims, then separately deploy the supported three-lab ballot runtime. Research receipt: " + state["research"]["receipt_digest"] + ". Deployment certificate: " + state["certificate"]["certificate_digest"] + ".")
    prepared = call(node, "library.prepare", submission=submission["submission"])
    return {key: prepared[key] for key in ("submission", "state", "commit", "branch", "verification", "boundary", "required_checks")}
