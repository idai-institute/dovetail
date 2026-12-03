"""Real isolated compilation must satisfy separately sealed research requirements."""
from __future__ import annotations

import os
import time

import pytest

from pxc.dovetail.service import Service

pytestmark = pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="requires serial bounded Lean workers")


def call(service, tool, **arguments):
    value = service.invoke(tool, arguments)
    assert value["ok"], value
    return value["result"]


def finish(service, job):
    deadline = time.monotonic() + 180
    call(service, "jobs.start", job=job)
    while True:
        value = call(service, "jobs.show", job=job)
        if value["state"] not in {"queued", "running"}:
            return value
        assert time.monotonic() < deadline, value
        time.sleep(0.25)


@pytest.mark.parametrize("body,success", [
    ("theorem quorum : Dovetail.Generated.Requirements.r0 := by decide", True),
    ("theorem quorum : True := .intro", False),
    ("theorem quorum : Dovetail.Generated.Requirements.r0 := by sorry", False),
], ids=["sealed-claim", "wrong-claim", "sorry-rejected"])
def test_authored_claim_is_checked_against_sealed_meaning(tmp_path, body, success):
    service = Service(tmp_path / "researcher", "researcher")
    try:
        identity = call(service, "identity.create", identity="researcher")
        profile = call(service, "profiles.show", profile="consensus-research-v1")
        project = call(service, "project.create", project="research", goal="Compare quorum choices.",
                       profile="consensus-research-v1", participants=[identity], accepted_assumptions=list(profile["assumptions"]),
                       requirements=[{"id": "quorum", "description": "Quorum overlap exceeds the faulty-set bound.",
                           "declaration": "Dovetail.Generated.Candidate.quorum", "formal_statement": "2 * 3 > 4 + 1"}])
        call(service, "requirements.approve", project="research", spec_digest=project["spec_digest"])
        candidate = call(service, "candidate.create", project="research")
        source = ('import Dovetail.Generated.Requirements\n'
                  '#eval IO.FS.writeFile "/work/compiler-side-effect" "temporary only"\n'
                  'namespace Dovetail.Generated.Candidate\n/-- The candidate claim. -/\n' + body +
                  '\nend Dovetail.Generated.Candidate\n')
        call(service, "source.write", project="research", expected_candidate_digest=candidate["candidate_digest"],
             path="Candidate.lean", content=source)
        job = call(service, "jobs.submit", project="research", kind="verify", idempotency_key="claim")["job"]["id"]
        result = finish(service, job)
        assert (result["state"] == "succeeded") == success, result
        assert not list(service.store.home.rglob("compiler-side-effect"))
        if success:
            receipt = result["result"]["receipt"]
            assert receipt["axes"]["requirements"]["status"] == "passed"
            assert receipt["axes"]["kernel"]["status"] == "passed"
            assert not result["result"]["deployable"]
        else:
            assert result["result"] is None
            log = service.store.get(result["error"]["details"]["log"])
            assert ("sorryAx" if "sorry" in body else "type mismatch") in log["stderr"], log
    finally:
        service.close()
