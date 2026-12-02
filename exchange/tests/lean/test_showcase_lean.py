"""Compile the actual authored showcase templates, including their dependent certificate proofs."""
import json

import pytest

from pxc.agents.backends.scripted import substitute
from pxc.core.config import PROJECT_ROOT
from pxc.core.lean_api import candidate_module, module_path, spec_module
from pxc.lean import LeanToolkit

pytestmark = pytest.mark.lean


@pytest.mark.parametrize("version,request_script,proposal,step", [
    (1, "kickoff", "posed", 4), (2, "review_decided.1", "countered", 1),
])
def test_authored_showcase_certificates_compile(tmp_path, version, request_script, proposal, step):
    root = PROJECT_ROOT / "demo/scenarios/benchmark"
    specification = spec_module("showcase_client", "ng_112233aabbcc", version)
    candidate = candidate_module("showcase_provider", "ng_112233aabbcc", version)
    source = json.loads((root / "client" / (request_script + ".json")).read_text())["steps"][1]["args"]["lean_text"]
    source = substitute(source, {"draft": {"module": specification}, "neg": {"counter_spec": {"module": specification}}})
    kit = LeanToolkit(receipts_dir=tmp_path / "receipts")
    kit.materialize("showcase_client", "Requests", {module_path(specification): source})
    compiled = kit.compile(specification)
    assert compiled.ok, compiled.diagnostics
    files = json.loads((root / "provider" / (proposal + ".json")).read_text())["steps"][step]["args"]["files"]
    files = substitute(files, {"req": {"requests": [{"spec_module": specification, "candidate_module": candidate,
                        "candidate_path": module_path(candidate), "candidate_stem": module_path(candidate)[:-5]}]}})
    kit.materialize("showcase_provider", "Candidates", files)
    compiled = kit.compile(candidate)
    assert compiled.ok, compiled.diagnostics
