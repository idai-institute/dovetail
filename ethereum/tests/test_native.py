"""Actual checker rejection tests; opt in under the repository's proof limiter."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess

import pytest

ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.skipif(os.environ.get("DOVETAIL_EVM_CHECKS") != "1",
                                reason="requires a built native checker and a bounded proof invocation")


@pytest.fixture(scope="module")
def environment():
    result = subprocess.run(["lake", "env", "python3", "-c",
        "import json,os; print(json.dumps({k:os.environ[k] for k in ['LEAN_PATH','LEAN_SYSROOT','PATH']}))"],
        cwd=ROOT, capture_output=True, text=True, timeout=30, check=True)
    return {**os.environ, **json.loads(result.stdout)}


def invoke(environment, *arguments):
    return subprocess.run([str(ROOT / ".lake/build/bin/dovetail-evm-audit"), *arguments],
                          cwd=ROOT, env=environment, capture_output=True, text=True, timeout=120)


def test_runtime_binding_accepts_exact_bytes_and_rejects_any_change(environment):
    runtime = (ROOT / "artifacts/runtime.hex").read_text().strip()
    result = invoke(environment, "--bind-runtime", "DovetailEthereum.Ballot.Entry", runtime)
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["bytes"] == len(runtime) // 2
    changed = runtime[:-2] + ("01" if runtime[-2:] == "00" else "00")
    for code in (changed, runtime[:-2], runtime + "00", runtime.upper(), "", "a", "zz"):
        result = invoke(environment, "--bind-runtime", "DovetailEthereum.Ballot.Entry", code)
        assert result.returncode != 0, code
        assert '"status":"runtime-bound"' not in result.stdout


@pytest.mark.parametrize("name", ["Other.Audit", "DovetailEthereum../escape", "DovetailEthereum..Audit", ""])
def test_scope_and_module_paths_are_rejected(environment, name):
    assert invoke(environment, "--single", name).returncode != 0


def test_extra_axioms_require_and_fail_the_separate_audit(environment, tmp_path):
    target = tmp_path / "DovetailEthereum/Untrusted"
    target.parent.mkdir()
    target.with_suffix(".lean").write_text(
        "namespace DovetailEthereum.Untrusted\naxiom falseClaim : False\nend DovetailEthereum.Untrusted\n")
    compiled = subprocess.run([str(Path(environment["LEAN_SYSROOT"]) / "bin/lean"),
                               str(target.with_suffix(".lean")), "-o", str(target.with_suffix(".olean"))],
                              cwd=tmp_path, env=environment, capture_output=True, text=True, timeout=120)
    assert compiled.returncode == 0, compiled.stderr + compiled.stdout
    environment = {**environment, "LEAN_PATH": str(tmp_path) + ":" + environment["LEAN_PATH"]}
    replay = invoke(environment, "--single", "DovetailEthereum.Untrusted")
    assert replay.returncode == 0, replay.stderr
    assert json.loads(replay.stdout)["axioms_require_audit"] is True
    audited = invoke(environment, "--axioms", "DovetailEthereum.Untrusted")
    assert audited.returncode != 0 and "unexpected axiom" in audited.stderr


def test_kernel_replay_rejects_a_well_named_but_invalid_stored_proof(environment, tmp_path):
    target = tmp_path / "DovetailEthereum/Unchecked"
    target.parent.mkdir()
    target.with_suffix(".lean").write_text('''import Lean
open Lean Elab Command Meta
namespace DovetailEthereum.Unchecked
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  addDecl (.thmDecl {
    name := `DovetailEthereum.Unchecked.forged
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro })
end DovetailEthereum.Unchecked
''')
    compiled = subprocess.run([str(Path(environment["LEAN_SYSROOT"]) / "bin/lean"),
                               str(target.with_suffix(".lean")), "-o", str(target.with_suffix(".olean"))],
                              cwd=tmp_path, env=environment, capture_output=True, text=True, timeout=120)
    assert compiled.returncode == 0, compiled.stderr + compiled.stdout
    environment = {**environment, "LEAN_PATH": str(tmp_path) + ":" + environment["LEAN_PATH"]}
    result = invoke(environment, "--single", "DovetailEthereum.Unchecked")
    assert result.returncode != 0 and "Kernel replay rejected" in result.stderr
