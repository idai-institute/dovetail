"""Fast tests of the Lean toolkit (no Lean): allowlists, locking, command construction,
report parsing against recorded real Dovetail reports, workspace sync, timeouts."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from pxc.core.exec_format import DATA_ACCESS_IO, canonical_entrypoint, entrypoint_path

from pxc.core.clock import FakeClock
from pxc.core.digest import digest
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.lean_api import LeanError, candidate_module, module_path, spec_module
from pxc.core.models import ExecutableBuild, Package, PackageIO, SealResult
from pxc.lean import native, native_cache, runner, toolkit as toolkit_module, workspace as workspace_module
from pxc.lean.lock import LOCK_NAME, workspace_lock
from pxc.lean.runner import Completed
from pxc.lean.toolkit import LeanToolkit, filter_build_output

DATA = Path(__file__).parent / "data"
NEG = "ng_00000000c0de"


def fake_workspace(tmp_path: Path) -> Path:
    ws = tmp_path / "dovetail"
    (ws / "scripts").mkdir(parents=True)
    (ws / "scripts" / "resource_limited_run.py").write_text("# stub\n")
    (ws / ".lake" / "build" / "bin").mkdir(parents=True)
    (ws / ".lake" / "build" / "bin" / "dovetail-audit").write_text("")
    return ws


@pytest.fixture
def ws(tmp_path):
    return fake_workspace(tmp_path)


@pytest.fixture
def kit(ws, tmp_path):
    return LeanToolkit(ws, tmp_path / "receipts", FakeClock())


class Recorder:
    """Stands in for `runner.run`: records argv and returns scripted results."""

    def __init__(self, results=None):
        self.calls: list[dict] = []
        self.results = list(results or [])

    def __call__(self, argv, cwd, timeout_s, stdin=None, env=None, log_path=None):
        self.calls.append({"argv": argv, "cwd": cwd, "timeout_s": timeout_s, "stdin": stdin,
                           "env": env, "log_path": log_path})
        result = self.results.pop(0) if self.results else Completed(argv, 0, "", "", 0.1)
        if callable(result):
            result = result(argv)
        if log_path is not None:
            Path(log_path).parent.mkdir(parents=True, exist_ok=True)
            Path(log_path).write_text("log\n")
            result.log_path = str(log_path)
        return result


def limited(*command):
    return [sys.executable, "scripts/resource_limited_run.py", "--", *command]


CASES = [
    ({"Dovetail/Exchange/Requests/alice/N1V1.lean": "x"}, "Requests", True),
    ({"Dovetail/Exchange/Requests/alice/sub/Helper.lean": "x"}, "Requests", True),
    ({"Dovetail/Exchange/Requests/bob/N1V1.lean": "x"}, "Requests", False),
    ({"Dovetail/Exchange/Candidates/alice/N1R1.lean": "x"}, "Requests", False),
    ({"Dovetail/Exchange/Requests/alice/../bob/N1V1.lean": "x"}, "Requests", False),
    ({"Dovetail/Exchange/Requests/alice/notes.txt": "x"}, "Requests", False),
    ({"/abs/Dovetail/Exchange/Requests/alice/N1V1.lean": "x"}, "Requests", False),
    ({"Dovetail/Exchange/Requests/alice2/N1V1.lean": "x"}, "Requests", False),
    ({"Dovetail/Protocol/Verification.lean": "x"}, "Requests", False),
]


@pytest.mark.parametrize("files,area,allowed", CASES)
def test_materialize_allowlist_matches_fake(kit, tmp_path, files, area, allowed):
    fake = FakeLeanToolkit(tmp_path / "fake")
    outcomes = []
    for impl in (kit, fake):
        try:
            impl.materialize("alice", area, files)
            outcomes.append(True)
        except LeanError:
            outcomes.append(False)
    assert outcomes == [allowed, allowed]


def test_materialize_writes_nothing_when_one_path_is_bad(kit, ws):
    with pytest.raises(LeanError):
        kit.materialize("alice", "Requests", {"Dovetail/Exchange/Requests/alice/A.lean": "ok",
                                              "Dovetail/Exchange/Requests/bob/B.lean": "no"})
    assert not (ws / "Dovetail/Exchange/Requests/alice/A.lean").exists()
    paths = kit.materialize("alice", "Requests", {"Dovetail/Exchange/Requests/alice/A.lean": "abc"})
    assert paths == [ws / "Dovetail/Exchange/Requests/alice/A.lean"] and paths[0].read_text() == "abc"


def test_materialize_rejects_symlink_escape(kit, ws, tmp_path):
    area = ws / "Dovetail/Exchange/Requests/alice"
    area.mkdir(parents=True)
    (tmp_path / "outside").mkdir()
    (area / "link").symlink_to(tmp_path / "outside")
    with pytest.raises(LeanError):
        kit.materialize("alice", "Requests", {"Dovetail/Exchange/Requests/alice/link/X.lean": "x"})


def test_lock_is_reentrant_and_excludes_other_processes(ws):
    probe = ("import fcntl, os, sys\nfd = os.open(sys.argv[1], os.O_RDWR | os.O_CREAT)\n"
             "try:\n    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)\n    print('free')\n"
             "except BlockingIOError:\n    print('held')\n")
    path = str(ws / LOCK_NAME)

    def other() -> str:
        return subprocess.run([sys.executable, "-c", probe, path], capture_output=True,
                              text=True).stdout.strip()

    with workspace_lock(ws):
        with workspace_lock(ws):
            assert other() == "held"
        assert other() == "held"
    assert other() == "free"


def test_compile_runs_lake_build_through_limiter(kit, ws, monkeypatch):
    module = spec_module("alice", NEG, 1)
    (ws / module_path(module)).parent.mkdir(parents=True)
    (ws / module_path(module)).write_text("def x := 1\n")
    rec = Recorder([Completed([], 0, f"✔ [1/1] Built {module}\nBuild completed successfully.\n", "", 1.5)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    result = kit.compile(module, timeout_s=77)
    assert result.ok and result.duration_s == 1.5
    assert rec.calls[0]["argv"] == limited("lake", "build", module)
    assert rec.calls[0]["cwd"] == ws.resolve() and rec.calls[0]["timeout_s"] == 77
    assert "Built" in result.diagnostics


@pytest.mark.parametrize("quoted", ["'sorry'", "`sorry`"])
def test_compile_flags_sorry_and_missing_file(kit, ws, monkeypatch, quoted):
    module = candidate_module("bob", NEG, 1)
    assert not kit.compile(module).ok
    (ws / module_path(module)).parent.mkdir(parents=True)
    (ws / module_path(module)).write_text("theorem t : False := sorry\n")
    out = f"⚠ [1/1] Built {module}\nwarning: ././{module_path(module)}:1:8: declaration uses {quoted}\n"
    monkeypatch.setattr(toolkit_module, "run", Recorder([Completed([], 0, out, "", 1.0)]))
    result = kit.compile(module)
    assert not result.ok and "sorry" in result.diagnostics


def test_compile_rejects_non_dovetail_module(kit):
    with pytest.raises(LeanError):
        kit.compile("Mathlib.Logic.Basic")
    with pytest.raises(LeanError):
        kit.compile("Dovetail.Exchange.Requests.alice.N1V1; rm -rf /")


def test_seal_spec_command_and_parsing(kit, tmp_path, monkeypatch):
    out = tmp_path / "seals" / "spec.json"
    sealed = {"schema": "dovetail-specification-v1", "module": "Dovetail.X", "declaration": "Dovetail.X.s",
              "modules": {"Dovetail.X": {"source": "a" * 64, "compiled": "b" * 64},
                          "Dovetail.Core": {"source": "c" * 64, "compiled": "d" * 64}},
              "foundations": {}}
    body = json.dumps(sealed, indent=2) + "\n"

    def write_seal(argv):
        Path(argv[-1]).write_text(body)
        import hashlib
        sha = hashlib.sha256(body.encode()).hexdigest()
        return Completed(argv, 0, json.dumps({"specification": argv[-1], "sha256": sha,
                                              "local_modules": 2}) + "\n", "Build limits: ...", 20.0)

    rec = Recorder([write_seal])
    monkeypatch.setattr(toolkit_module, "run", rec)
    result = kit.seal_spec("Dovetail.X", "Dovetail.X.s", out)
    assert rec.calls[0]["argv"] == limited(sys.executable, "scripts/specification.py", "Dovetail.X",
                                           "Dovetail.X.s", str(out.resolve()))
    assert result.local_modules == ["Dovetail.Core", "Dovetail.X"]
    assert result.path == str(out.resolve()) and len(result.sha256) == 64
    assert list((kit.receipts_dir / "seals").glob("*.json"))
    with pytest.raises(LeanError):
        kit.seal_spec("Dovetail.X", "Dovetail.X.s", out)


def test_seal_spec_failure_raises(kit, tmp_path, monkeypatch):
    monkeypatch.setattr(toolkit_module, "run",
                        Recorder([Completed([], 1, "", "ValueError: Specification failed kernel replay", 3.0)]))
    with pytest.raises(LeanError, match="kernel replay"):
        kit.seal_spec("Dovetail.X", "Dovetail.X.s", tmp_path / "s.json")


def test_run_entrypoint_builds_local_imports_then_runs(kit, ws, monkeypatch):
    entry = "Dovetail/Exchange/Candidates/bob/N1R1Exec.lean"
    (ws / entry).parent.mkdir(parents=True)
    (ws / entry).write_text("import Dovetail.Exchange.Candidates.bob.N1R1\nimport Lean.Data.Json\n"
                            "import Dovetail.Exchange.DataAccess.Exec\n\ndef main : IO Unit := pure ()\n")
    rec = Recorder([Completed([], 0, "", "", 2.0),
                    Completed([], 0, '{"answers": []}\n', "Build limits: 2048 MiB total, no swap, 200% CPU; "
                              "LEAN_NUM_THREADS=1\n", 3.0)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    result = kit.run_entrypoint(entry, '{"dataset": []}', timeout_s=9, env={"X": "1"})
    assert rec.calls[0]["argv"] == limited("lake", "build", "Dovetail.Exchange.Candidates.bob.N1R1",
                                           "Dovetail.Exchange.DataAccess.Exec")
    assert rec.calls[1]["argv"] == limited("lake", "env", "lean", "--run", entry)
    assert rec.calls[1]["stdin"] == '{"dataset": []}' and rec.calls[1]["env"] == {"X": "1"}
    assert result.ok and result.stdout.strip() == '{"answers": []}' and result.stderr == ""


def test_run_entrypoint_rejects_bad_paths(kit):
    for bad in ("../x.lean", "/etc/x.lean", "Dovetail/x.txt"):
        with pytest.raises(LeanError):
            kit.run_entrypoint(bad, "")
    assert not kit.run_entrypoint("Dovetail/Exchange/Candidates/bob/Missing.lean", "").ok


SPEC_DECL = "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification"


def make_package(ws: Path, module: str | None = None, entry_text: str | None = None) -> Package:
    module = module or candidate_module("bob", NEG, 1)
    entry = entrypoint_path(module)
    files = {module_path(module): "import Dovetail.Exchange.Requests.alice.N00000000c0deV1\n",
             entry: entry_text if entry_text is not None else canonical_entrypoint(module, SPEC_DECL)}
    return Package(files=files, entrypoint=entry, io=PackageIO.model_validate(DATA_ACCESS_IO),
                   manifest={"schema": "dovetail-verification-v1", "module": module,
                             "bundle": module + ".bundle", "certificate": module + ".certificate",
                             "assumptions": []})


def make_seal(tmp_path: Path, declaration: str) -> SealResult:
    import hashlib
    path = tmp_path / "seal.json"
    path.write_text('{"schema": "dovetail-specification-v1"}\n')
    return SealResult(module=declaration.rsplit(".", 1)[0], declaration=declaration, path=str(path),
                      sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def recorded_report(package: Package, seal: SealResult) -> dict:
    report = json.loads((DATA / "report_verified.json").read_text())
    report.update(module=package.manifest["module"], bundle=package.manifest["bundle"],
                  certificate=package.manifest["certificate"], specification=seal.declaration,
                  specification_sha256=seal.sha256)
    return report


def test_check_request_satisfied_from_recorded_report(kit, ws, tmp_path, monkeypatch):
    package = make_package(ws)
    seal = make_seal(tmp_path, "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification")
    report = recorded_report(package, seal)
    rec = Recorder([Completed([], 0, json.dumps(report), "Build limits: ...", 34.9),
                    Completed([], 0, "Build completed successfully.", "", 3.0)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    receipt = kit.check_request(package, digest(package), seal, "s" * 64, timeout_s=123)
    assert receipt.ok and receipt.request_satisfied and receipt.error is None
    assert receipt.package_sha256 == digest(package) and receipt.spec_seal_sha256 == seal.sha256
    assert receipt.spec_source_sha256 == "s" * 64 and receipt.report == report | {"executor_format": "satisfied"}
    check = rec.calls[1]["argv"]
    assert check[-2] == "build" and check[-1].startswith("Dovetail.Exchange.FormatChecks.C")
    assert not list((ws / "Dovetail" / "Exchange" / "FormatChecks").glob("*.lean"))
    argv = rec.calls[0]["argv"]
    manifest = argv[argv.index("check-request") + 1]
    assert argv == limited(sys.executable, "scripts/dovetail.py", "check-request", manifest,
                           "--specification", str(Path(seal.path).resolve()),
                           "--specification-sha256", seal.sha256, "--json", "--model-only")
    assert json.loads(Path(manifest).read_text()) == package.manifest
    assert rec.calls[0]["timeout_s"] == 123
    for rel, text in package.files.items():
        assert (ws / rel).read_text() == text
    stored = json.loads((Path(manifest).parent / "receipt.json").read_text())
    assert stored["ok"] is True and stored["package_sha256"] == digest(package)


def test_check_request_refuses_a_handwritten_entrypoint(kit, ws, tmp_path, monkeypatch):
    package = make_package(ws, entry_text="def main : IO UInt32 := pure 0\n")
    seal = make_seal(tmp_path, SPEC_DECL)
    rec = Recorder([Completed([], 0, json.dumps(recorded_report(package, seal)), "", 1.0)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    receipt = kit.check_request(package, digest(package), seal, "s" * 64)
    assert not receipt.ok and "not the canonical one" in receipt.error and len(rec.calls) == 1


def test_check_request_refuses_a_spec_off_the_executor_format(kit, ws, tmp_path, monkeypatch):
    package = make_package(ws)
    seal = make_seal(tmp_path, SPEC_DECL)
    rec = Recorder([Completed([], 0, json.dumps(recorded_report(package, seal)), "", 1.0),
                    Completed([], 1, "error: application type mismatch", "", 2.0)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    receipt = kit.check_request(package, digest(package), seal, "s" * 64)
    assert not receipt.ok and "executor's data format" in receipt.error
    assert receipt.report["executor_format"] == "violated"


@pytest.mark.parametrize("mutation,expect", [
    ({"request_satisfied": False}, "request_satisfied"),
    ({"specification_status": "self-declared"}, "specification_status"),
    ({"specification_sha256": "0" * 64}, "specification_sha256"),
    ({"bundle": "Dovetail.Other.bundle"}, "bundle"),
    ({"proof_body_status": "not-replayed"}, "proof_body_status"),
    ({"status": "inspected"}, "inspected"),
])
def test_check_request_refuses_weaker_reports(kit, ws, tmp_path, monkeypatch, mutation, expect):
    package = make_package(ws)
    seal = make_seal(tmp_path, "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification")
    report = recorded_report(package, seal) | mutation
    monkeypatch.setattr(toolkit_module, "run", Recorder([Completed([], 0, json.dumps(report), "", 1.0)]))
    receipt = kit.check_request(package, digest(package), seal, "s" * 64)
    assert not receipt.ok and not receipt.request_satisfied and expect in receipt.error


@pytest.mark.parametrize("name,fragment", [("modelswap", "do not match the trusted specification"),
                                           ("leaky", "sorryAx")])
def test_check_request_failed_reports(kit, ws, tmp_path, monkeypatch, name, fragment):
    package = make_package(ws)
    seal = make_seal(tmp_path, "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification")
    failed = (DATA / f"report_{name}.json").read_text()
    monkeypatch.setattr(toolkit_module, "run", Recorder([Completed([], 1, failed, "", 12.0)]))
    receipt = kit.check_request(package, digest(package), seal, "s" * 64)
    assert not receipt.ok and fragment in receipt.error and receipt.report["status"] == "failed"


def test_check_request_refuses_before_running_lean(kit, ws, tmp_path, monkeypatch):
    rec = Recorder()
    monkeypatch.setattr(toolkit_module, "run", rec)
    seal = make_seal(tmp_path, "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification")
    package = make_package(ws)
    cases = {
        "digest": (package, "0" * 64, seal),
        "seal": (package, digest(package), seal.model_copy(update={"sha256": "1" * 64})),
    }
    outside = package.model_copy(update={"files": {**package.files, "Dovetail/Exchange/Requests/alice/X.lean": ""}})
    cases["outside"] = (outside, digest(outside), seal)
    other = package.model_copy(update={"files": {**package.files, "Dovetail/Exchange/Candidates/carol/X.lean": ""}})
    cases["other provider"] = (other, digest(other), seal)
    foreign =package.model_copy(update={"manifest": {**package.manifest, "module": "Dovetail.Requests.BinarySurvey"}})
    cases["module"] = (foreign, digest(foreign), seal)
    for name, (pkg, sha, sl) in cases.items():
        receipt = kit.check_request(pkg, sha, sl, "s" * 64)
        assert not receipt.ok and receipt.error, name
    assert rec.calls == []


def test_check_request_timeout_is_a_failed_receipt(kit, ws, tmp_path, monkeypatch):
    package = make_package(ws)
    seal = make_seal(tmp_path, "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification")
    monkeypatch.setattr(toolkit_module, "run", Recorder([Completed([], None, "", "", 5.0, timed_out=True)]))
    receipt = kit.check_request(package, digest(package), seal, "s" * 64, timeout_s=5)
    assert not receipt.ok and "timed out" in receipt.error


def test_filter_build_output_keeps_our_lines_and_errors():
    raw = ("Build limits: 2048 MiB total, no swap, 200% CPU; LEAN_NUM_THREADS=1\n"
           "⚠ [4545/4726] Replayed Dovetail.KernelArena\nwarning: ././././Dovetail/KernelArena.lean:59:0: unused\n"
           "✖ [2366/2366] Building Dovetail.Exchange.Candidates.bob.N1R1\n"
           "trace: .> LEAN_PATH=/very/long lean ...\n"
           "error: ././././Dovetail/Exchange/Candidates/bob/N1R1.lean:3:2: unknown identifier 'x'\n"
           "error: build failed\n")
    out = filter_build_output(raw)
    assert "KernelArena" not in out and "LEAN_PATH" not in out and "Build limits" not in out
    assert "unknown identifier 'x'" in out and "error: build failed" in out


def test_runner_timeout_kills_process_group(tmp_path):
    pid_file = tmp_path / "pid"
    start = time.monotonic()
    done = runner.run(["sh", "-c", f"sleep 30 & echo $! > {pid_file}; wait"], cwd=tmp_path, timeout_s=0.2)
    assert done.timed_out and done.returncode is None and time.monotonic() - start < 10
    child = int(pid_file.read_text())

    def alive() -> bool:
        try:
            os.kill(child, 0)
        except ProcessLookupError:
            return False
        stat = Path(f"/proc/{child}/stat")
        try:
            return not (stat.exists() and stat.read_text().split(")")[-1].split()[0] == "Z")
        except (FileNotFoundError, ProcessLookupError):
            return False

    deadline = time.monotonic() + 2
    while alive():
        assert time.monotonic() < deadline, "background child survived the timeout"
        time.sleep(0.02)


def test_runner_feeds_stdin_and_logs(tmp_path):
    done = runner.run([sys.executable, "-c", "import sys; print(sys.stdin.read().upper())"],
                      cwd=tmp_path, timeout_s=30, stdin="secret", log_path=tmp_path / "l.log")
    assert done.ok and done.stdout.strip() == "SECRET"
    assert "secret" not in (tmp_path / "l.log").read_text()


def test_sync_exchange_is_idempotent_and_spares_party_areas(tmp_path):
    sources = tmp_path / "lean"
    ours = sources / "Dovetail/Exchange"
    (ours / "Reference").mkdir(parents=True)
    (ours / "DataAccess.lean").write_text("a")
    (ours / "Reference/Projection.lean").write_text("b")
    ws = tmp_path / "ws"
    party = ws / "Dovetail/Exchange/Requests/alice/N1V1.lean"
    party.parent.mkdir(parents=True)
    party.write_text("party")
    first = workspace_module.sync_exchange(ws, sources)
    assert sorted(first["changed"]) == ["Dovetail/Exchange/DataAccess.lean",
                                        "Dovetail/Exchange/Reference/Projection.lean"]
    assert workspace_module.sync_exchange(ws, sources)["changed"] == []
    (ours / "Reference/Projection.lean").unlink()
    (ours / "DataAccess.lean").write_text("a2")
    third = workspace_module.sync_exchange(ws, sources)
    assert third["changed"] == ["Dovetail/Exchange/DataAccess.lean"]
    assert third["removed"] == ["Dovetail/Exchange/Reference/Projection.lean"]
    assert party.read_text() == "party" and (ws / "Dovetail/Exchange/Candidates").is_dir()


def test_repository_lean_sources_are_clean():
    root = Path(__file__).resolve().parents[2] / "lean" / "Dovetail" / "Exchange"
    for path in root.rglob("*.lean"):
        text = path.read_text()
        assert "Requests" not in path.parts and "Candidates" not in path.parts
        if "Fixtures" not in path.parts:
            assert "sorry" not in text, path
            assert "Fixtures" not in "".join(l for l in text.splitlines() if l.startswith("import")), path


@pytest.mark.parametrize("aliased", [False, True])
def test_populate_lake_copies_an_independent_cache(tmp_path, aliased):
    source, ws = tmp_path / "source", tmp_path / "workspace"
    source.mkdir()
    ws.mkdir()
    for name in workspace_module.PINNED_FILES:
        (source / name).write_text("same pin")
        (ws / name).write_text("same pin")
    cache = tmp_path / "cache" if aliased else source / ".lake"
    (cache / "packages/mathlib").mkdir(parents=True)
    artifact = cache / "packages/mathlib/artifact"
    artifact.write_text("original")
    if aliased:
        (source / ".lake").symlink_to(cache, target_is_directory=True)
        (ws / ".lake.partial").symlink_to(cache, target_is_directory=True)
    assert workspace_module.populate_lake(ws, source).startswith("copied from")
    copied = ws / ".lake/packages/mathlib/artifact"
    assert not (ws / ".lake").is_symlink()
    assert not copied.samefile(artifact)
    copied.write_text("changed by a workspace build")
    assert artifact.read_text() == "original"
    assert workspace_module.populate_lake(ws, source) == "present"


def test_populate_lake_rejects_an_existing_shared_cache(tmp_path):
    source, ws = tmp_path / "source", tmp_path / "workspace"
    (source / ".lake/packages/mathlib").mkdir(parents=True)
    ws.mkdir()
    (ws / ".lake").symlink_to(source / ".lake", target_is_directory=True)
    with pytest.raises(workspace_module.SetupError, match="shares the source cache"):
        workspace_module.populate_lake(ws, source)
    assert (source / ".lake/packages/mathlib").is_dir()


def test_populate_lake_rejects_using_the_source_as_a_fresh_workspace(tmp_path):
    with pytest.raises(workspace_module.SetupError, match="shares the source cache"):
        workspace_module.populate_lake(tmp_path, tmp_path)
    assert not (tmp_path / ".lake").exists()


AUDIT_OK = {"status": "verified", "roots": ["main"], "axioms": ["Quot.sound", "Classical.choice", "propext"],
            "reachable": 13836, "core_externs": 212, "core_modules": 2356, "missing_ir": []}
ELF_X86_64 = b"\x7fELF\x02\x01\x01" + bytes(11) + b"\x3e\x00" + bytes(12)


def native_package() -> tuple[Package, str]:
    module = candidate_module("bob", NEG, 1)
    entry = entrypoint_path(module)
    package = Package(files={module_path(module): "def code := 1\n", entry: "def main : IO UInt32 := pure 0\n"},
                      manifest={"schema": "dovetail-verification-v1", "module": module}, entrypoint=entry)
    return package, digest(package)


def native_build(binary: bytes, audit: Completed, shadow: Path | None = None):
    """A Recorder whose `lake build` writes `binary` and the root's `.olean` where Lake puts them, and
    whose `LEAN_PATH` lists `shadow` (a dependency's library directory) first."""
    def build(argv):
        directory = Path(rec.calls[-1]["cwd"])
        path = native.executable(directory)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(binary)
        olean = directory / ".lake/build/lib/lean" / native.root_file(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        olean.write_text("")
        return Completed(argv, 0, "", "", 1.0)

    def search_path(argv):
        own = Path(rec.calls[-1]["cwd"]) / ".lake/build/lib/lean"
        return Completed(argv, 0, "Build limits: x\n" + ":".join(map(str, filter(None, [shadow, own]))) + "\n",
                         "", 0.1)
    rec = Recorder([build, search_path, audit])
    return rec


def test_native_project_requires_the_workspace_and_pins_its_dependencies(ws, tmp_path):
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    (ws / "lake-manifest.json").write_text(json.dumps({"version": "1.2.0", "packagesDir": ".lake/packages",
                                                       "packages": [{"name": "mathlib", "rev": "abc"}]}))
    directory = tmp_path / "exec" / "pkg"
    native.prepare(directory, ws, "def main : IO UInt32 := pure 0\n")
    lakefile = (directory / "lakefile.lean").read_text()
    assert f'require dovetail from "{ws}"' in lakefile and f'packagesDir := "{ws}/.lake/packages"' in lakefile
    assert "lean_exe «pxc-exec» where\n  root := `PxcExec.Main" in lakefile
    pins = json.loads((directory / "lake-manifest.json").read_text())
    assert [p["name"] for p in pins["packages"]] == ["dovetail", "mathlib"]
    assert pins["packages"][1] == {"name": "mathlib", "rev": "abc", "inherited": True}
    assert (directory / "PxcExec/Main.lean").read_text() == "def main : IO UInt32 := pure 0\n"
    assert (directory / "lean-toolchain").read_text() == "leanprover/lean4:v4.34.1\n"
    with pytest.raises(ValueError, match="Lean string"):
        native.lakefile(Path('/tmp/a"b'))


def test_native_audit_accepts_only_a_verified_main_with_standard_axioms(tmp_path):
    assert native.audit_problems(AUDIT_OK) == []
    assert native.audit_problems({**AUDIT_OK, "axioms": [*AUDIT_OK["axioms"], "sorryAx"]}) == [
        "the compiled program depends on non-standard axioms ['sorryAx']"]
    assert native.audit_problems({**AUDIT_OK, "roots": ["other"]})
    assert native.audit_problems({**AUDIT_OK, "status": "failed"})
    assert native.audit_problems({k: v for k, v in AUDIT_OK.items() if k != "axioms"})
    binary = tmp_path / "bin"
    binary.write_bytes(ELF_X86_64)
    assert native.elf_architecture(binary) == "x86_64"
    binary.write_bytes(b"#!/bin/sh\n")
    assert native.elf_architecture(binary) is None


def test_build_executable_builds_then_audits_in_its_own_lake_package(kit, ws, monkeypatch):
    package, sha = native_package()
    rec = native_build(ELF_X86_64, Completed([], 0, "Build limits: x\n" + json.dumps(AUDIT_OK) + "\n", "", 2.0))
    monkeypatch.setattr(toolkit_module, "run", rec)
    monkeypatch.setattr(native, "manifest", lambda workspace: "{}\n")
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")

    build = kit.build_executable(package, sha)
    directory = workspace_module.executables_root(ws) / sha
    limiter = [sys.executable, str(ws / "scripts/resource_limited_run.py"), "--"]
    assert rec.calls[0]["argv"] == [*limiter, "lake", "build", "pxc-exec"] and rec.calls[0]["cwd"] == directory
    assert rec.calls[1]["argv"] == [*limiter, "lake", "env", "printenv", "LEAN_PATH"]
    assert rec.calls[2]["argv"] == [*limiter, "lake", "env", str(ws / ".lake/build/bin/dovetail-audit"),
                                    "--code", "PxcExec.Main", "main"]
    assert build.ok and build.architecture == "x86_64" and build.audit == AUDIT_OK
    assert build.sha256 == hashlib.sha256(ELF_X86_64).hexdigest()
    assert (directory / "PxcExec/Main.lean").read_text() == package.files[package.entrypoint]
    assert all((ws / rel).read_text() == text for rel, text in package.files.items())


@pytest.mark.parametrize("audit,reason", [
    (Completed([], 0, json.dumps({**AUDIT_OK, "axioms": ["sorryAx"]}), "", 1.0), "non-standard axioms"),
    (Completed([], 1, "", "Main.evil: implemented_by replacement Main.impl crosses the Lean core boundary", 1.0),
     "crosses the Lean core boundary"),
])
def test_build_executable_rejects_a_failing_audit(kit, ws, monkeypatch, audit, reason):
    package, sha = native_package()
    monkeypatch.setattr(toolkit_module, "run", native_build(ELF_X86_64, audit))
    monkeypatch.setattr(native, "manifest", lambda workspace: "{}\n")
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    build = kit.build_executable(package, sha)
    assert not build.ok and build.path is None and reason in build.diagnostics


def test_build_executable_refuses_a_root_shadowed_by_a_dependency(kit, ws, tmp_path, monkeypatch):
    """A dependency's module with the root's name would be audited instead (Duper ships `Main`)."""
    package, sha = native_package()
    shadow = tmp_path / "dependency-lib"
    (shadow / native.root_file(".olean")).parent.mkdir(parents=True)
    (shadow / native.root_file(".olean")).write_text("")
    rec = native_build(ELF_X86_64, Completed([], 0, json.dumps(AUDIT_OK), "", 1.0), shadow)
    monkeypatch.setattr(toolkit_module, "run", rec)
    monkeypatch.setattr(native, "manifest", lambda workspace: "{}\n")
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    build = kit.build_executable(package, sha)
    assert not build.ok and "not to this build" in build.diagnostics and len(rec.calls) == 2


def test_build_executable_refuses_a_package_that_is_not_the_agreed_one(kit, monkeypatch):
    package, sha = native_package()
    monkeypatch.setattr(toolkit_module, "run", Recorder())
    assert "digest" in kit.build_executable(package, "0" * 64).diagnostics
    outside = package.model_copy(update={"files": {**package.files, "Dovetail/Evil.lean": "x"}})
    assert "outside" in kit.build_executable(outside, digest(outside)).diagnostics


def test_run_executable_runs_only_the_audited_binary(kit, ws, tmp_path, monkeypatch):
    binary = tmp_path / "pxc-exec"
    binary.write_bytes(ELF_X86_64)
    package, sha = native_package()
    build = ExecutableBuild(ok=True, package_sha256=sha, entrypoint=package.entrypoint, path=str(binary),
                            sha256=hashlib.sha256(ELF_X86_64).hexdigest(), architecture="x86_64")
    rec = Recorder([Completed([], 0, '{"bundle": [2]}\n', "", 0.2)])
    monkeypatch.setattr(toolkit_module, "run", rec)
    result = kit.run_executable(build, '{"bid": []}', timeout_s=5)
    assert result.ok and rec.calls[0]["argv"] == limited(str(binary)) and rec.calls[0]["stdin"] == '{"bid": []}'

    binary.write_bytes(ELF_X86_64 + b"patched")
    refused = kit.run_executable(build, "{}")
    assert not refused.ok and "not the audited binary" in refused.stderr and len(rec.calls) == 1


@pytest.fixture
def cached_native(kit, ws, monkeypatch):
    monkeypatch.setattr(native_cache.platform, "machine", lambda: "x86_64")
    compiler = ws / "compiler"
    compiler.write_text("compiler and runtime")
    monkeypatch.setattr(native_cache, "toolchain", lambda workspace: [compiler])
    monkeypatch.delenv("LEAN_PATH", raising=False)
    monkeypatch.delenv("LEAN_SRC_PATH", raising=False)
    monkeypatch.delenv("LEAN_SYSROOT", raising=False)
    monkeypatch.delenv("ELAN_TOOLCHAIN", raising=False)
    monkeypatch.delenv("LD_LIBRARY_PATH", raising=False)
    monkeypatch.delenv("LD_PRELOAD", raising=False)
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    (ws / "lakefile.lean").write_text("import Lake\n")
    (ws / "lake-manifest.json").write_text('{"version":"1.2.0","packages":[]}\n')
    package, sha = native_package()
    recorder = native_build(ELF_X86_64, Completed([], 0, json.dumps(AUDIT_OK), "", 1.0))
    monkeypatch.setattr(toolkit_module, "run", recorder)
    build = kit.build_executable(package, sha)
    assert build.ok and not build.reused and build.inputs_sha256
    return package, sha, build, recorder


def test_native_cache_survives_toolkit_restart_without_lake_or_audit(kit, ws, cached_native):
    package, sha, first, recorder = cached_native
    second = LeanToolkit(ws, kit.receipts_dir).build_executable(package, sha)
    assert second.ok and second.reused and second.sha256 == first.sha256
    assert second.inputs_sha256 == first.inputs_sha256 and len(recorder.calls) == 3


def test_native_cache_miss_does_not_readopt_replaced_executable(kit, ws, cached_native, monkeypatch):
    package, sha, first, _ = cached_native
    directory = workspace_module.executables_root(ws) / sha
    binary = native.executable(directory)
    binary.write_bytes(ELF_X86_64 + b"replaced executable")
    recorder = native_build(ELF_X86_64, Completed([], 0, json.dumps(AUDIT_OK), "", 1))
    compile_output = recorder.results[0]

    def incremental_build(argv):
        if binary.exists():
            return Completed(argv, 0, "Existing output is up to date", "", 0.1)
        return compile_output(argv)

    recorder.results[0] = incremental_build
    monkeypatch.setattr(toolkit_module, "run", recorder)
    rebuilt = kit.build_executable(package, sha)
    assert rebuilt.ok and not rebuilt.reused
    assert rebuilt.sha256 == first.sha256


@pytest.mark.parametrize("mutation", ["binary", "source", "pins", "compiler", "audit", "metadata", "key", "permissions", "symlink"])
def test_native_cache_invalidates_changed_or_unauthenticated_evidence(kit, ws, cached_native, monkeypatch, mutation):
    package, sha, first, _ = cached_native
    directory = workspace_module.executables_root(ws) / sha
    cache = directory.parent / ".verification-cache"
    if mutation == "binary":
        native.executable(directory).write_bytes(ELF_X86_64 + b"patched")
    elif mutation == "source":
        (ws / "Dovetail/Changed.lean").write_text("def changed := true\n")
    elif mutation == "pins":
        (ws / "lean-toolchain").write_text("changed\n")
    elif mutation == "compiler":
        (ws / "compiler").write_text("changed\n")
    elif mutation == "audit":
        (ws / ".lake/build/bin/dovetail-audit").write_text("changed")
    elif mutation == "metadata":
        record = json.loads((cache / (sha + ".json")).read_text())
        record["payload"]["build"]["sha256"] = "0" * 64
        (cache / (sha + ".json")).write_text(json.dumps(record))
    elif mutation == "key":
        (cache / "key").write_bytes(b"x" * 32)
    elif mutation == "permissions":
        (cache / (sha + ".json")).chmod(0o644)
    else:
        original = cache / (sha + ".original")
        (cache / (sha + ".json")).rename(original)
        (cache / (sha + ".json")).symlink_to(original)
    recorder = native_build(ELF_X86_64, Completed([], 0, json.dumps(AUDIT_OK), "", 1.0))
    monkeypatch.setattr(toolkit_module, "run", recorder)
    rebuilt = kit.build_executable(package, sha)
    assert rebuilt.ok and not rebuilt.reused and len(recorder.calls) == 3
    assert rebuilt.sha256 == first.sha256


def test_native_cache_follows_dependency_symlinks_and_isolates_workspaces(ws, tmp_path, cached_native):
    package, _, _, _ = cached_native
    dependency = tmp_path / "dependency"
    dependency.mkdir()
    source = dependency / "Imported.lean"
    source.write_text("def x := 1\n")
    packages = ws / ".lake/packages"
    packages.mkdir()
    (packages / "dependency").symlink_to(dependency, target_is_directory=True)
    (dependency / "cycle").symlink_to(dependency, target_is_directory=True)
    before = native_cache.inputs(ws, package)
    source.write_text("def x := 2\n")
    assert native_cache.inputs(ws, package) != before
    assert workspace_module.executables_root(ws) != workspace_module.executables_root(ws.with_name("other"))


def test_native_cache_rejects_source_changes_during_build(kit, ws, monkeypatch, cached_native):
    package, sha, _, _ = cached_native
    (ws / "Dovetail/Changed.lean").write_text("def changed := true\n")
    recorder = native_build(ELF_X86_64, Completed([], 0, json.dumps(AUDIT_OK), "", 1.0))
    original = recorder.results[-1]

    def mutate(argv):
        (ws / "Dovetail/Changed.lean").write_text("def changed := false\n")
        return original

    recorder.results[-1] = mutate
    monkeypatch.setattr(toolkit_module, "run", recorder)
    build = kit.build_executable(package, sha)
    assert not build.ok and "changed during" in build.diagnostics


@pytest.mark.parametrize("variable", ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
                                     "LD_LIBRARY_PATH", "LD_PRELOAD"])
def test_native_cache_does_not_skip_checks_for_overridden_search_paths(ws, cached_native, monkeypatch, variable):
    package, _, _, _ = cached_native
    monkeypatch.setenv(variable, "/another/source/tree")
    with pytest.raises(OSError, match="external Lean"):
        native_cache.inputs(ws, package)


def test_native_cache_refuses_untracked_external_dependency_sources(ws, cached_native):
    package, _, _, _ = cached_native
    (ws / "lake-manifest.json").write_text('{"packages":[{"type":"path","dir":"/outside"}]}')
    with pytest.raises(OSError, match="external path dependencies"):
        native_cache.inputs(ws, package)


def test_setup_builds_selected_targets_in_one_dependency_graph(ws, monkeypatch):
    calls = []
    monkeypatch.setattr(workspace_module, "pinned_commit", lambda source: "a" * 40)
    monkeypatch.setattr(workspace_module, "clone", lambda *args: "present")
    monkeypatch.setattr(workspace_module, "populate_lake", lambda *args: "present")
    monkeypatch.setattr(workspace_module, "sync_exchange", lambda *args: {"changed": [], "removed": []})

    def build(workspace, targets, timeout, log_dir):
        calls.append(targets)
        return Completed([], 0, "", "", 1)

    monkeypatch.setattr(workspace_module, "build", build)
    report = workspace_module.setup(workspace=ws, sibling=ws, exchange_targets=("Dovetail.Exchange.DataAccess",),
                                    extra_targets=("Dovetail.Exchange.DataAccess",), echo=lambda text: None)
    assert calls == [[*workspace_module.BASE_TARGETS, "Dovetail.Exchange.DataAccess"]]
    assert all(step.ok for step in report.steps)
