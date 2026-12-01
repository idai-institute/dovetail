"""Worker telemetry stays bounded and cannot stand in for completed proof evidence."""
import sys

import pytest

from pxc.dovetail.errors import DovetailError
from pxc.dovetail.progress import ReplayProgress, read, write
from pxc.dovetail.store import Store
from pxc.dovetail.verification import Verifier


def test_replay_progress_accepts_chunked_lines_without_claiming_success(tmp_path):
    progress = ReplayProgress(tmp_path)
    progress("stderr", b"ordinary build output\nReplayed 1/2: Dovetail.Ex")
    assert read(tmp_path) is None
    progress("stderr", b"ample\nReplayed 2/2: DovetailEthereum.Audit\n")
    value = read(tmp_path)
    assert value["completed_modules"] == value["total_modules"] == 2
    assert value["informational_only"] and "status" not in value
    for line in (b"Replayed 1/2: Older\n", b"Replayed 3/2: Invalid\n", b"Replayed 3/9: Changed\n",
                 b"Replayed 999999999999/999999999999: Huge\n"):
        progress("stderr", line)
    progress("stdout", b"Replayed 3/9: Stdout\n")
    progress("stderr", b"x" * 100000)
    assert len(progress.pending) <= 4096 and read(tmp_path) == value


def test_command_failure_after_full_replay_remains_a_failure(tmp_path):
    store = Store(tmp_path / "node")
    workspace = tmp_path / "worker"
    verifier = Verifier(store, tmp_path, workspace)
    try:
        with pytest.raises(DovetailError, match="verification step failed"):
            verifier.command([sys.executable, "-c",
                "import sys; print('Replayed 1/1: DovetailEthereum.Audit', file=sys.stderr); sys.exit(1)"],
                on_output=ReplayProgress(workspace))
        assert read(workspace)["completed_modules"] == 1
        assert store.get(verifier.logs[-1])["returncode"] == 1
    finally:
        store.close()


def test_missing_corrupt_or_linked_progress_does_not_hide_job_status(tmp_path):
    assert read(tmp_path) is None
    write(tmp_path, "kernel-replay")
    path = tmp_path / "progress.json"
    path.write_text("not JSON")
    assert read(tmp_path) is None
    path.write_text("x" * 20000)
    assert read(tmp_path) is None
    path.unlink()
    path.symlink_to(tmp_path / "missing")
    assert read(tmp_path) is None
