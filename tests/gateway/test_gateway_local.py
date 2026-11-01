"""Placement rules, the local store and review diffs."""
from pathlib import Path

import pytest

from pxc.core.clock import FakeClock
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.models import CheckReceipt
from pxc.gateway import placement
from pxc.gateway.cli import file_diff
from pxc.gateway.placement import PlacementError
from pxc.gateway.store import GatewayStore

BOB = "Dovetail/Exchange/Candidates/bob"


@pytest.mark.parametrize("path", [
    f"{BOB}/../alice/X.lean", "Dovetail/Exchange/Candidates/bobby/X.lean", f"{BOB}/X.py", f"/{BOB}/X.lean",
    "Dovetail/Core.lean", BOB + ".lean", f"{BOB}\\X.lean",
])
def test_check_paths_rejects(path: str):
    with pytest.raises(PlacementError):
        placement.check_paths("bob", "Candidates", [path])


def test_place_verified_writes_missing_skips_identical_refuses_different(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    files = {f"{BOB}/NaR1.lean": "a", f"{BOB}/NaR1Exec.lean": "b"}
    assert placement.place_verified(lean, "bob", "Candidates", files) == sorted(files)
    assert placement.place_verified(lean, "bob", "Candidates", files) == []
    (tmp_path / f"{BOB}/NaR1.lean").write_text("changed")
    with pytest.raises(PlacementError, match="not overwritten"):
        placement.place_verified(lean, "bob", "Candidates", files)
    assert (tmp_path / f"{BOB}/NaR1.lean").read_text() == "changed"
    with pytest.raises(PlacementError, match="changed while"):
        placement.assert_unchanged(lean, "bob", "Candidates", files)


def test_place_verified_refuses_symlinks(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    target = tmp_path / "Dovetail/Exchange/Requests/alice/Spec.lean"
    target.parent.mkdir(parents=True)
    target.write_text("client's spec")
    link = tmp_path / f"{BOB}/NaR1.lean"
    link.parent.mkdir(parents=True)
    link.symlink_to(target)
    with pytest.raises(PlacementError, match="symlink"):
        placement.place_verified(lean, "bob", "Candidates", {f"{BOB}/NaR1.lean": "evil"})
    assert target.read_text() == "client's spec"


def test_collect_own_matches_one_version(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    root = tmp_path / BOB
    for name in ("NaR1.lean", "NaR1Exec.lean", "NaR12.lean", "NaR2.lean", "NaR1Parts/A.lean", "Other.lean"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(name)
    found = placement.collect_own(lean, "bob", "Candidates", "NaR1")
    assert sorted(found) == [f"{BOB}/NaR1.lean", f"{BOB}/NaR1Exec.lean", f"{BOB}/NaR1Parts/A.lean"]


@pytest.mark.parametrize("given, expected", [
    ("X.lean", f"{BOB}/X.lean"), ("mine/X.lean", f"{BOB}/X.lean"), (f"{BOB}/X.lean", f"{BOB}/X.lean"),
    ("./sub/X.lean", f"{BOB}/sub/X.lean"),
])
def test_normalize_own_path(given: str, expected: str):
    assert placement.normalize_own_path("bob", "Candidates", given) == expected


def test_store_survives_reopening(tmp_path: Path):
    """Receipts and cursors outlive a gateway restart (every e2e test exercises the store in between)."""
    clock = FakeClock()
    store = GatewayStore(tmp_path / "gateway.db", clock)
    now = clock.now()
    receipt = CheckReceipt(kind="check-request", ok=True, request_satisfied=True, package_sha256="p" * 64,
                           spec_seal_sha256="e" * 64, spec_source_sha256="s" * 64, started_at=now, finished_at=now)
    store.add_receipt("verify", "ng_000000000001", 1, receipt)
    store.set_cursor("ex", 7)
    store.close()
    reopened = GatewayStore(tmp_path / "gateway.db", clock)
    assert reopened.receipts("verify", "p" * 64, "s" * 64) == [receipt]
    # a provider's own self-check never counts as the client's verification, nor for another spec
    assert reopened.receipts("self_check", "p" * 64) == [] and reopened.receipts("verify", "p" * 64, "x") == []
    assert reopened.cursor("ex") == 7 and reopened.cursor("other") == 0


def test_file_diff_ignores_round_numbers():
    neg = "ng_0123456789ab"
    old = {f"{BOB}/N0123456789abR1.lean": "namespace Dovetail.Exchange.Candidates.bob.N0123456789abR1\nx\n"}
    new = {f"{BOB}/N0123456789abR2.lean": "namespace Dovetail.Exchange.Candidates.bob.N0123456789abR2\ny\n"}
    diff = file_diff(old, new, neg)
    assert "-x" in diff and "+y" in diff and "namespace" not in diff.replace(" namespace", "")
    assert file_diff(old, old, neg) == "(no changes)\n"
