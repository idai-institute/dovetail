import copy
from collections.abc import Callable

import pytest

from pxc.library.catalog import CatalogEntry

SCHEMA = {
    "type": "object",
    "properties": {
        "label": {"type": "string", "maxLength": 40},
        "fields": {"type": "array", "items": {"type": "string", "enum": ["age", "zip", "name"]},
                   "minItems": 1, "uniqueItems": True},
        "limit": {"type": "integer", "minimum": 1, "maximum": 100, "default": 10},
        "strict": {"type": "boolean", "default": True},
        "meta": {"type": "object", "properties": {"k": {"type": "integer"}},
                 "additionalProperties": False, "default": {}},
    },
    "required": ["label", "fields"],
}

SPEC = """import Dovetail.Exchange.DataAccess
namespace @@spec_module@@
def label : String := @@param.label@@
def fields : List String := @@param.fields@@
def limit : Nat := @@param.limit@@
def strict : Bool := @@param.strict@@
def meta : String := @@param.meta@@
def raw : String := @@param_json.fields@@
def specification := Dovetail.Exchange.DataAccess.request @@param.limit@@
end @@spec_module@@
"""

CANDIDATE = """import @@spec_module@@
namespace @@candidate_module@@
-- for @@client@@ by @@provider@@, round @@round@@ of @@neg@@ (spec v@@version@@)
def bundle := 0
end @@candidate_module@@
"""

EXEC = "def main : IO Unit := pure () -- @@param.label@@\n"


def make_toy_entry(**overrides) -> dict:
    """A synthetic `request` entry exercising every placeholder kind."""
    entry = {
        "entry_id": "toy/projection",
        "kind": "request",
        "title": "Toy projection",
        "family": "toy",
        "english": "A synthetic entry used by the tests.",
        "properties": ["Dovetail.Properties.PerfectPrivacy"],
        "cost": "seconds",
        "validated": False,
        "params_schema": copy.deepcopy(SCHEMA),
        "spec": {"files": {"@@spec_path@@": SPEC}, "module": "@@spec_module@@",
                 "declaration": "@@spec_module@@.specification"},
        "reference": {
            "files": {"@@candidate_path@@": CANDIDATE,
                      "@@candidate_dir@@/@@neg@@R@@round@@Exec.lean": EXEC},
            "manifest": {"schema": "dovetail-verification-v1", "module": "@@candidate_module@@",
                         "bundle": "@@candidate_module@@.bundle",
                         "certificate": "@@candidate_module@@.certificate",
                         "assumptions": ["label is @@param_json.label@@"]},
            "entrypoint": "@@candidate_dir@@/@@neg@@R@@round@@Exec.lean",
            "io": {"inputs": {"dataset": "provider", "queries": "client"},
                   "outputs": {"answers": "client"}},
        },
    }
    entry.update(overrides)
    return entry


@pytest.fixture
def toy_entry() -> Callable[..., dict]:
    return make_toy_entry


@pytest.fixture
def schema() -> dict:
    return copy.deepcopy(SCHEMA)


@pytest.fixture
def entry() -> CatalogEntry:
    return CatalogEntry.model_validate(make_toy_entry())


# --- library store / service fixtures -----------------------------------------------------------

import os  # noqa: E402
import shutil  # noqa: E402
import subprocess  # noqa: E402
from datetime import UTC, datetime  # noqa: E402
from pathlib import Path  # noqa: E402

from library_fixtures import CATALOG_DIR, COPIED, DOVETAIL, FakeChecker  # noqa: E402

from pxc.core.clock import FakeClock  # noqa: E402


def pytest_collection_modifyitems(config, items):
    """Same gate as tests/lean: real-Lean tests run only with -m lean (or PXC_LEAN_TESTS=1)."""
    from pxc.core.config import dovetail_workspace
    requested = "lean" in (config.getoption("-m") or "") or os.environ.get("PXC_LEAN_TESTS") == "1"
    ready = (dovetail_workspace() / ".lake" / "build" / "bin" / "dovetail-audit").is_file()
    for item in items:
        if item.get_closest_marker("lean") is None or "tests/library" not in str(item.fspath):
            continue
        if not requested:
            item.add_marker(pytest.mark.skip(reason="real Lean: run with -m lean or PXC_LEAN_TESTS=1"))
        elif not ready:
            item.add_marker(pytest.mark.skip(reason="workspace missing: run `pxc setup-dovetail`"))


def _git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True, text=True).stdout


@pytest.fixture
def git_identity(monkeypatch):
    for key, value in (("GIT_AUTHOR_NAME", "Test"), ("GIT_AUTHOR_EMAIL", "t@example.org"),
                       ("GIT_COMMITTER_NAME", "Test"), ("GIT_COMMITTER_EMAIL", "t@example.org")):
        monkeypatch.setenv(key, value)


@pytest.fixture
def fake_dovetail(tmp_path: Path, git_identity) -> Path:
    """A throwaway git repo standing in for the Dovetail submodule (a few real files copied)."""
    src = tmp_path / "dovetail-src"
    for rel in COPIED:
        (src / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(DOVETAIL / rel, src / rel)
    _git(src.parent, "init", "-q", "-b", "main", str(src))
    _git(src, "add", ".")
    _git(src, "commit", "-q", "-m", "pinned")
    return src


@pytest.fixture
def library(tmp_path: Path, fake_dovetail: Path):
    """An initialised library over the fake Dovetail repo, with a fake checker and clock."""
    from pxc.library.gitstore import LibraryRepo
    from pxc.library.service import Library
    repo = LibraryRepo(tmp_path / "work" / "library-dovetail", source=fake_dovetail)
    lib = Library(repo.worktree, repo=repo, catalog_dir=CATALOG_DIR, state_dir=tmp_path / "state",
                  checker=FakeChecker(), clock=FakeClock(datetime(2026, 10, 26, 12, tzinfo=UTC)),
                  dovetail_root=DOVETAIL)
    lib.init()
    return lib
