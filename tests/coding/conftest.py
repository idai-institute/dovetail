"""A party's workspace laid out as the agents area makes it, in a temporary folder:

    tree/                                   a stand-in Dovetail checking tree (docs and a few sources)
    tree/Dovetail/Exchange/Requests/alice/  the client's sealed spec
    tree/Dovetail/Exchange/Candidates/bob/  the provider's own folder
    state/bob/workspace/{mine -> tree/Dovetail/Exchange/Candidates/bob, dovetail -> tree}
"""

from dataclasses import dataclass
from pathlib import Path

import pytest

from pxc.core.lean_api import candidate_module, spec_module

NEG = "ng_0123456789ab"
SPEC_MODULE = spec_module("alice", NEG, 1)
TARGET = candidate_module("bob", NEG, 1)  # Dovetail.Exchange.Candidates.bob.N0123456789abR1
TARGET_PATH = "mine/N0123456789abR1.lean"
SPEC = """import Dovetail.Core

set_option autoImplicit false

namespace Dovetail.Exchange.Requests.alice.N0123456789abV1

/-- What the client demands: the answer is the selected field. -/
def specification (answer : Nat → Nat) : Prop := ∀ n, answer n = n

end Dovetail.Exchange.Requests.alice.N0123456789abV1
"""
PACKAGE = """import Dovetail.Exchange.Requests.alice.N0123456789abV1

set_option autoImplicit false

namespace Dovetail.Exchange.Candidates.bob.N0123456789abR1

def answer (n : Nat) : Nat := n + 0

theorem meets : Dovetail.Exchange.Requests.alice.N0123456789abV1.specification answer := by
  intro n
  rfl

end Dovetail.Exchange.Candidates.bob.N0123456789abR1
"""


@dataclass
class Layout:
    tree: Path
    state: Path
    workspace: Path
    mine: Path  # the real folder mine/ leads to


@pytest.fixture
def layout(tmp_path: Path) -> Layout:
    tree = tmp_path / "work" / "dovetail"
    (tree / "docs").mkdir(parents=True)
    (tree / "docs" / "DSL_REFERENCE.md").write_text("# DSL\n\nA `Specification` says what a package guarantees.\n")
    (tree / "Dovetail").mkdir()
    (tree / "Dovetail" / "Core.lean").write_text("namespace Dovetail\n\nstructure Specification where\n"
                                                "  holds : Prop\n\nend Dovetail\n")
    (tree / ".lake" / "packages").mkdir(parents=True)  # build output: never listed or searched
    (tree / ".lake" / "packages" / "Big.lean").write_text("structure Specification where\n")
    requests = tree / "Dovetail" / "Exchange" / "Requests" / "alice"
    requests.mkdir(parents=True)
    (requests / "N0123456789abV1.lean").write_text(SPEC)
    mine = tree / "Dovetail" / "Exchange" / "Candidates" / "bob"
    mine.mkdir(parents=True)
    state = tmp_path / "state" / "bob"
    workspace = state / "workspace"
    workspace.mkdir(parents=True)
    (workspace / "mine").symlink_to(mine)
    (workspace / "dovetail").symlink_to(tree)
    (workspace / "AGENTS.md").write_text("# bob\n")
    return Layout(tree, state, workspace, mine)
