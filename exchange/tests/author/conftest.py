"""Fixtures for the author tests."""
import pytest


@pytest.fixture
def tree(tmp_path):
    tree = tmp_path / "dovetail"
    (tree / "Dovetail" / "Properties").mkdir(parents=True)
    (tree / "Dovetail" / "Properties" / "Trace.lean").write_text("-- trace\n")
    (tree / "lean-toolchain").write_text("leanprover/lean4:v4.99.0\n")
    return tree
