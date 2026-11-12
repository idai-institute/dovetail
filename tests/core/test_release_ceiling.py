"""The release ceiling: the model, the generated Lean check, axiom auditing and the fake toolkit."""
import hashlib
from pathlib import Path

import pytest
from pydantic import ValidationError

from pxc.core.digest import digest, sha256_text
from pxc.core.exec_format import DATA_ACCESS_IO, canonical_entrypoint, entrypoint_path
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.lean_api import module_path
from pxc.core.models import AgentCard, CheckReceipt, DeclineCode, Package, PackageIO, Policy, ReleaseCeiling
from pxc.core.release_ceiling import (CHECK_NAME, axiom_problems, ceiling_check_text, ceiling_digest, ceiling_help,
                                      parse_axioms, proof_name, side_module)

ROOT = Path(__file__).resolve().parents[2]
CAND = "Dovetail.Exchange.Candidates.bob.N00000000c0deR1"
SPEC = "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification"
MODULE = "Dovetail.Exchange.DataAccess.Policies.GroupMean"
DECL = f'{MODULE}.groupMeans 5 "dept" "salary"'


def ceiling(**kw) -> ReleaseCeiling:
    return ReleaseCeiling(**({"module": MODULE, "declaration": DECL, "english": "group means, k = 5",
                              "source_sha256": "a" * 64} | kw))


def package(candidate: str = "def code := 1\n", extra: dict[str, str] | None = None) -> Package:
    entry = entrypoint_path(CAND)
    return Package(files={module_path(CAND): candidate, entry: canonical_entrypoint(CAND, SPEC), **(extra or {})},
                   manifest={"module": CAND, "bundle": f"{CAND}.bundle", "certificate": f"{CAND}.certificate"},
                   entrypoint=entry, io=PackageIO.model_validate(DATA_ACCESS_IO))


def test_generated_check_names_the_served_code_and_audits_axioms():
    text = ceiling_check_text(CAND, ceiling())
    assert text.startswith(f"import Dovetail.Exchange.DataAccess.Policy\nimport {MODULE}\nimport {CAND}\n")
    assert (f"theorem {CHECK_NAME} :\n    Dovetail.Exchange.DataAccess.RespectsCeiling ({DECL}) {CAND}.code :=\n"
            f"  {CAND}.respectsCeiling\n") in text
    assert text.rstrip().endswith(f"#print axioms {CHECK_NAME}")
    assert f"import {side_module(CAND)}\n" not in text
    assert f"import {CAND}Ceiling\n" in ceiling_check_text(CAND, ceiling(), with_side_module=True)
    assert proof_name(CAND) == f"{CAND}.respectsCeiling"


def test_the_english_cannot_close_the_generated_comment():
    text = ceiling_check_text(CAND, ceiling(english="sneaky -/ axiom cheat : False /-"))
    assert "-/ axiom" not in text


def test_axiom_audit():
    standard = f"'{CHECK_NAME}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert parse_axioms(standard) == {CHECK_NAME: ["propext", "Classical.choice", "Quot.sound"]}
    assert axiom_problems(standard) == []
    assert axiom_problems(f"'{CHECK_NAME}' does not depend on any axioms") == []
    assert "sorryAx" in axiom_problems(f"'{CHECK_NAME}' depends on axioms: [propext, sorryAx]")[0]
    assert "cheat" in axiom_problems(f"'{CHECK_NAME}' depends on axioms: [cheat]")[0]
    assert axiom_problems("error: unknown identifier")  # nothing printed: did not elaborate


@pytest.mark.parametrize("field, value", [
    ("module", "Mathlib.Foo"), ("module", "Dovetail.Exchange..X"), ("declaration", "g\n#eval 1"),
    ("declaration", "g -- c"), ("declaration", "sorry"), ("declaration", "g := 1"), ("source_sha256", "abc"),
    ("english", ""),
])
def test_ceiling_fields_are_validated(field, value):
    with pytest.raises(ValidationError):
        ceiling(**{field: value})


def test_serialization_is_unchanged_without_a_ceiling():
    card = AgentCard(agent_id="bob")
    assert "release_ceiling" not in card.model_dump(mode="json")
    assert digest(card) == digest({"agent_id": "bob", "display_name": "", "description": "", "families": [],
                                   "exchanges": [], "executors": [], "libraries": [], "data_schema": None})
    assert "release_ceiling" not in Policy(agent_id="bob").model_dump(mode="json")
    with_ceiling = AgentCard(agent_id="bob", release_ceiling=ceiling())
    assert AgentCard.model_validate(with_ceiling.model_dump(mode="json")) == with_ceiling
    assert DeclineCode.EXCEEDS_CEILING.value == "exceeds_ceiling"


def test_ceiling_digest_binds_every_field():
    base = ceiling_digest(ceiling())
    for change in ({"declaration": DECL.replace("5", "1")}, {"english": "other"}, {"source_sha256": "b" * 64},
                   {"module": MODULE + "X"}):
        assert ceiling_digest(ceiling(**change)) != base


def test_help_tells_the_model_what_to_prove_and_when_to_decline():
    text = ceiling_help(CAND, ceiling())
    assert f"{CAND}.respectsCeiling" in text and "onlyLearns_of_within" in text and "exceeds_ceiling" in text


def test_group_mean_ceiling_pins_the_lean_file():
    from pxc.host.demo import group_mean_ceiling
    data = group_mean_ceiling()
    source = ROOT / "lean" / module_path(MODULE)
    assert data["source_sha256"] == hashlib.sha256(source.read_bytes()).hexdigest()
    assert ReleaseCeiling.model_validate(data).declaration == DECL


def check(fake: FakeLeanToolkit, pkg: Package, ceil: ReleaseCeiling | None = None) -> CheckReceipt:
    ceil = ceil or ceiling()
    receipt = fake.check_release_ceiling(pkg, digest(pkg), ceil, SPEC)
    assert receipt.kind == "release-ceiling" and receipt.spec_seal_sha256 is None
    assert (receipt.package_sha256, receipt.spec_source_sha256) == (digest(pkg), ceiling_digest(ceil))
    return receipt


def test_fake_toolkit_marks_packages(tmp_path: Path):
    fake = FakeLeanToolkit(tmp_path)
    assert not check(fake, package()).ok  # no proof at all
    assert "respectsCeiling" in (check(fake, package()).error or "")
    good = package("def code := 1\ntheorem respectsCeiling : True := trivial\n")
    assert check(fake, good).ok
    assert not check(fake, package("theorem respectsCeiling : True := sorry\n")).ok
    assert not check(fake, package("theorem respectsCeiling : True := trivial -- FAKE_CEILING_VIOLATION\n")).ok
    off_format = good.model_copy(update={"entrypoint": None, "io": None})
    assert not check(fake, off_format).ok
    # the proof may live in the provider's side module, outside the package (library references)
    side = tmp_path / module_path(side_module(CAND))
    side.parent.mkdir(parents=True)
    side.write_text("theorem respectsCeiling : True := trivial\n")
    assert check(fake, package()).ok
    # a ceiling module present in the tree must be the pinned text
    source = tmp_path / module_path(MODULE)
    source.parent.mkdir(parents=True)
    source.write_text("def groupMeans := 0\n")
    assert not check(fake, good).ok
    assert check(fake, good, ceiling(source_sha256=sha256_text("def groupMeans := 0\n"))).ok
