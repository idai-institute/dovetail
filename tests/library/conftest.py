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
