"""Bounded quorum exploration with explicit counterexamples and comparisons."""
from __future__ import annotations

import itertools
import time
from typing import Any, Callable

from .errors import DovetailError
from .profiles import ConsensusParameters


def explore(parameters: dict[str, Any], cancelled: Callable[[], bool] = lambda: False) -> dict[str, Any]:
    config = ConsensusParameters.model_validate(parameters)
    started = time.monotonic()
    committees = list(itertools.combinations(range(config.nodes), config.quorum))
    checked = 0
    minimum = config.nodes
    for left, right in itertools.combinations_with_replacement(committees, 2):
        if cancelled():
            raise DovetailError("job_cancelled", "The experiment was cancelled.")
        if checked >= config.max_states:
            return {"status": "incomplete", "pairs_checked": checked, "parameters": config.model_dump(),
                    "boundary": "The exploration limit was reached; no universal safety conclusion follows."}
        checked += 1
        overlap = sorted(set(left) & set(right))
        minimum = min(minimum, len(overlap))
        if len(overlap) <= config.faulty:
            return {"status": "counterexample", "parameters": config.model_dump(), "pairs_checked": checked,
                    "counterexample": {"faulty": overlap, "left_certificate": {"value": 0, "signers": list(left)},
                                       "right_certificate": {"value": 1, "signers": list(right)},
                                       "trace": [{"node": node, "signs": [value for value, quorum in enumerate((left, right)) if node in quorum]}
                                                 for node in sorted(set(left) | set(right))]},
                    "elapsed_seconds": time.monotonic() - started,
                    "explanation": "Only faulty nodes need to sign both values; honest single-vote guards do not prevent these conflicting certificates.",
                    "boundary": "A concrete counterexample to certificate agreement for this quorum rule."}
    return {"status": "exhausted", "parameters": config.model_dump(), "pairs_checked": checked,
            "minimum_intersection": minimum, "safety_margin": 2 * config.quorum - config.nodes - config.faulty,
            "elapsed_seconds": time.monotonic() - started,
            "boundary": "All certificate pairs for this finite committee were checked. This does not establish network liveness or a complete consensus protocol."}


def compare(baseline: dict[str, Any], candidate: dict[str, Any]) -> dict[str, Any]:
    return {"baseline": baseline, "candidate": candidate,
            "changes": {key: {"before": baseline.get(key), "after": candidate.get(key)}
                        for key in ("status", "pairs_checked", "minimum_intersection", "safety_margin")
                        if baseline.get(key) != candidate.get(key)},
            "boundary": "Certificate-pair exploration compares safety conditions, not measured throughput or protocol liveness."}
