#!/usr/bin/env python3
"""Cross-check compiled protocol traces, including economically meaningful failures."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
result = subprocess.run([str(ROOT/'.lake/build/bin/use-cases-demo')], cwd=ROOT,
                        text=True, capture_output=True, check=True)
actual = json.loads(result.stdout)
expected = {
    'procurement': {'truthful': {'winner': 0, 'payment': 1}, 'ring_payment': 4},
    'public_project': {'build': True, 'sponsor_subsidy': 4},
    'facility_location': 0,
    'bilateral_trade': {'trade': True, 'missed_gains': False},
    'housing': [0, 1, 2],
    'sponsored_search': {'clicks': [2, 1, 0], 'payments': [4, 1, 0]},
    'congestion_routing': {'latency': 7, 'tolls': [1, 1, 0]},
    'bandwidth_market': {'share': '1/2', 'payoff': '1/2'},
    'plurality': {'truthful_winner': 0, 'strategic_winner': 2},
    'peer_prediction': True,
    'quorum_commit': {'honest_decisions': [True, True, True], 'two_fault_fork': [False, True]},
    'committee_handover': {'old_new_decisions': [True, True], 'repaired_fork_attempt': [True, None]},
    'randomized_response': [False, True, True, True],
}
assert actual == expected, (actual, expected)
print(f'Passed: {len(expected)} compiled cross-domain protocol traces and counterexamples.')
