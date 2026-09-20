#!/usr/bin/env python3
"""Run the compiled reference server, including its crash/recovery trace."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT/'.lake/build/bin/auction-demo'
checks = 0
for args, winner, price, balances in [([], 0, 2, [1, 3, 3, 3]),
                                      (['2', '2', '1', '0'], 0, 2, [1, 3, 3, 3]),
                                      (['0', '0', '0', '0'], 0, 0, [3, 3, 3, 3]),
                                      (['3', '3', '3', '3'], 0, 3, [0, 3, 3, 3])]:
    result = subprocess.run([str(BINARY), *args], cwd=ROOT, text=True, capture_output=True)
    assert result.returncode == 0, result.stderr
    output = json.loads(result.stdout)
    assert (output['winner'], output['price'], output['bidder_balances']) == (winner, price, balances)
    assert output['seller_balance'] == price and sum(balances) + price == 12
    assert output['clock'] == 3 and output['command_slots'] == 12
    checks += 1
for args in [['4', '0', '0', '0'], ['-1', '0', '0', '0'], ['3', '2'], ['x', '2', '0', '0']]:
    result = subprocess.run([str(BINARY), *args], cwd=ROOT, text=True, capture_output=True)
    assert result.returncode != 0, result.stdout
    checks += 1
print(f'Passed: {checks} compiled auction demo checks.')
