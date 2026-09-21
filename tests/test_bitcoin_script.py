"""Acceptance/rejection of every pinned Core script_tests.json scenario.

Error-code classification is not compared. Source fixtures remain unmodified;
auto-generated Taproot outputs/control blocks are independently frozen fixtures.
"""
from decimal import Decimal
import json
from pathlib import Path
import subprocess
import tempfile

from bitcoin_script_fixture_support import FIXTURES, assemble, spending_transaction

ROOT = Path(__file__).resolve().parents[1]
auto = json.loads((FIXTURES/'script-taproot-generated.json').read_text())
tests = json.loads((FIXTURES/'script_tests.json').read_text(), parse_float=Decimal)
requests, expected, labels = [], [], []
for index, row in enumerate(tests):
    if len(row) < 4:
        continue
    witness, amount, start, tap = [], 0, 0, None
    if isinstance(row[0], list):
        start=1
        amount=int(Decimal(row[0][-1])*100000000)
        for item in row[0][:-1]:
            if item.startswith('#SCRIPT#'):
                witness.append(assemble(item[len('#SCRIPT#'):]))
            elif item == '#CONTROLBLOCK#':
                tap=auto[witness[-1].hex()]
                witness.append(bytes.fromhex(tap['control']))
            else:
                witness.append(bytes.fromhex(item))
    sig=assemble(row[start])
    pub=(bytes.fromhex(tap['output']) if row[start+1] == '0x51 0x20 #TAPROOTOUTPUT#'
         else assemble(row[start+1]))
    flags=set(row[start+2].split(','))
    if 'CLEANSTACK' in flags:
        flags.update(['P2SH','WITNESS'])
    requests.append({'kind':'verify-script','hex':spending_transaction(sig,pub,witness,amount).hex(),
                     'spent':[{'value':amount,'script':pub.hex()}], 'index':0,'flags':sorted(flags)})
    expected.append(row[start+3] == 'OK')
    labels.append((index,row[start+3],row[start+4:] or row[start:start+2]))

with tempfile.TemporaryDirectory() as directory:
    path=Path(directory)/'requests.json';path.write_text(json.dumps(requests))
    result=subprocess.run(['lake','exe','bitcoin-wire-demo',str(path)],cwd=ROOT,capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(result.stdout+result.stderr)
    actual=json.loads(result.stdout)
assert len(actual)==len(expected)
failures=[(label,got,want) for label,got,want in zip(labels,actual,expected) if got!=want]
assert not failures, f'{len(failures)} mismatches: {failures[:20]}'
print(f'Core Script acceptance tests passed: all {len(expected)} scenarios, including generated Taproot paths.')
