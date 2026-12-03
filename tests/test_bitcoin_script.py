"""Acceptance/rejection of every pinned Core script_tests.json scenario.

Error-code classification is not compared. Source fixtures remain unmodified;
auto-generated Taproot outputs/control blocks are independently frozen fixtures.
"""
from decimal import Decimal
import json
from pathlib import Path
import subprocess
import tempfile

from bitcoin_script_fixture_support import FIXTURES, assemble, push, spending_transaction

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

core_fixture_count = len(expected)
edges = json.loads((FIXTURES/'der-edges.json').read_text())['cases']
for edge in edges:
    raw = bytes.fromhex(edge['der'])
    requests.append({'kind': 'ecdsa-der', 'hex': edge['der']})
    expected.append({'parsed': edge['parsed'], 'strict': edge['strict']})
    labels.append(('DER parser', edge['name']))
    # keep: An empty pubkey makes ECDSA false. CHECKSIG NOT succeeds only if encoding
    # checks permit reaching that result. NULLFAIL forbids this nonempty signature.
    sig, pub = push(raw + b'\x01'), b'\x00\xac\x91'
    for flags in [['LOW_S'], ['LOW_S', 'NULLFAIL'], ['DERSIG']]:
        requests.append({'kind': 'verify-script',
                         'hex': spending_transaction(sig, pub, [], 0).hex(),
                         'spent': [{'value': 0, 'script': pub.hex()}], 'index': 0, 'flags': flags})
        expected.append(edge['strict'] and ('LOW_S' not in flags or edge['low_s'])
                        and 'NULLFAIL' not in flags)
        labels.append(('DER Script path', edge['name'], flags))

with tempfile.TemporaryDirectory() as directory:
    path=Path(directory)/'requests.json';path.write_text(json.dumps(requests))
    result=subprocess.run(['lake','exe','bitcoin-wire-demo',str(path)],cwd=ROOT,capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(result.stdout+result.stderr)
    actual=json.loads(result.stdout)
assert len(actual)==len(expected)
failures=[(label,got,want) for label,got,want in zip(labels,actual,expected) if got!=want]
assert not failures, f'{len(failures)} mismatches: {failures[:20]}'
print(f'Passed: {core_fixture_count} pinned Core Script scenarios and '
      f'{len(edges)} independent DER edge fixtures (parser plus three Script flag combinations).')
