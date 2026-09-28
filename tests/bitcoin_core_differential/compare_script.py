#!/usr/bin/env python3
"""Deterministic audit cases; invoke through run.py under the resource limiter."""
import argparse,hashlib,json,random,re,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'tests'))
parser=argparse.ArgumentParser(description='Compare generated Script cases with actual Bitcoin Core VerifyScript.')
parser.add_argument('core_source',type=Path)
parser.add_argument('oracle',type=Path)
parser.add_argument('output',type=Path)
options=parser.parse_args()
oracle=str(options.oracle.resolve())
from bitcoin_script_fixture_support import push,number,spending_transaction
rng=random.Random(28092026)
header=(options.core_source/'src/script/interpreter.h').read_text()
flagbits={name:1<<int(bit) for name,bit in re.findall(r'SCRIPT_VERIFY_(\w+)\s*=\s*\(1U << (\d+)\)',header)}
flagsets=[[],['MINIMALDATA'],['P2SH','WITNESS','CLEANSTACK'],['DISCOURAGE_UPGRADABLE_NOPS'],['MINIMALIF'],['CHECKLOCKTIMEVERIFY','CHECKSEQUENCEVERIFY'],list(flagbits)]
requests=[];names=[];core=[]
def add(name,sig,pub,flags,witness=(),version=2,sequence=1,locktime=1):
    raw=bytearray(spending_transaction(sig,pub,list(witness),100))
    raw[:4]=version.to_bytes(4,'little')
    # one input, following version/optional marker and count, outpoint and script
    offset=4+(2 if witness else 0)+1+36+len((bytes([len(sig)]) if len(sig)<253 else b'\xfd'+len(sig).to_bytes(2,'little')))+len(sig)
    raw[offset:offset+4]=sequence.to_bytes(4,'little');raw[-4:]=locktime.to_bytes(4,'little')
    raw=bytes(raw)
    requests.append({'kind':'verify-script','hex':raw.hex(),'spent':[{'value':100,'script':pub.hex()}],'index':0,'flags':flags})
    core.append(f'{raw.hex()} {pub.hex() or "-"} 100 {sum(flagbits[f] for f in flags)}')
    names.append(name)
# Every opcode, varied preexisting stacks and flag sets.
stacks=[b'',b'\x51\x52\x53\x54\x55\x56',push(b'\x80')+push(b'\x00')+push(b'\x01\x00'),push(b'\xff'*4)+b'\x51',b'\x00'*8]
for op in range(256):
    for si,sig in enumerate(stacks):
        for fi,flags in enumerate([[],['MINIMALDATA'],['DISCOURAGE_UPGRADABLE_NOPS']]):
            add(f'op-{op}-stack-{si}-flags-{fi}',sig,bytes([op])+b'\x74\x51\xa0',flags)
# Balanced branch contexts, stack/numeric instructions, malformed pushes.
ops=list(range(79,186))
for i in range(2200):
    sig=b''.join(push(rng.choice([b'',b'\x00',b'\x80',b'\x81',number(rng.randrange(-20,21)),rng.randbytes(rng.randrange(0,7))])) for _ in range(rng.randrange(0,8)))
    body=bytes(rng.choices(ops,k=rng.randrange(1,15)))
    pub=(b'\x00\x63'+body+b'\x68\x51' if i%3==0 else body)
    add(f'random-{i}',sig,pub,rng.choice(flagsets),version=rng.choice([0,1,2,0x80000000,0xffffffff]),sequence=rng.choice([0,1,0x400001,0xffffffff]))
# Witness-v0 scripts with explicit hashing and complete stack ordering.
for i in range(600):
    arguments=[rng.choice([b'',b'\x00',b'\x80',b'\x01',number(rng.randrange(-3,4))]) for _ in range(rng.randrange(0,5))]
    body=bytes(rng.choices(ops,k=rng.randrange(0,12)))
    if i%3==0:body=b'\x63'+body+b'\x68\x51'
    flags=['P2SH','WITNESS']+rng.choice([[],['MINIMALIF'],['MINIMALDATA'],['MINIMALIF','MINIMALDATA']])
    add(f'witness-{i}',b'',b'\x00\x20'+hashlib.sha256(body).digest(),flags,arguments+[body])
# Stack/element/opcount limits and inactive oversized elements.
for size in [0,1,75,76,255,256,519,520,521,999,1000,1001]:
    add(f'element-{size}',b'',push(b'\x01'*size)+b'\x75\x51',[])
    add(f'inactive-element-{size}',b'',b'\x00\x63'+push(b'\x01'*size)+b'\x68\x51',[])
for size in [199,200,201,202,999,1000,1001]:
    add(f'opcount-{size}',b'',b'\x61'*size+b'\x51',[])
    add(f'stack-{size}',b'',b'\x51'*size,[])
# The complete oracle has actual Core signature-policy behavior.
for edge in json.loads((ROOT/'tests/fixtures/bitcoin/der-edges.json').read_text())['cases']:
    for flags in [['LOW_S'],['LOW_S','NULLFAIL'],['DERSIG']]:
        add('der-'+edge['name']+'-'+str(flags),push(bytes.fromhex(edge['der'])+b'\x01'),b'\x00\xac\x91',flags)
print('Prepared',len(requests),'differential cases',flush=True)
reference=subprocess.run([oracle],input='\n'.join(core)+'\n',capture_output=True,text=True,check=True)
expected=[bool(int(line.split()[0])) for line in reference.stdout.splitlines()]
assert len(expected)==len(requests)
with tempfile.TemporaryDirectory() as directory:
    path=Path(directory)/'requests.json';path.write_text(json.dumps(requests))
    result=subprocess.run([str(ROOT/'.lake/build/bin/bitcoin-wire-demo'),str(path)],capture_output=True,text=True,check=True)
    actual=json.loads(result.stdout)
assert len(actual)==len(requests)
assert all(type(value) is bool for value in actual), 'Expected Boolean Script results'
failures=[{'name':name,'actual':a,'expected':e,'request':req,'core':line} for name,a,e,req,line in zip(names,actual,expected,requests,core) if a!=e]
print('Acceptance counts: Core',sum(expected),'Dovetail',sum(a is True for a in actual),flush=True)
print('Failures:',len(failures),json.dumps(failures[:8]),flush=True)
options.output.write_text(json.dumps({'seed':28092026,'count':len(requests),'accepted':sum(expected),'failures':failures},indent=2)+'\n')
assert not failures
