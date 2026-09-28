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
rng=random.Random(34228092026)
header=(options.core_source/'src/script/interpreter.h').read_text()
flagbits={name:1<<int(bit) for name,bit in re.findall(r'SCRIPT_VERIFY_(\w+)\s*=\s*\(1U << (\d+)\)',header)}
cases=[]
def add(name,script,args=(),flags=(),leaf=0xc0,annex=None,mutate=False):
    cases.append((name,script,list(args),['P2SH','WITNESS','TAPROOT',*flags],leaf,annex,mutate))
for op in range(256):
    args=[b'\x01',b'\x02',b'\x03']
    for flags in [[],['DISCOURAGE_OP_SUCCESS']]:
        add('opcode-'+str(op)+'-'+str(flags),bytes([op])+b'\x75\x75\x51',args,flags)
for i in range(400):
    script=bytes(rng.choices(range(79,255),k=rng.randrange(0,15)))
    if i%4==0:script=b'\x00\x63'+script+b'\x68\x51'
    args=[rng.choice([b'',b'\x00',b'\x80',b'\x01',number(rng.randrange(-4,5))]) for _ in range(rng.randrange(0,6))]
    flags=rng.choice([[],['DISCOURAGE_OP_SUCCESS'],['MINIMALDATA'],['DISCOURAGE_UPGRADABLE_PUBKEYTYPE']])
    add('random-'+str(i),script,args,flags,annex=(b'\x50'+rng.randbytes(i%12) if i%2 else None))
for length in [0,1,31,32,33,64,65,520,521]:
    for signature in [b'',b'\x01',b'\x01'*64]:
        for flags in [[],['DISCOURAGE_UPGRADABLE_PUBKEYTYPE']]:
            add(f'checksig-key-{length}-sig-{len(signature)}-{flags}',b'\xac',[signature,b'\x02'*length],flags)
for repeats in [1,2,3,4,5,10,25]:
    # Duplicate a signature, push an upgrade key, CHECKSIGVERIFY, then return true.
    script=(b'\x76\x01\x02\xad'*repeats)+b'\x75\x51'
    add('signature-budget-'+str(repeats),script,[b'\x01'])
for size in [519,520,521,999,1000,1001]:
    add('op-success-overwide-'+str(size),b'\x50',[b'\x01'*size])
    add('op-success-stack-'+str(size),b'\x50',[b'\x01']*size)
    add('stack-'+str(size),b'\x75\x51',[b'\x01']*size)
for leaf in [0,0x50,0xc2,0xfe]:
    for flags in [[],['DISCOURAGE_UPGRADABLE_TAPROOT_VERSION']]:
        add(f'future-leaf-{leaf}-{flags}',b'\x6a',[],flags,leaf=leaf)
for script in [b'\x4c\x02\x50',b'\x50\x4c',b'\x00\x63\x50',b'\xff\x50',b'\x4c\x00\x50']:
    add('success-scanning-'+script.hex(),script)
for i in range(12):add('invalid-control-'+str(i),b'\x51',mutate=True)
params='\n'.join(f'taproot {script.hex() or "-"} {leaf}' for _,script,_,_,leaf,_,_ in cases)+'\n'
lines=subprocess.check_output([oracle],input=params,text=True).splitlines()
assert len(lines)==len(cases)
requests=[];core=[];names=[]
for case,line in zip(cases,lines):
    name,script,args,flags,leaf,annex,mutate=case
    pubhex,controlhex=line.split();pub=bytes.fromhex(pubhex);control=bytearray.fromhex(controlhex)
    if mutate:control[1]^=1
    witness=args+[script,bytes(control)]+([] if annex is None else [annex])
    raw=spending_transaction(b'',pub,witness,100)
    requests.append({'kind':'verify-script','hex':raw.hex(),'spent':[{'value':100,'script':pubhex}],'index':0,'flags':flags})
    core.append(f'{raw.hex()} {pubhex} 100 {sum(flagbits[f] for f in flags)}');names.append(name)
print('Prepared',len(requests),'Taproot cases with Core-generated commitments',flush=True)
result=subprocess.run([oracle],input='\n'.join(core)+'\n',capture_output=True,text=True,check=True)
expected=[bool(int(line.split()[0])) for line in result.stdout.splitlines()]
assert len(expected)==len(requests)
with tempfile.TemporaryDirectory() as directory:
    path=Path(directory)/'requests.json';path.write_text(json.dumps(requests))
    result=subprocess.run([str(ROOT/'.lake/build/bin/bitcoin-wire-demo'),str(path)],capture_output=True,text=True,check=True)
    actual=json.loads(result.stdout)
assert len(actual)==len(requests)
assert all(type(value) is bool for value in actual), 'Expected Boolean Script results'
failures=[{'name':name,'actual':a,'expected':e,'request':req} for name,a,e,req in zip(names,actual,expected,requests) if a!=e]
print('Acceptance counts: Core',sum(expected),'Dovetail',sum(a is True for a in actual),flush=True)
print('Failures:',len(failures),json.dumps(failures[:8]),flush=True)
options.output.write_text(json.dumps({'seed':34228092026,'count':len(requests),'accepted':sum(expected),'failures':failures},indent=2)+'\n')
assert not failures
