"""Translate pinned Core Script fixtures using Core's documented test format."""
import hashlib
import json
from pathlib import Path
import re

FIXTURES = Path(__file__).resolve().parent / 'fixtures/bitcoin'
OPCODES = json.loads((FIXTURES/'script-opcodes.json').read_text())


def compact(n):
    return (bytes([n]) if n < 253 else b'\xfd'+n.to_bytes(2,'little') if n <= 65535
            else b'\xfe'+n.to_bytes(4,'little') if n <= 0xffffffff else b'\xff'+n.to_bytes(8,'little'))


def vector(raw):
    return compact(len(raw))+raw


def push(raw):
    n = len(raw)
    return ((bytes([n]) if n < 76 else b'\x4c'+bytes([n]) if n <= 255
             else b'\x4d'+n.to_bytes(2,'little') if n <= 65535 else b'\x4e'+n.to_bytes(4,'little'))+raw)


def number(n):
    if not n:
        return b''
    size=(abs(n).bit_length()+8)//8
    raw=bytearray(abs(n).to_bytes(size,'little'))
    raw[-1] |= 128 if n<0 else 0
    return bytes(raw)


def assemble(source):
    out=bytearray()
    for token in re.findall(r"'[^']*'|\S+", source):
        if token.startswith('0x'):
            out.extend(bytes.fromhex(token[2:]))
        elif token.startswith("'"):
            out.extend(push(token[1:-1].encode()))
        elif re.fullmatch(r'-?\d+', token):
            n=int(token)
            out.extend(b'\x4f' if n == -1 else bytes([80+n]) if 1 <= n <= 16 else push(number(n)))
        else:
            out.append(OPCODES[token.removeprefix('OP_')])
    return bytes(out)


def hash256(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def tagged(tag, raw):
    digest=hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(digest+digest+raw).digest()


def spending_transaction(script_sig, script_pubkey, witness, amount):
    # keep: Exactly Core test/util/transaction_utils.cpp's credit/spend constructors.
    credit=(b'\x01\0\0\0\x01'+b'\0'*32+b'\xff'*4+vector(b'\0\0')+b'\xff'*4+
            b'\x01'+amount.to_bytes(8,'little')+vector(script_pubkey)+b'\0'*4)
    spend=(b'\x01\0\0\0'+(b'\0\x01' if witness else b'')+b'\x01'+hash256(credit)+b'\0'*4+
           vector(script_sig)+b'\xff'*4+b'\x01'+amount.to_bytes(8,'little')+b'\0')
    if witness:
        spend += compact(len(witness))+b''.join(vector(w) for w in witness)
    return spend+b'\0'*4
