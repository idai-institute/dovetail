"""Optional fixture regeneration, requiring cryptography/OpenSSL.

Public test key 1 and test nonce 2 are deliberately disclosed. No production
keys or coins are used. Sighashes are constructed independently of Lean.
Normal regression runs only read the frozen JSON and use the standard library.
"""
import hashlib
import json
from pathlib import Path

import cryptography
from cryptography.hazmat.backends.openssl.backend import backend
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils


def sha(raw):
    return hashlib.sha256(raw).digest()


def double(raw):
    return sha(sha(raw))


def vector(raw):
    assert len(raw) < 253
    return bytes([len(raw)]) + raw


def tagged(tag, raw):
    h = sha(tag.encode())
    return sha(h + h + raw)


key = ec.derive_private_key(1, ec.SECP256K1())
pub = key.public_key().public_bytes(serialization.Encoding.X962,
                                    serialization.PublicFormat.CompressedPoint)
key_hash = hashlib.new('ripemd160', sha(pub)).digest()
code = bytes.fromhex('76a914') + key_hash + bytes.fromhex('88ac')
prevout = double(b'Dovetail public signature integration fixture') + bytes(4)
version, sequence, locktime = bytes.fromhex('02000000'), b'\xff' * 4, bytes(4)
amount = 10000


def output(value):
    return value.to_bytes(8, 'little') + vector(b'\x51')


def transaction(sig=b'', witness=(), value=9000):
    raw = (version + (b'\x00\x01' if witness else b'') + b'\x01' + prevout +
           vector(sig) + sequence + b'\x01' + output(value))
    if witness:
        raw += bytes([len(witness)]) + b''.join(vector(w) for w in witness)
    return raw + locktime


def ecdsa(digest):
    return key.sign(digest, ec.ECDSA(utils.Prehashed(hashes.SHA256()))) + b'\x01'


legacy_hash = double(version + b'\x01' + prevout + vector(code) + sequence +
                     b'\x01' + output(9000) + locktime + bytes.fromhex('01000000'))
legacy_sig = vector(ecdsa(legacy_hash)) + vector(pub)
witness_hash = double(version + double(prevout) + double(sequence) + prevout +
                      vector(code) + amount.to_bytes(8, 'little') + sequence +
                      double(output(9000)) + locktime + bytes.fromhex('01000000'))
witness = (ecdsa(witness_hash), pub)
witness_program = b'\x00\x14' + key_hash
tap_program = b'\x51\x20' + pub[1:]
tap_hash = tagged('TapSighash', b'\x00\x00' + version + locktime + sha(prevout) +
                  sha(amount.to_bytes(8, 'little')) + sha(vector(tap_program)) +
                  sha(sequence) + sha(output(9000)) + b'\x00' + bytes(4))
order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
point = ec.derive_private_key(2, ec.SECP256K1()).public_key().public_numbers()
nonce = 2 if point.y % 2 == 0 else order - 2
r = point.x.to_bytes(32, 'big')
challenge = int.from_bytes(tagged('BIP0340/challenge', r + pub[1:] + tap_hash), 'big') % order
schnorr = r + ((nonce + challenge) % order).to_bytes(32, 'big')

cases = []


def case(name, script, raw, accepted, value=amount):
    cases.append({'name': name, 'request': {'kind': 'apply-transaction', 'hex': raw.hex(),
                  'height': 800000, 'time': 2000000000,
                  'spent': [{'value': value, 'script': script.hex()}]},
                  'accepted': accepted, 'fee': value - 9000 if accepted else None})


for name, program, sig, wit in [('legacy', code, legacy_sig, ()),
                                ('witness-v0', witness_program, b'', witness),
                                ('taproot-key', tap_program, b'', (schnorr,))]:
    case(name + '-valid', program, transaction(sig, wit), True)
    case(name + '-changed-output', program, transaction(sig, wit, 9001), False)
    case(name + '-changed-input-amount', program, transaction(sig, wit),
         name == 'legacy', amount + 1)
case('witness-v0-missing-witness', witness_program, transaction(), False)
case('taproot-missing-witness', tap_program, transaction(), False)
case('op-return', b'\x6a', transaction(), False)
case('op-true', b'\x51', transaction(), True)
addition = bytes.fromhex('04ffffff7f7693')
case('overflow-result-dropped', addition + b'\x75\x51', transaction(), True)
case('overflow-result-reused-as-operand', addition + b'\x8b', transaction(), False)

data = {'generator': {'cryptography': cryptography.__version__, 'openssl': backend.openssl_version_text()},
        'scope': 'Public test keys and supplied UTXO context, not a historical-chain replay.',
        'cases': cases}
Path(__file__).with_name('concrete-spends.json').write_text(json.dumps(data, indent=2) + '\n')
