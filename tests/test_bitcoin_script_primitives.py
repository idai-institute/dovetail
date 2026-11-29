"""Independent hash-library and signed-magnitude boundary checks.

These runtime tests are correspondence evidence, not cryptographic security
proofs or a substitute for the missing Script interpreter/signature checks.
"""
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(0xD07E7A11)
payloads = [b'', b'abc', b'message digest', bytes(range(256))]
payloads += [rng.randbytes(n) for n in
             [1, 2, 3, 54, 55, 56, 57, 63, 64, 65, 119, 120, 127,
              128, 129, 255, 256, 511, 512, 1024, 4096]]
requests = [{'kind': 'script-hash', 'hex': b.hex()} for b in payloads]


def encode(n):
    if n == 0:
        return b''
    # keep: Reserve a sign bit, using Python's independent integer conversion.
    size = (abs(n).bit_length() + 1 + 7) // 8
    raw = bytearray(abs(n).to_bytes(size, 'little'))
    raw[-1] |= 128 if n < 0 else 0
    return bytes(raw)


def decode(raw):
    if not raw:
        return 0
    magnitude = int.from_bytes(raw, 'little') & ((1 << (8 * len(raw) - 1)) - 1)
    return -magnitude if raw[-1] & 128 else magnitude


values = [0, 1, -1, 127, -127, 128, -128, 255, -255, 256, -256]
values += [sign * (2**k + offset) for k in [15, 16, 23, 24, 31, 32, 63, 64, 127]
           for offset in [-1, 0, 1] for sign in [-1, 1]]
raw_numbers = [encode(n) for n in values]
raw_numbers += [bytes([n]) for n in range(256)]
raw_numbers += [rng.randbytes(n) for n in range(2, 33) for _ in range(4)]
raw_numbers += [b'\0' * n + b'\x80' for n in [0, 1, 4, 5, 519, 520]]
raw_numbers += [b'\1' + b'\0' * n for n in [4, 5, 520]]
for index, raw in enumerate(raw_numbers):
    requests.append({'kind': 'script-number', 'hex': raw.hex(),
                     'value': values[index % len(values)]})

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'requests.json'
    path.write_text(json.dumps(requests))
    run = subprocess.run(['lake', 'exe', 'bitcoin-wire-demo', str(path)], cwd=ROOT,
                         capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    results = json.loads(run.stdout)
assert len(results) == len(requests)
for raw, result in zip(payloads, results):
    sha256 = hashlib.sha256(raw).digest()
    assert result == {
        'sha1': hashlib.sha1(raw).hexdigest(),
        'ripemd160': hashlib.new('ripemd160', raw).hexdigest(),
        'hash160': hashlib.new('ripemd160', sha256).hexdigest(),
        'sha256': sha256.hex(),
    }, (len(raw), result)
for index, (raw, result) in enumerate(zip(raw_numbers, results[len(payloads):])):
    value = decode(raw)
    minimal = raw == encode(value)
    assert result == {
        'value': value,
        'truth': value != 0,
        'minimal': minimal,
        'encoded': encode(values[index % len(values)]).hex(),
        'number4': value if len(raw) <= 4 else None,
        'minimal4': value if len(raw) <= 4 and minimal else None,
        'number5': value if len(raw) <= 5 else None,
    }, (raw.hex(), result)
print(f'Bitcoin Script primitives passed: {len(payloads)} independent hash vectors '
      f'and {len(raw_numbers)} signed-magnitude cases.')
