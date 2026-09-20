#!/usr/bin/env python3
"""Exercise real Lean rejection paths, not just manifest parsing."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('dovetail_cli', ROOT/'scripts/dovetail.py')
cli = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)
base = json.loads((ROOT/'protocols/sealed-auction.json').read_text())
checks = 0

with tempfile.TemporaryDirectory() as directory:
    manifest = Path(directory)/'protocol.json'
    for changes in [[], {'module': '../Escape'}, {'certificate': 'x\n#print axioms x'},
                    {'assumptions': 'implicit'}, {'schema': 'unknown'}]:
        candidate = changes if isinstance(changes, list) else {**base, **changes}
        manifest.write_text(json.dumps(candidate))
        try:
            cli.check_manifest(manifest)
        except ValueError:
            checks += 1
        else:
            raise AssertionError(f'Invalid manifest accepted: {candidate}')

    def check(data, accepted, diagnostic=''):
        global checks
        manifest.write_text(json.dumps(data))
        result = subprocess.run([sys.executable, str(ROOT/'scripts/dovetail.py'), 'check', str(manifest), '--json'],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        report = json.loads(result.stdout)
        assert (result.returncode == 0) == accepted, (result.stdout, result.stderr)
        assert report['status'] == ('verified' if accepted else 'failed'), report
        if diagnostic:
            assert diagnostic in report.get('error', ''), report
        if accepted:
            assert len(report['source_sha256']) == 64
            assert 'privacy/adaptive-coalitions-before-release' in report['evidence']
        checks += 1

    check(base, True)
    fixture = ROOT/'Dovetail/CliRejectionFixture.lean'
    # Exclusive creation protects an unrelated file if the name is already occupied.
    with fixture.open('x') as handle:
        handle.write('''import Dovetail.Examples.SealedAuction
namespace Dovetail.CliRejectionFixture
axiom unsupported : False
theorem forged : Verification.Certificate Examples.Auction.bundle := False.elim unsupported
theorem unfinished : Verification.Certificate Examples.Auction.bundle := by sorry
theorem wrong : True := True.intro
end Dovetail.CliRejectionFixture
''')
    try:
        for theorem, diagnostic in [('forged', 'Unexpected axiom'), ('unfinished', 'sorryAx'), ('wrong', 'type mismatch')]:
            check({**base, 'module': 'Dovetail.CliRejectionFixture',
                   'certificate': f'Dovetail.CliRejectionFixture.{theorem}'}, False, diagnostic)
    finally:
        fixture.unlink()

print(f'Passed: {checks} CLI checks, including real rejection of added axioms, unfinished proofs and wrong certificate types.')
