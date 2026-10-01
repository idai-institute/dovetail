#!/usr/bin/env python3
"""A fixed requester specification survives candidate relabeling and tampering."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
import specification as request_tools

# An orphan compiled local library is not promoted to a trusted dependency merely
# because its source is absent or its namespace is outside Dovetail.
try:
    request_tools.checked_local_modules({'module_files': [
        ('UnreplayedFixture', str(ROOT/'.lake/build/lib/lean/UnreplayedFixture.olean'))]})
except ValueError as error:
    assert 'outside kernel replay' in str(error)
else:
    raise AssertionError('An orphan local object bypassed request proof replay')


def run(args, accepted=True):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    assert (result.returncode == 0) == accepted, result.stdout + result.stderr
    return result


files = []


def create(name, content):
    path = ROOT/'Dovetail'/name
    with path.open('x') as handle:
        handle.write(content)
    files.append(path)
    return path


try:
    support = create('RequestSupportFixture.lean', '''namespace Dovetail.RequestSupportFixture
def horizon : Nat := 2
end Dovetail.RequestSupportFixture
''')
    create('RequestSpecFixture.lean', '''import Dovetail.Protocol.Verification
import Dovetail.RequestSupportFixture
namespace Dovetail.RequestSpecFixture
def request : Verification.Specification 3 where
  requirements M := [⟨"execution/requested-horizon", M.context.horizon = RequestSupportFixture.horizon⟩]
  nonempty _ := by simp
  unique_names _ := by simp
end Dovetail.RequestSpecFixture
''')
    with tempfile.TemporaryDirectory() as directory:
        request = Path(directory)/'request.json'
        # Seal before the candidate even exists; candidate changes are deliberately
        # outside this closure. The source of target horizon is included transitively.
        run([sys.executable, 'scripts/specification.py', 'Dovetail.RequestSpecFixture',
             'Dovetail.RequestSpecFixture.request', str(request)])
        digest = hashlib.sha256(request.read_bytes()).hexdigest()
        candidate = create('RequestCandidateFixture.lean', '''import Dovetail.RequestSpecFixture
import Dovetail.Examples.UseCases.Plurality
noncomputable section
namespace Dovetail.RequestCandidateFixture
open Verification Examples.UseCases
def good := RequestSpecFixture.request.bundle Plurality.setup.model
theorem goodProof : Certificate good := by
  intro r member
  simp only [good, Specification.bundle, RequestSpecFixture.request, List.mem_singleton] at member
  subst r
  rfl
-- Same label, a trivial but valid proposition, and a fully checked certificate.
def bad : Bundle 3 := ⟨Plurality.setup.model,
  [⟨"execution/requested-horizon", True⟩], by simp, by simp⟩
theorem badProof : Certificate bad := by
  intro r member
  simp only [bad, List.mem_singleton] at member
  subst r
  trivial
end Dovetail.RequestCandidateFixture
''')
        manifest = Path(directory)/'candidate.json'

        def check(which, accepted, diagnostic='', flags=None, command='inspect',
                  module='Dovetail.RequestCandidateFixture'):
            manifest.write_text(json.dumps({'schema': 'dovetail-verification-v1',
                'module': module,
                'bundle': module + '.' + which,
                'certificate': module + '.' + which + 'Proof',
                'assumptions': []}))
            if flags is None:
                flags = ['--specification', str(request), '--specification-sha256', digest]
            result = run([sys.executable, 'scripts/dovetail.py', command, str(manifest), '--json', *flags], accepted)
            report = json.loads(result.stdout)
            if diagnostic:
                assert diagnostic in report['error'], report
            if accepted:
                assert report['specification_status'] == ('matched' if flags else 'self-declared'), report
                assert report['request_satisfied'] == bool(flags and command != 'inspect'), report
            return report

        check('good', True, command='check-request')
        check('good', False, 'check-request requires', flags=[], command='check-request')
        check('bad', False, 'do not match the trusted specification')
        check('bad', True, flags=[])
        create('RequestShadowCandidateFixture.lean', """import Dovetail.Examples.UseCases.Plurality
noncomputable section
namespace Dovetail
-- Copy the trusted declaration name, while omitting its defining module.
def RequestSpecFixture.request : Verification.Specification 3 where
  requirements _ := [⟨"execution/requested-horizon", True⟩]
  nonempty _ := by simp
  unique_names _ := by simp
namespace RequestShadowCandidateFixture
open Verification Examples.UseCases
def good := RequestSpecFixture.request.bundle Plurality.setup.model
theorem goodProof : Certificate good := by
  intro r member
  simp only [good, Specification.bundle, RequestSpecFixture.request, List.mem_singleton] at member
  subst r
  trivial
end RequestShadowCandidateFixture
end Dovetail
""")
        check('good', False, 'does not import the sealed specification module',
              module='Dovetail.RequestShadowCandidateFixture')
        check('good', False, 'digest mismatch', flags=[
            '--specification', str(request), '--specification-sha256', '0' * 64])
        check('good', False, 'requires both', flags=['--specification', str(request)])
        original = support.read_text()
        support.write_text(original.replace(':= 2', ':= 3'))
        check('good', False, 'specification source changed')
        support.write_text(original)
        # Proof-only changes are permitted: the candidate is not sealed.
        candidate.write_text(candidate.read_text() + '\n-- Candidate revision\n')
        check('good', True)
finally:
    for path in reversed(files):
        path.unlink()

print('Passed: sealed request replay, relabeling rejection, source/dependency pinning, digest checks, and candidate revision.')
