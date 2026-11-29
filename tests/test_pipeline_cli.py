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
packaged = json.loads((ROOT/'protocols/sealed-auction.json').read_text())
theoretical = json.loads((ROOT/'protocols/theoretical-assumptions.json').read_text())
plurality = json.loads((ROOT/'protocols/use-cases/plurality.json').read_text())
base = {key: value for key, value in packaged.items() if key != 'assumption_audit'}
base['schema'] = 'dovetail-verification-v2'
checks = 0

# keep: A claim cannot hide the certificate's dependencies by reusing its report key.
from types import SimpleNamespace
collision = {'external_contracts': [{'name': 'required'}],
             'conditional_arguments': [{'name': 'model-certificate', 'dependencies': []}],
             'certificate_dependencies': ['required']}
policy = SimpleNamespace(allow_assumption=['required'], allow_package=[], ban_assumption=['required'],
                         ban_package=[], claim=[], strict_assumptions=True)
try:
    cli.check_assumption_policy(collision, [], policy)
except ValueError as error:
    assert 'model-certificate' in str(error)
    checks += 1
else:
    raise AssertionError('A claim shadowed certificate policy dependencies')

with tempfile.TemporaryDirectory() as directory:
    manifest = Path(directory)/'protocol.json'
    for changes in [[], {'module': '../Escape'}, {'certificate': 'x\n#print axioms x'},
                    {'assumptions': 'implicit'}, {'schema': 'unknown'}, {'assurance': 'x; bad'},
                    {'schema': 'dovetail-verification-v1'}]:
        candidate = changes if isinstance(changes, list) else {**base, **changes}
        manifest.write_text(json.dumps(candidate))
        try:
            cli.check_manifest(manifest)
        except ValueError:
            checks += 1
        else:
            raise AssertionError(f'Invalid manifest accepted: {candidate}')

    def check(data, accepted, diagnostic='', flags=(), command='inspect', auction=True):
        global checks
        manifest.write_text(json.dumps(data))
        result = subprocess.run([sys.executable, str(ROOT/'scripts/dovetail.py'), command, str(manifest), '--json', *flags],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        report = json.loads(result.stdout)
        assert (result.returncode == 0) == accepted, (result.stdout, result.stderr)
        expected_status = ('verified' if command == 'check' else 'inspected') if accepted else 'failed'
        assert report['status'] == expected_status, report
        if diagnostic:
            assert diagnostic in report.get('error', ''), report
        if accepted:
            assert len(report['source_sha256']) == 64
            assert len(report['manifest_sha256']) == 64
            if command == 'check':
                assert report['kernel_checked_declarations'] > 0
                assert report['proof_body_status'] == 'kernel-replayed'
            else:
                assert report['kernel_checked_declarations'] is None
                assert report['proof_body_status'] == 'not-replayed'
            if auction:
                assert report['requirement_count'] == 36
                assert len(report['requirements']) == report['requirement_count']
                assert 'server/materialized-ledger-consistency' in report['requirements']
                assert {'settlement/exact-payment-balance',
                        'mechanism/arbitrary-size-funded-accounting-identity',
                        'accounting/derived-ledger-identity-all-profiles',
                        'accounting/derived-ledger-identity-coalition-paths',
                        'participation/execution-outside-option'} <= set(report['requirements'])
                assert 'privacy/adaptive-coalitions-before-release' in report['requirements']
                assert 'privacy/adaptive-coalitions-before-release' in report['evidence']
            if data['schema'] in ('dovetail-verification-v2', 'dovetail-verification-v3'):
                assurance = report['assurance']
                assert len(assurance['external_contracts']) == 5
                assert all(c['status'] == 'external-obligation' for c in assurance['external_contracts'])
                assert all(c['status'] == 'proved' for c in assurance['established_contracts'])
                assert report['deployment_status'] == 'external-obligations-remain'
                arguments = {c['name']: c for c in assurance['conditional_arguments']}
                assert arguments['deployment/physical-deadline']['dependencies'] == [
                    'atomic-durable-storage', 'bounded-service-windows']
        checks += 1

    # keep: One small, genuine certificate exercises the public proof-body replay path.
    check(plurality, True, command='check', auction=False)
    check(base, True)
    check(packaged, False, 'Assumption policy rejected', flags=['--strict-assumptions'])
    check(packaged, True, flags=['--strict-assumptions', '--model-only'])
    check(packaged, True, flags=['--allow-package', 'funded-settlement', '--claim', 'deployment/escrow-conservation'])
    check(packaged, True, flags=['--allow-package', 'funded-settlement', '--ban-assumption', 'sealed-server-observations', '--claim', 'deployment/escrow-conservation'])
    check(packaged, False, 'Assumption policy rejected', flags=['--allow-package', 'funded-settlement', '--claim', 'deployment/auction-transition', '--ban-assumption', 'atomic-durable-storage'])
    check(packaged, False, 'Assumption policy rejected', flags=['--allow-package', 'responsive-service'])
    check(packaged, False, 'Assumption policy rejected', flags=['--allow-package', 'funded-settlement', '--claim', 'deployment/auction-transition', '--ban-package', 'durable-state'])
    check(packaged, False, 'Unknown assumption', flags=['--ban-assumption', 'typo'])
    check(packaged, False, 'Unknown package', flags=['--allow-package', 'typo'])
    check(packaged, False, 'Unknown claim', flags=['--claim', 'typo'])
    check(base, False, 'requires a v3', flags=['--strict-assumptions'])
    check(packaged, False, 'Banned logical axiom', flags=['--ban-logical-axiom', 'Classical.choice'])
    legacy = {key: value for key, value in base.items() if key != 'assurance'}
    legacy['schema'] = 'dovetail-verification-v1'
    check(legacy, True)
    fixture = ROOT/'Dovetail/CliRejectionFixture.lean'
    # keep: Exclusive creation protects an unrelated file if the name is already occupied.
    with fixture.open('x') as handle:
        handle.write(r'''import Dovetail.Examples.AuctionAssumptions
import Dovetail.Examples.TheoreticalAssumptions
open Lean PrettyPrinter
namespace Dovetail.CliRejectionFixture
@[app_unexpander List.cons]
def hideRollbackDependency : PrettyPrinter.Unexpander
  | `($(_) "hardware/no-rollback" []) => `([])
  | _ => throw ()
-- These rules intercepted the commands used by the old source-generated
-- verifier.  A target module must not be able to replace verifier output.
macro_rules
  | `(run_cmd Dovetail.Verification.Metadata.emitRequirements $name) =>
      `(#eval IO.println "[\"spoofed/requirement\"]")
  | `(run_cmd Dovetail.Verification.Metadata.emitAssurance $name) =>
      `(#eval IO.println "[[[\"hardware/no-rollback\",\"spoofed\"]],[],[[\"register/version-advances\",\"spoofed\",[]]],[]]")
  | `(run_cmd Dovetail.Verification.Metadata.emitPackages $name) =>
      `(#eval IO.println "[]")
axiom unsupported : False
theorem forged : Verification.Certificate Examples.Auction.Complete.bundle := False.elim unsupported
theorem unfinished : Verification.Certificate Examples.Auction.Complete.bundle := by sorry
theorem wrong : True := True.intro
noncomputable def forgedAssurance : Verification.Assurance Examples.Auction.Complete.bundle := False.elim unsupported
noncomputable def unfinishedAssurance : Verification.Assurance Examples.Auction.Complete.bundle := by sorry
noncomputable def wrongBundleAssurance : Verification.Assurance Examples.Auction.bundle := by
  sorry
noncomputable def forgedAudit : Verification.AssumptionAudit Examples.Auction.Complete.bundle where
  assurance := Examples.Auction.Complete.assurance
  packages := False.elim unsupported
  unique_packages := False.elim unsupported
noncomputable def unfinishedAudit : Verification.AssumptionAudit Examples.Auction.Complete.bundle where
  assurance := Examples.Auction.Complete.assurance
  packages := by sorry
  unique_packages := by sorry
end Dovetail.CliRejectionFixture
''')
    try:
        for theorem, diagnostic in [('forged', 'Unexpected axiom'), ('unfinished', 'sorryAx'), ('wrong', 'type mismatch')]:
            check({**base, 'module': 'Dovetail.CliRejectionFixture',
                   'certificate': f'Dovetail.CliRejectionFixture.{theorem}'}, False, diagnostic)
        for assurance, diagnostic in [('forgedAssurance', 'Unexpected axiom'),
                                      ('unfinishedAssurance', 'sorryAx'),
                                      ('wrongBundleAssurance', 'type mismatch')]:
            check({**base, 'module': 'Dovetail.CliRejectionFixture',
                   'assurance': f'Dovetail.CliRejectionFixture.{assurance}'}, False, diagnostic)
        for audit, diagnostic in [('forgedAudit', 'Unexpected axiom'),
                                  ('unfinishedAudit', 'sorryAx'), ('wrong', 'type mismatch')]:
            check({**packaged, 'module': 'Dovetail.CliRejectionFixture',
                   'assumption_audit': f'Dovetail.CliRejectionFixture.{audit}'}, False, diagnostic)
        # keep: Policy metadata must come from typed constructors decoded by the
        # precompiled backend.  The unexpander and command macros above both
        # made older source-generated verifiers accept this banned claim.
        check({**theoretical, 'module': 'Dovetail.CliRejectionFixture'}, False,
              'Assumption policy rejected', flags=[
                  '--allow-package', 'untampered-hardware', '--ban-assumption', 'hardware/no-rollback',
                  '--claim', 'register/version-advances'])
    finally:
        fixture.unlink()

    # keep: A malformed helper with no added axiom must be rejected when the public
    # command replays a dependent certificate.
    fixture = ROOT/'Dovetail/KernelReplayRejectionFixture.lean'
    with fixture.open('x') as handle:
        handle.write(r'''import Dovetail.Examples.UseCases.Plurality
open Lean Elab Command Meta
namespace Dovetail.KernelReplayRejectionFixture
open Dovetail.Examples.UseCases
noncomputable def impossibleBundle : Dovetail.Verification.Bundle 3 :=
  ⟨Plurality.bundle.model, [⟨"impossible/false", False⟩], by simp, by simp⟩
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  addDecl (.thmDecl {
    name := `Dovetail.KernelReplayRejectionFixture.uncheckedFalse
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro })
theorem indirectCertificate : Dovetail.Verification.Certificate impossibleBundle :=
  False.elim uncheckedFalse
end Dovetail.KernelReplayRejectionFixture
''')
    try:
        check({**plurality, 'module': 'Dovetail.KernelReplayRejectionFixture',
               'bundle': 'Dovetail.KernelReplayRejectionFixture.impossibleBundle',
               'certificate': 'Dovetail.KernelReplayRejectionFixture.indirectCertificate'},
              False, 'Kernel replay rejected', command='check', auction=False)
    finally:
        fixture.unlink()

print(f'Passed: {checks} CLI checks, including rejection of added axioms, unfinished proofs, wrong types, invalid assurance proofs, and unchecked proof bodies.')
