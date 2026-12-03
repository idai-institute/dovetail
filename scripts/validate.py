#!/usr/bin/env python3
"""Portable full validation: run under the pinned Lean toolchain (see README).

With --core, check the source inventory, generated catalog, exploration results,
library build, axiom audit, library references and concrete request templates.
This is the check run on every push. Without it, also run every regression,
executable demonstration, CLI test, whole-library kernel replay and protocol
manifest, and rewrite the recorded reports."""
import argparse
import json
import importlib.util
import tempfile
from pathlib import Path
import subprocess
import sys

from validation_evidence import Evidence

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--core', action='store_true',
                    help='check the library, audit, references and concrete request templates')
parser.add_argument('--evidence-dir', type=Path,
                    help='write a new evidence directory outside the source checkout')
parser.add_argument('--require-clean', action='store_true',
                    help='require evidence inputs to match HEAD (used by CI)')
ARGS = parser.parse_args()
if ARGS.require_clean and ARGS.evidence_dir is None:
    parser.error('--require-clean requires --evidence-dir')
RECORDER = None

def command(args, log=None, check=None):
    if args[:3] == ['lake', 'env', 'lean']:
        args = [sys.executable, 'scripts/lean_run.py', *args[3:]]
    result = (RECORDER.run(args) if RECORDER else
              subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
    if log:
        (ROOT/log).write_text(result.stdout)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    if RECORDER and check:
        RECORDER.passed(check)
    print('Passed: ' + ' '.join(args))
    return result.stdout


def validate():
    # keep: Every production module must be reachable by the audited umbrella.
    imports = set((ROOT/'Dovetail.lean').read_text().splitlines())
    modules = {'import ' + str(p.relative_to(ROOT).with_suffix('')).replace('/', '.')
               for p in (ROOT/'Dovetail').rglob('*.lean')}
    missing = modules - imports
    if missing:
        raise SystemExit('Unaudited library modules: ' + ', '.join(sorted(missing)))
    print(f'Passed: umbrella covers all {len(modules)} library modules')
    command([sys.executable, 'scripts/library.py', '--check'], check='metadata')
    command([sys.executable, 'tests/test_library.py'])
    command([sys.executable, 'tests/test_sybil_search.py'])
    command([sys.executable, 'tests/test_source_fingerprint.py'])
    command([sys.executable, 'tests/test_source_manifest.py'])
    command([sys.executable, 'tests/test_validation_evidence.py'])
    command([sys.executable, 'tests/test_kernel_replay.py'])
    command([sys.executable, 'tests/test_resource_limited_run.py'])

    spec = importlib.util.spec_from_file_location('catalog_generator', ROOT/'scripts/make_catalog.py')
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    with tempfile.TemporaryDirectory() as directory:
        temporary = Path(directory)
        (temporary/'stress').mkdir()
        (temporary/'stress/results.json').write_bytes((ROOT/'stress/results.json').read_bytes())
        generator.ROOT = temporary
        generator.generate()
        for path in ['Catalog.lean', 'stress/coverage.json']:
            if (temporary/path).read_bytes() != (ROOT/path).read_bytes():
                raise SystemExit(f'{path} is stale; run python3 scripts/make_catalog.py')
    print('Passed: catalog regeneration matches')
    command([sys.executable, 'stress/generate_certificates.py'])
    actual = json.loads(command(['node','stress/suite.js']))
    expected = json.loads((ROOT/'stress/results.json').read_text())
    if actual != expected:
        raise SystemExit('Exploration results differ from the recorded run.')
    command(['lake','build','Duper'])
    command(['lake','build'], 'review/build-output.txt', check='production_build')
    command(['lake','env','lean','Audit.lean'], 'review/audit-output.txt', check='axiom_audit')
    command(['lake','env','lean','tests/LibraryReferences.lean'], check='library_references')
    command(['lake', 'env', 'lean', 'tests/EthereumBallotRegressions.lean'], check='ethereum_registry_regressions')
    command(['lake','build','dovetail-audit'])
    command([sys.executable, 'tests/test_library_templates.py'], check='template_instances')
    if ARGS.core:
        print((ROOT/'review/audit-output.txt').read_text().splitlines()[-1])
        print('Core validation passed: inventory, catalog, exploration, library build, axiom audit and request templates.')
        return
    command(['lake','env','lean','Catalog.lean'], 'review/catalog-output.txt')
    command(['lake','env','lean','tests/SemanticRegressions.lean'])
    command(['lake','env','lean','tests/AuditRegressions.lean'])
    command(['lake','env','lean','tests/FinalAuditRegressions.lean'])
    command(['lake','env','lean','tests/GDocFollowupRegressions.lean'])
    command(['lake','env','lean','tests/RedAuditRegressions.lean'])
    command(['lake','env','lean','tests/AuditExtensionRegressions.lean'])
    command(['lake','env','lean','tests/BoundaryRegressions.lean'])
    command(['lake','env','lean','tests/Automation.lean'])
    command(['lake','env','lean','tests/PipelineRegressions.lean'])
    command(['lake','env','lean','tests/AuctionRegressions.lean'])
    command(['lake','env','lean','tests/UseCaseRegressions.lean'])
    command(['lake','env','lean','tests/TheoryRegressions.lean'])
    command(['lake','env','lean','tests/ReliableBroadcastRegressions.lean'])
    command(['lake','env','lean','tests/FrontierRegressions.lean'])
    command(['lake','env','lean','tests/RustMachineRegressions.lean'])
    command(['lake','env','lean','tests/CostSharingRegressions.lean'])
    command(['lake','env','lean','tests/FragmentFundingRegressions.lean'])
    command(['lake','env','lean','tests/MultiUnitRegressions.lean'])
    command(['lake','env','lean','tests/ParticipatoryBudgetingRegressions.lean'])
    command(['lake','env','lean','tests/StablecoinRegressions.lean'])
    command(['lake','env','lean','tests/BitcoinRegressions.lean'])
    command(['lake','env','lean','tests/BitcoinScriptRegressions.lean'])
    command(['lake','env','lean','tests/BitcoinExecutionRegressions.lean'])
    command(['lake','env','lean','tests/BitcoinMiningRegressions.lean'])
    command(['lake','env','lean','docs/examples/Quota.lean'])
    command(['lake','env','lean','docs/examples/RetryPayment.lean'])
    command(['lake','env','lean','--run','docs/examples/ExecutableFragment.lean'])
    command(['lake','build','auction-demo'])
    command([sys.executable, 'tests/test_auction_demo.py'])
    command(['lake', 'build', 'use-cases-demo'])
    command([sys.executable, 'tests/test_use_cases_demo.py'])
    command([sys.executable, 'tests/test_pipeline_cli.py'])
    command([sys.executable, 'tests/test_specification.py'])
    command([sys.executable, 'tests/test_audit_extension_request.py'])
    command(['lake', 'build', 'reliable-broadcast-demo'])
    command([sys.executable, 'tests/test_reliable_broadcast.py'])
    command(['lake', 'build', 'frontier-demo'])
    command([sys.executable, 'tests/test_frontier.py'])
    command(['lake', 'build', 'cost-sharing-demo'])
    command([sys.executable, 'tests/test_cost_sharing.py'])
    command(['lake', 'build', 'fragment-funding-demo'])
    command([sys.executable, 'tests/test_fragment_funding.py'])
    command(['lake', 'build', 'participatory-budgeting-demo'])
    command([sys.executable, 'tests/test_participatory_budgeting.py'])
    command(['lake', 'build', 'dining-cryptographers-demo'])
    command([sys.executable, 'tests/test_dining_cryptographers.py'])
    command(['lake', 'build', 'market-maker-demo'])
    command([sys.executable, 'tests/test_market_maker.py'])
    command(['lake', 'build', 'commit-reveal-beacon-demo'])
    command([sys.executable, 'tests/test_commit_reveal.py'])
    command(['lake', 'build', 'transaction-fee-demo'])
    command([sys.executable, 'tests/test_transaction_fee.py'])
    command(['lake', 'build', 'selfish-mining-demo'])
    command([sys.executable, 'tests/test_selfish_mining.py'])
    command(['lake', 'build', 'timelock-swap-demo'])
    command([sys.executable, 'tests/test_timelock_swap.py'])
    command(['lake', 'build', 'schelling-oracle-demo'])
    command([sys.executable, 'tests/test_schelling_oracle.py'])
    command(['lake', 'build', 'threshold-sharing-demo'])
    command([sys.executable, 'tests/test_threshold_sharing.py'])
    command(['lake', 'build', 'accountable-consensus-demo'])
    command([sys.executable, 'tests/test_accountable_consensus.py'])
    command(['lake', 'build', 'randomised-agreement-demo'])
    command([sys.executable, 'tests/test_randomised_agreement.py'])
    command(['lake', 'build', 'bitcoin-demo'])
    command([sys.executable, 'tests/test_bitcoin.py'])
    command(['lake', 'build', 'bitcoin-wire-demo'])
    command([sys.executable, 'tests/test_bitcoin_wire.py'])
    command([sys.executable, 'tests/test_bitcoin_script_primitives.py'])
    command([sys.executable, 'tests/test_bitcoin_signatures.py'])
    command([sys.executable, 'tests/test_bitcoin_script.py'])
    command([sys.executable, 'tests/test_bitcoin_transaction_scripts.py'])
    command([sys.executable, 'tests/test_bitcoin_concrete.py'])
    if RECORDER:
        RECORDER.passed('regressions')
    # keep: Recheck every production proof body once. Manifest inspection below is then
    # joined to this source-identical library result instead of repeating large
    # dependency closures for every certificate.
    dovetail_spec = importlib.util.spec_from_file_location('dovetail_cli', ROOT/'scripts/dovetail.py')
    dovetail_cli = importlib.util.module_from_spec(dovetail_spec)
    dovetail_spec.loader.exec_module(dovetail_cli)
    replay_source_digest = dovetail_cli.input_digest()
    kernel_output = command([sys.executable, 'scripts/kernel_replay.py'], 'review/kernel.txt')
    try:
        library_replay = json.loads(kernel_output.strip().splitlines()[-1])
    except (IndexError, json.JSONDecodeError) as error:
        raise SystemExit(f'Invalid whole-library kernel-replay report: {error}') from error
    if library_replay.get('status') != 'verified':
        raise SystemExit(f'Whole-library kernel replay failed: {library_replay}')
    if dovetail_cli.input_digest() != replay_source_digest:
        raise SystemExit('Source changed during whole-library kernel replay.')
    if RECORDER:
        RECORDER.passed('kernel_replay', library_replay)
    # keep: Discover every checked protocol, not just the original auction fixture.
    protocols = sorted((ROOT/'protocols').rglob('*.json'))
    if not protocols:
        raise SystemExit('No protocol manifests found.')
    checked_requirements = 0
    protocol_reports = []
    for manifest in protocols:
        report = json.loads(command([sys.executable, 'scripts/dovetail.py', 'inspect',
                                     str(manifest.relative_to(ROOT)), '--model-only', '--json']))
        if report.get('status') != 'inspected' or report.get('source_sha256') != replay_source_digest:
            raise SystemExit(f'Protocol inspection does not match the library replay: {manifest}')
        inspection_evidence = report['evidence']
        report.update({
            'status': 'verified',
            'proof_body_status': 'kernel-replayed-by-whole-library-audit',
            'kernel_replay_scope': 'all-production-modules',
            'kernel_checked_declarations': library_replay['unique_declaration_names'],
            'library_kernel_replay': library_replay,
            'inspection_evidence': inspection_evidence,
            'evidence': (f"Whole-library kernel replay covered all "
                         f"{library_replay['unique_declaration_names']} production declaration names "
                         f"for source {replay_source_digest}.\n" + inspection_evidence),
        })
        checked_requirements += report['requirement_count']
        protocol_reports.append({'manifest': str(manifest.relative_to(ROOT)), **report})
    (ROOT/'review/protocol-output.json').write_text(json.dumps(protocol_reports, indent=2) + '\n')
    if RECORDER:
        RECORDER.artifact('protocol-reports.json', (ROOT/'review/protocol-output.json').read_bytes())
        RECORDER.passed('protocol_certificates', {'manifests': len(protocols),
                        'requirements': checked_requirements, 'source_sha256': replay_source_digest})
    print(f'Passed: all {len(protocols)} discovered protocol manifests, {checked_requirements} named requirements')
    print((ROOT/'review/audit-output.txt').read_text().splitlines()[-1])
    print('All 20 topics, finite certificate regeneration, named references, semantic/pipeline/CLI regressions, automation, build and axiom audit passed.')


if ARGS.evidence_dir:
    with Evidence(ARGS.evidence_dir, 'core' if ARGS.core else 'full') as RECORDER:
        if ARGS.require_clean:
            RECORDER.require_clean()
        RECORDER.environment['lean'] = command(['lake', 'env', 'lean', '--version']).strip()
        RECORDER.environment['lake'] = command(['lake', '--version']).strip()
        RECORDER.environment['node'] = command(['node', '--version']).strip()
        validate()
else:
    validate()
