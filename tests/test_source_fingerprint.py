#!/usr/bin/env python3
"""Source provenance regressions using isolated project layouts; no Lean build."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('dovetail_cli', ROOT/'scripts/dovetail.py')
cli = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)


class SourceFingerprintTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        previous = cli.ROOT
        self.addCleanup(setattr, cli, 'ROOT', previous)
        cli.ROOT = self.root
        for path, text in {
            'lakefile.lean': 'import Lake\nopen Lake DSL\npackage fixture\nlean_lib Auxiliary\n',
            'lean-toolchain': 'leanprover/lean4:v4.19.0\n',
            'lake-manifest.json': '{}\n',
            'scripts/dovetail.py': '# verifier input\n',
            'scripts/kernel_replay.py': '# proof-body replay input\n',
            'scripts/lean_run.py': '# selected Lake environment input\n',
            'scripts/specification.py': '# trusted request input\n',
            'Auxiliary/Protocol.lean': 'import Auxiliary.Helpers\n',
            'Auxiliary/Helpers.lean': 'def statement : Prop := True\n',
        }.items():
            self.write(path, text)

    def write(self, path, text):
        target = self.root/path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        return target

    def test_custom_library_and_its_helpers_are_inputs(self):
        manifest = self.write('protocols/custom.json', json.dumps({
            'schema': 'dovetail-verification-v1', 'module': 'Auxiliary.Protocol',
            'bundle': 'bundle', 'certificate': 'certificate', 'assumptions': []}))
        self.assertEqual(cli.check_manifest(manifest)['module'], 'Auxiliary.Protocol')
        before = cli.input_digest()
        self.write('Auxiliary/Helpers.lean', 'def statement : Prop := False\n')
        self.assertNotEqual(before, cli.input_digest())
        before = cli.input_digest()
        self.write('Auxiliary/Protocol.lean', 'import Auxiliary.Helpers\n-- changed target\n')
        self.assertNotEqual(before, cli.input_digest())

    def test_added_and_removed_source_change_the_fingerprint(self):
        before = cli.input_digest()
        source = self.write('Second/Local/Library.lean', 'def answer := 7\n')
        self.assertNotEqual(before, cli.input_digest())
        source.unlink()
        self.assertEqual(before, cli.input_digest())

    def test_lake_cache_is_excluded_but_lock_and_configuration_are_inputs(self):
        before = cli.input_digest()
        self.write('.lake/packages/vendor/Proof.lean', 'theorem cached : True := .intro\n')
        self.write('.lake/build/Generated.lean', '-- generated\n')
        self.write('.git/Unrelated.lean', '-- repository metadata\n')
        self.assertEqual(before, cli.input_digest())
        self.write('lake-manifest.json', '{"revision": "changed"}\n')
        self.assertNotEqual(before, cli.input_digest())
        before = cli.input_digest()
        self.write('scripts/kernel_replay.py', '# changed replay input\n')
        self.assertNotEqual(before, cli.input_digest())
        before = cli.input_digest()
        self.write('scripts/lean_run.py', '# changed environment resolver\n')
        self.assertNotEqual(before, cli.input_digest())
        before = cli.input_digest()
        self.write('lakefile.toml', 'name = "fixture"\n')
        self.assertNotEqual(before, cli.input_digest())

    def test_audit_witnesses_are_outside_the_fingerprint(self):
        before = cli.input_digest()
        self.write('audits/Witness.lean', 'theorem witness : True := .intro\n')
        self.write('audits/evidence/branch/Imported.lean', 'import Auxiliary.Helpers\n')
        self.assertEqual(before, cli.input_digest())
        self.write('Second/audits/Nested.lean', 'def nested := 1\n')
        self.assertNotEqual(before, cli.input_digest())

    def test_audit_modules_cannot_be_certified(self):
        self.write('audits/Protocol.lean', 'def statement : Prop := True\n')
        manifest = self.write('protocols/audit.json', json.dumps({
            'schema': 'dovetail-verification-v1', 'module': 'audits.Protocol',
            'bundle': 'bundle', 'certificate': 'certificate', 'assumptions': []}))
        with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
            cli.check_manifest(manifest)

    def test_fingerprinted_source_importing_an_audit_fails_closed(self):
        self.write('audits/Helper.lean', 'def statement : Prop := True\n')
        self.write('Auxiliary/Protocol.lean', 'import Auxiliary.Helpers\nimport audits.Helper\n')
        with self.assertRaisesRegex(ValueError, 'imports audits.Helper'):
            cli.input_digest()

    def test_alias_into_audits_is_still_covered(self):
        source = self.write('audits/Library.lean', 'def aliased := 1\n')
        (self.root/'Aliased').symlink_to(self.root/'audits', target_is_directory=True)
        before = cli.input_digest()
        source.write_text('def aliased := 2\n')
        self.assertNotEqual(before, cli.input_digest())

    def test_lean_import_header_forms_fail_closed(self):
        self.write('audits/Helper.lean', 'def statement : Prop := True\n')
        for header in (
                'import\n  audits.Helper\n',
                'import «audits».Helper\n',
                '/- header -/ import audits.Helper\n',
                'import /- outer /- nested -/ comment -/ audits.Helper\n',
                'import runtime\n «audits».«Helper»\n',
                'prelude\nimport Auxiliary.Helpers import audits.Helper\n',
                'import -- next line\n audits.Helper\n'):
            with self.subTest(header=header):
                self.write('Auxiliary/Protocol.lean', header)
                with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
                    cli.input_digest()

    def test_lean_434_module_headers_fail_closed(self):
        self.write('audits/Helper.lean', 'def statement : Prop := True\n')
        for header in (
                'module\npublic import audits.Helper\n',
                'module\nmeta import audits.Helper\n',
                'module\npublic meta import «audits».Helper\n',
                'module\nprelude\nimport all audits.Helper\n',
                'module\nimport Auxiliary.Helpers\npublic /- scope -/ import audits.Helper\n'):
            with self.subTest(header=header):
                self.write('Auxiliary/Protocol.lean', header)
                with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
                    cli.input_digest()

    def test_experiments_cannot_enter_production_certificates(self):
        before = cli.input_digest()
        self.write('experiments/Helper.lean', 'theorem trial : True := .intro\n')
        self.assertEqual(before, cli.input_digest())
        manifest = self.write('protocols/experiment.json', json.dumps({
            'schema': 'dovetail-verification-v1', 'module': 'experiments.Helper',
            'bundle': 'bundle', 'certificate': 'certificate', 'assumptions': []}))
        with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
            cli.check_manifest(manifest)
        manifest.unlink()
        self.write('Auxiliary/Protocol.lean', 'module\npublic import experiments.Helper\n')
        with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
            cli.input_digest()

    def test_import_examples_in_comments_and_body_are_not_dependencies(self):
        source = self.write('Auxiliary/Protocol.lean',
            '/- import audits.Comment /- import audits.Nested -/ -/\n'
            '-- import audits.LineComment\n'
            'import Auxiliary.Helpers\n'
            'def text := "import audits.String"\n'
            'def quoted := `(import audits.Quoted)\n')
        self.assertEqual(cli.excluded_imports(source), [])

    def test_downstream_packages_cannot_enter_root_certificates(self):
        for package in ('lean2exec', 'exchange'):
            with self.subTest(package=package):
                before = cli.input_digest()
                self.write(f'{package}/Helper.lean', 'theorem downstream : True := .intro\n')
                self.write(f'{package}/work/clone/Dovetail/Generated.lean', 'def generated := 1\n')
                self.assertEqual(before, cli.input_digest())
                manifest = self.write('protocols/downstream.json', json.dumps({
                    'schema': 'dovetail-verification-v1', 'module': f'{package}.Helper',
                    'bundle': 'bundle', 'certificate': 'certificate', 'assumptions': []}))
                with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
                    cli.check_manifest(manifest)
                manifest.unlink()
                source = self.write('Auxiliary/Protocol.lean',
                                    f'module\npublic import {package}.Helper\n')
                with self.assertRaisesRegex(ValueError, 'outside the report fingerprint'):
                    cli.input_digest()
                source.write_text('import Auxiliary.Helpers\n')

    def test_alias_into_downstream_package_is_still_covered(self):
        source = self.write('exchange/Helper.lean', 'def downstream := 1\n')
        (self.root/'Aliased').symlink_to(self.root/'exchange', target_is_directory=True)
        before = cli.input_digest()
        source.write_text('def downstream := 2\n')
        self.assertNotEqual(before, cli.input_digest())

    def test_quoted_root_with_a_literal_dot_is_not_a_directory(self):
        source = self.write('Auxiliary/Protocol.lean', 'import «audits.Helper»\n')
        self.assertEqual(cli.excluded_imports(source), [])

    def test_malformed_header_does_not_silently_pass(self):
        for header in ('/- unclosed', 'import «audits.Helper'):
            with self.subTest(header=header):
                self.write('Auxiliary/Protocol.lean', header)
                with self.assertRaises(ValueError):
                    cli.input_digest()

    def test_directory_aliases_are_covered_without_looping(self):
        with tempfile.TemporaryDirectory() as external:
            source = Path(external)/'External.lean'
            source.write_text('def external := 1\n')
            (self.root/'Linked').symlink_to(external, target_is_directory=True)
            (Path(external)/'cycle').symlink_to(self.root, target_is_directory=True)
            before = cli.input_digest()
            self.assertEqual(before, cli.input_digest())
            source.write_text('def external := 2\n')
            self.assertNotEqual(before, cli.input_digest())


if __name__ == '__main__':
    unittest.main()
