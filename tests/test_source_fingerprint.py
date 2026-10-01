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
        self.write('lakefile.toml', 'name = "fixture"\n')
        self.assertNotEqual(before, cli.input_digest())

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
