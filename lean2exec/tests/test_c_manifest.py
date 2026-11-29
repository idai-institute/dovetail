#!/usr/bin/env python3
"""Check artifact ownership through cache aliases and executable architecture labels."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / 'scripts/c_manifest.py'
SPEC = importlib.util.spec_from_file_location('c_manifest', SCRIPT)
manifest = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manifest)


class ManifestPathsTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.root = self.directory / 'repo'
        self.package = self.root / 'lean2exec'
        self.package.mkdir(parents=True)
        self.cache = self.directory / 'cache-store'
        self.cache.mkdir()
        (self.root / '.lake').symlink_to(self.cache, target_is_directory=True)
        self.prefix = self.directory / 'toolchain'
        self.patcher = mock.patch.multiple(manifest, ROOT=self.root, PACKAGE=self.package)
        self.patcher.start()
        self.addCleanup(self.patcher.stop)

    @staticmethod
    def module(root, name):
        relative = Path(*name.split('.'))
        olean = root / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        source = root / '.lake/build/ir' / relative.with_suffix('.c')
        for path in (olean, source, Path(str(source) + manifest.OBJ_SUFFIX)):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('fixture')
        return name, olean

    def test_registered_packages_keep_their_identity_with_external_caches(self):
        vendor = self.cache / 'packages/Vendor'
        modules = [self.module(self.root, 'Dovetail.Example'),
                   self.module(self.package, 'Main'),
                   self.module(vendor, 'Vendor.Helper')]
        objects, toolchain = manifest.classify(modules, self.prefix)
        self.assertEqual(toolchain, [])
        self.assertEqual({entry[0] for entry in objects.values()},
                         {'dovetail/Dovetail/Example.c', 'dovetailAuctions/Main.c',
                          'Vendor/Vendor/Helper.c'})
        self.assertTrue(all(Path(path) == Path(path).resolve() for path in objects))

    def test_individual_module_cannot_escape_a_registered_build_directory(self):
        name, olean = self.module(self.root, 'Dovetail.Example')
        outside = self.directory / 'forged.olean'
        outside.write_text('unregistered')
        olean.unlink()
        olean.symlink_to(outside)
        with self.assertRaisesRegex(manifest.ManifestError, 'unexpected .olean location'):
            manifest.classify([(name, olean)], self.prefix)

    def test_normal_looking_unregistered_package_is_rejected(self):
        module = self.module(self.directory / 'foreign', 'Foreign.Module')
        with self.assertRaisesRegex(manifest.ManifestError, 'unexpected .olean location'):
            manifest.classify([module], self.prefix)

    def test_ambiguous_cache_ownership_is_rejected(self):
        module = self.module(self.root, 'Main')
        (self.package / '.lake').symlink_to(self.cache, target_is_directory=True)
        with self.assertRaisesRegex(manifest.ManifestError, 'unexpected .olean location'):
            manifest.classify([module], self.prefix)

    def test_recorded_arguments_normalize_through_directory_aliases(self):
        self.module(self.root, 'Dovetail.Example')
        old_alias = self.directory / 'previous-cache'
        old_alias.symlink_to(self.cache, target_is_directory=True)
        old_source = old_alias / 'build/ir/Dovetail/Example.c'
        source = self.root / '.lake/build/ir/Dovetail/Example.c'
        self.assertEqual(manifest.normalize(str(old_source), self.prefix, {str(source): '$SRC'}), '$SRC')
        self.assertTrue(manifest.same_argument_path('@' + str(old_source), '@' + str(source)))
        self.assertFalse(manifest.same_argument_path('@' + str(old_source), str(source)))
        unrelated = str(self.directory / 'unrelated.c')
        self.assertEqual(manifest.normalize(unrelated, self.prefix, {str(source): '$SRC'}), unrelated)


class ExecutableTargetTests(unittest.TestCase):
    def test_architecture_comes_from_the_binary(self):
        with tempfile.TemporaryDirectory() as temporary:
            executable = Path(temporary) / 'program'
            for machine, target in ((62, 'linux-x86_64'), (183, 'linux-aarch64')):
                with self.subTest(machine=machine):
                    header = bytearray(20)
                    header[:7] = b'\x7fELF\x02\x01\x01'
                    header[16:18] = (2).to_bytes(2, 'little')
                    header[18:20] = machine.to_bytes(2, 'little')
                    executable.write_bytes(header)
                    self.assertEqual(manifest.executable_target(executable), target)
            executable.write_bytes(b'not an ELF executable')
            with self.assertRaises(manifest.ManifestError):
                manifest.executable_target(executable)
            header[18:20] = (243).to_bytes(2, 'little')
            executable.write_bytes(header)
            with self.assertRaisesRegex(manifest.ManifestError, 'unsupported ELF machine'):
                manifest.executable_target(executable)


if __name__ == '__main__':
    unittest.main()
