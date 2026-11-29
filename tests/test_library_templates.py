"""Instantiate active request templates and audit their sealed specifications.

Run through resource_limited_run.py locally, after building dovetail-audit.
This checks concrete fixtures, not arbitrary future parameter instances.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('library', ROOT / 'scripts/library.py')
library = importlib.util.module_from_spec(spec)
spec.loader.exec_module(library)
FIXTURES = {'survey-randomized-response': {}}


class LibraryTemplateTests(unittest.TestCase):
    def command(self, args, env=None):
        result = subprocess.run(list(map(str, args)), cwd=ROOT, env=env, text=True,
                                capture_output=True, timeout=300)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_request_template_instances_match_their_specifications(self):
        entries = [e for e in library.load_entries()
                   if e['kind'] == 'template' and e['template']['kind'] == 'request']
        self.assertEqual({e['id'] for e in entries}, set(FIXTURES),
                         'Every active request template needs a concrete fixture')
        inherited = self.command(['lake', 'env', 'printenv', 'LEAN_PATH']).strip()
        for entry in entries:
            with self.subTest(entry=entry['id']), tempfile.TemporaryDirectory() as directory:
                scratch = Path(directory)
                values = dict(spec_module='LibrarySpec', candidate_module='LibraryCandidate',
                              spec_path='LibrarySpec.lean', candidate_path='LibraryCandidate.lean',
                              candidate_dir='.', client='FixtureClient', provider='FixtureProvider',
                              neg='Fixture', version='1', round='1', **FIXTURES[entry['id']])

                def render(text, values=values):
                    return re.sub(r'@@([^@]+)@@', lambda m: values[m[1]], text)

                for section in ('spec', 'reference'):
                    for name, source in entry['template'][section]['files'].items():
                        relative = Path(render(name))
                        self.assertFalse(relative.is_absolute() or '..' in relative.parts)
                        path = scratch / relative
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_text(render(source))
                env = dict(os.environ, LEAN_PATH=str(scratch) + os.pathsep + inherited)
                for module in ('LibrarySpec', 'LibraryCandidate'):
                    self.command(['lean', '-R', scratch, '-o', scratch / f'{module}.olean',
                                  scratch / f'{module}.lean'], env)
                report = json.loads(self.command([
                    ROOT / '.lake/build/bin/dovetail-audit', 'v1', 'LibraryCandidate',
                    'LibraryCandidate.bundle', 'LibraryCandidate.certificate', '-', '-',
                    '--specification', 'LibrarySpec', 'LibrarySpec.specification'], env))
                self.assertEqual(report['module'], 'LibraryCandidate')
                self.assertTrue(report['requirements'])
                self.assertFalse(set(report['axioms']) - library.ALLOWED_AXIOMS)


if __name__ == '__main__':
    unittest.main()
