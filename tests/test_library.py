"""Registry integrity tests; proof/reference checks run separately in Lean."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('library', ROOT / 'scripts/library.py')
library = importlib.util.module_from_spec(spec)
spec.loader.exec_module(library)


class LibraryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / 'Dovetail').mkdir()
        (self.root / 'Dovetail/Example.lean').write_text('namespace Dovetail\ndef example := True\n')
        (self.root / 'Dovetail.lean').write_text('import Dovetail.Example\n')
        self.path = self.root / 'library/entries/properties/example.json'
        self.path.parent.mkdir(parents=True)
        self.entry = dict(id='example', kind='property', title='Example', meaning='A specification.',
                          source='test', tags=[], related=[], check={'status': 'unchecked'},
                          review={'human_reviewed': False, 'reviewers': []},
                          lean=[{'name': 'Dovetail.example', 'module': 'Dovetail/Example.lean', 'kind': 'declaration'}])

    def load(self):
        self.path.write_text(json.dumps(self.entry))
        return library.load_entries(self.root)

    def test_rejects_module_outside_audited_umbrella(self):
        (self.root / 'Dovetail.lean').write_text('')
        with self.assertRaisesRegex(ValueError, 'missing from the audited umbrella'):
            self.load()

    def test_rejects_generated_lean_injection(self):
        self.entry['lean'][0]['name'] = 'Dovetail.example)\nrun_cmd throwError "injected"'
        with self.assertRaisesRegex(ValueError, 'invalid Lean name'):
            self.load()

    def test_rejects_dangling_relationship(self):
        self.entry['related'] = ['missing']
        with self.assertRaisesRegex(ValueError, 'unknown related entries'):
            self.load()

    def test_human_review_requires_named_reviewers(self):
        self.entry['review']['human_reviewed'] = True
        with self.assertRaisesRegex(ValueError, 'requires named reviewers'):
            self.load()

    def test_historical_receipt_is_not_current_verification(self):
        self.entry['historical_checks'] = [dict(status='machine-checked', dovetail_commit='a' * 40,
                                               lean_toolchain='leanprover/lean4:v4.19.0', declarations=[])]
        rendered = library.catalog(self.load())
        self.assertIn('Historical machine check', rendered)
        self.assertIn('unverified provenance', rendered)
        self.assertIn('not verification of the current entry', rendered)
        self.assertIn('Not human reviewed', rendered)

    def test_historical_receipt_rejects_unapproved_axiom(self):
        self.entry['historical_checks'] = [dict(status='machine-checked', dovetail_commit='a' * 40,
                                               lean_toolchain='leanprover/lean4:v4.19.0',
                                               declarations=[dict(found=True, axioms=['sorryAx'])])]
        with self.assertRaisesRegex(ValueError, 'disallowed declarations'):
            self.load()

    def test_imported_check_cannot_be_a_current_verification_flag(self):
        self.entry['check'] = dict(status='machine-checked', dovetail_commit='a' * 40,
                                   lean_toolchain='leanprover/lean4:v4.19.0', declarations=[])
        with self.assertRaisesRegex(ValueError, 'retain imported receipts in historical_checks'):
            self.load()

    def test_certified_template_cannot_drift_from_protocol_manifest(self):
        self.entry['kind'] = 'template'
        self.path = self.root / 'library/entries/templates/example.json'
        self.path.parent.mkdir(parents=True)
        manifest = dict(module='Dovetail.Example', bundle='Dovetail.bundle',
                        certificate='Dovetail.certificate', assumptions=['An honest service.'])
        self.entry['template'] = dict(kind='certified', reference={'manifest': manifest.copy()})
        (self.root / 'protocols').mkdir()
        (self.root / 'protocols/example.json').write_text(json.dumps(manifest))
        self.load()
        self.entry['template']['reference']['manifest']['assumptions'] = []
        with self.assertRaisesRegex(ValueError, 'differs from its protocol manifest'):
            self.load()

    def test_template_rejects_missing_formalization_dependency(self):
        self.entry['kind'] = 'template'
        self.path = self.root / 'library/entries/templates/example.json'
        self.path.parent.mkdir(parents=True)
        self.entry['template'] = dict(kind='request', spec={
            'files': {'@@spec_path@@': 'import Dovetail.Missing\n'}})
        with self.assertRaisesRegex(ValueError, 'template imports unavailable module'):
            self.load()

    def test_template_cannot_claim_validation_from_reference_checks(self):
        self.entry['kind'] = 'template'
        self.path = self.root / 'library/entries/templates/example.json'
        self.path.parent.mkdir(parents=True)
        self.entry['template'] = dict(kind='request', validated=True)
        with self.assertRaisesRegex(ValueError, 'not instance evidence'):
            self.load()


if __name__ == '__main__':
    unittest.main()
