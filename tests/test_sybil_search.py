"""Research-loop regressions; these tests do not invoke Lean or certify results."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / 'experiments/sybil-autoresearch'
sys.path.insert(0, str(RESEARCH))
spec = importlib.util.spec_from_file_location('sybil_search', RESEARCH / 'search.py')
search = importlib.util.module_from_spec(spec)
spec.loader.exec_module(search)
sys.path.pop(0)


class SearchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def candidate(self, text):
        path = self.root / 'candidate.py'
        path.write_text(text)
        return search.load_module(path)

    def test_table_only_candidate_executes(self):
        mechanism = self.candidate('TABLE = [12, 6, 6, 6, 6]\n')
        self.assertEqual(mechanism([6, 6]), [(True, 6), (True, 6)])
        self.assertEqual(mechanism([5, 6]), [(False, 0), (False, 0)])

    def test_free_form_candidate_executes(self):
        mechanism = self.candidate('def mechanism(bids):\n    return [(False, 0) for _ in bids]\n')
        self.assertEqual(mechanism([12, 12]), [(False, 0), (False, 0)])

    def test_missing_mechanism_has_actionable_error(self):
        with self.assertRaisesRegex(ValueError, 'define TABLE or a callable mechanism'):
            self.candidate('mechanism = 3\n')

    def test_coalition_winner_cannot_be_replaced_by_unilateral_winner(self):
        with patch.object(search, 'BEST', self.root / 'best.json'), \
                patch.object(search, 'COALITION_BEST', self.root / 'coalition.json'):
            unilateral = dict(table=[12, 6, 4, 3, 3], efficiency=0.887, surplus=0)
            coalition = dict(table=[12, 6, 4, 4, 4], efficiency=0.878, surplus=1)
            search.save_best(6, unilateral)
            search.save_best(6, coalition, coalition=True)
            self.assertEqual(json.loads(search.BEST.read_text())['6'], unilateral)
            self.assertEqual(json.loads(search.COALITION_BEST.read_text())['6'], coalition)

    def test_equal_efficiency_prefers_lower_surplus(self):
        with patch.object(search, 'BEST', self.root / 'best.json'):
            first = dict(table=[12, 6, 6, 6, 7], efficiency=0.8, surplus=3)
            better = dict(table=[12, 6, 6, 6, 6], efficiency=0.8, surplus=2)
            search.save_best(0, first)
            search.save_best(0, better)
            search.save_best(0, first)
            self.assertEqual(json.loads(search.BEST.read_text())['0'], better)


if __name__ == '__main__':
    unittest.main()
