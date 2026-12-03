"""Unit tests for the documentation site hooks.

Run from the repository root (standard library only; MkDocs is not required):

    python3 -m unittest discover -s website/tests
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

HOOKS = Path(__file__).resolve().parents[1] / 'hooks'
sys.path.insert(0, str(HOOKS))

import _settings  # noqa: E402
import lean_fences  # noqa: E402
import mounts  # noqa: E402
import source_links  # noqa: E402

REPO = 'https://github.com/example/dovetail'


class SourceLinkTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name).resolve()
        for path in ['docs/GUIDE.md', 'docs/OTHER.md', 'docs/examples/Quota.lean',
                     'docs/research/TOPIC.md', 'Dovetail/Core.lean', 'protocols/a.json',
                     'VALIDATION.md', 'website/content/guide/page.md', 'exchange/README.md']:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text('')
        self.root = root
        self.page = root / 'docs/GUIDE.md'
        self.site = {root / p: site for p, site in {
            'docs/GUIDE.md': 'developers/GUIDE.md',
            'docs/OTHER.md': 'developers/OTHER.md',
            'docs/research/TOPIC.md': 'developers/research/TOPIC.md',
            'website/content/guide/page.md': 'guide/page.md',
            'exchange/README.md': 'exchange/index.md',
        }.items()}
        self.settings = _settings.Settings(repo_root=root, repo_url=REPO, source_ref='abc123',
                                           mounts={'developers': root / 'docs'})

    def tearDown(self):
        self.tmp.cleanup()

    def resolve(self, target, page=None):
        return source_links.resolve(target, page or self.page, self.site, self.settings)

    def test_site_pages_are_untouched(self):
        self.assertIsNone(self.resolve('OTHER.md'))
        self.assertIsNone(self.resolve('OTHER.md#a-heading'))
        self.assertIsNone(self.resolve('research/TOPIC.md'))

    def test_cross_mount_links_use_published_paths_and_preserve_fragments(self):
        self.assertEqual(self.resolve('../exchange/README.md?view=full#quick-start'),
                         '../exchange/index.md?view=full#quick-start')
        self.assertEqual(self.resolve('../docs/GUIDE.md#setup', self.root / 'exchange/README.md'),
                         '../developers/GUIDE.md#setup')
        self.assertEqual(self.resolve('../website/content/guide/page.md'), '../guide/page.md')

    def test_links_from_nested_mounted_pages_keep_the_right_depth(self):
        self.assertEqual(self.resolve('../../exchange/README.md', self.root / 'docs/research/TOPIC.md'),
                         '../../exchange/index.md')

    def test_links_leaving_the_site_point_at_the_pinned_source(self):
        self.assertEqual(self.resolve('../Dovetail/Core.lean'),
                         f'{REPO}/blob/abc123/Dovetail/Core.lean')
        self.assertEqual(self.resolve('../VALIDATION.md#evidence'),
                         f'{REPO}/blob/abc123/VALIDATION.md#evidence')

    def test_unpublished_files_inside_docs_point_at_the_source(self):
        self.assertEqual(self.resolve('examples/Quota.lean'),
                         f'{REPO}/blob/abc123/docs/examples/Quota.lean')

    def test_directories_use_tree_urls(self):
        self.assertEqual(self.resolve('../protocols/'), f'{REPO}/tree/abc123/protocols')
        self.assertEqual(self.resolve('..'), f'{REPO}/tree/abc123')

    def test_external_absolute_and_anchor_links_are_untouched(self):
        for target in ['https://lean-lang.org', 'mailto:a@b.c', '#local', '/abs/path']:
            self.assertIsNone(self.resolve(target), target)

    def test_broken_links_are_left_for_strict_validation(self):
        self.assertIsNone(self.resolve('../Missing.lean'))
        self.assertIsNone(self.resolve('../../../outside.md'))

    def test_rewrite_handles_inline_reference_and_html_links_but_not_code(self):
        markdown = '\n'.join([
            'See [core](../Dovetail/Core.lean "Core") and [other](OTHER.md).',
            '[ref]: ../protocols/a.json',
            '<a href="../VALIDATION.md">record</a>',
            '```text',
            '[not a link](../Dovetail/Core.lean)',
            '```',
            ''])
        out = source_links.rewrite(markdown, self.page, self.site, self.settings)
        self.assertIn(f'[core]({REPO}/blob/abc123/Dovetail/Core.lean "Core")', out)
        self.assertIn('[other](OTHER.md)', out)
        self.assertIn(f'[ref]: {REPO}/blob/abc123/protocols/a.json', out)
        self.assertIn(f'href="{REPO}/blob/abc123/VALIDATION.md"', out)
        self.assertIn('[not a link](../Dovetail/Core.lean)', out)

    def test_edit_url_uses_branch_and_skips_generated_pages(self):
        self.assertEqual(source_links.edit_url('# Guide', self.page, self.settings),
                         f'{REPO}/edit/main/docs/GUIDE.md')
        generated = '# Index\n\n<!-- Generated by scripts/documentation.py; do not edit. -->\n'
        self.assertIsNone(source_links.edit_url(generated, self.page, self.settings))


class MountTests(unittest.TestCase):
    def test_directory_and_single_file_mounts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            for path in ['docs/A.md', 'docs/examples/B.lean', 'app/README.md', 'app/src/x.py']:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_text('')
            settings = _settings.Settings(
                repo_root=root, repo_url=REPO, source_ref='main',
                mounts={'developers': root / 'docs', 'app/index.md': root / 'app/README.md'},
                mount_exclude=('docs/examples/',))
            self.assertEqual(sorted(site for site, _ in mounts.mounted_files(settings)),
                             ['app/index.md', 'developers/A.md'])


class LeanFenceTests(unittest.TestCase):
    def test_lean_fences_use_the_lean4_lexer(self):
        self.assertEqual(lean_fences.rewrite('```lean\nx\n```'), '```lean4\nx\n```')
        self.assertEqual(lean_fences.rewrite('  ~~~~ lean {.x}\n'), '  ~~~~ lean4 {.x}\n')

    def test_other_fences_are_untouched(self):
        for text in ['```lean4\n', '```leanprover\n', '```json\n', 'lean\n']:
            self.assertEqual(lean_fences.rewrite(text), text)


class SettingsTests(unittest.TestCase):
    def test_source_url_forms(self):
        settings = _settings.Settings(repo_root=Path('/r'), repo_url=REPO + '/', source_ref='main')
        self.assertEqual(settings.source_url('a/b.lean'), f'{REPO}/blob/main/a/b.lean')
        self.assertEqual(settings.source_url('.', directory=True), f'{REPO}/tree/main')


if __name__ == '__main__':
    unittest.main()
