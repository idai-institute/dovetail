"""The exported explorer must include the evidence linked from its HTML."""
from html.parser import HTMLParser
from pathlib import Path
import sys
import tempfile
import unittest
from urllib.parse import unquote, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_site  # noqa: E402


class EvidenceLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.paths = []

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if name == 'href' and value and value.startswith('source/'):
                self.paths.append(unquote(urlsplit(value).path))


class ExplorerBuildTests(unittest.TestCase):
    def test_export_includes_every_html_evidence_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            build_site.build_explorer(out)
            explorer = out / 'explorer'
            links = EvidenceLinks()
            links.feed((explorer / 'index.html').read_text())
            self.assertTrue(links.paths)
            for path in links.paths:
                with self.subTest(path=path):
                    self.assertTrue((explorer / path).is_file())
                    self.assertEqual((explorer / path).read_bytes(),
                                     (build_site.ROOT / path.removeprefix('source/')).read_bytes())


if __name__ == '__main__':
    unittest.main()
