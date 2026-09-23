#!/usr/bin/env python3
"""Build or reproducibly check the Bitcoin mathematical guide; no Lean invocation."""

import argparse
from pathlib import Path
import re
import shutil
import tempfile
import xml.etree.ElementTree as ET

from build_presentation import ROOT, command, compiler


SOURCE = ROOT / 'presentations/bitcoin-mathematical-guide.typ'
PDF = SOURCE.with_suffix('.pdf')
PAGES = 37
TIMESTAMP = '1790121600'  # 2026-09-23 00:00:00 UTC


def check_pdf(path, directory):
    info = command(['pdfinfo', path])
    count = re.search(r'^Pages:\s+(\d+)$', info, re.M)
    if not count or int(count[1]) != PAGES:
        raise SystemExit(f'Expected {PAGES} pages; check for pagination overflow.\n{info}')
    bbox = directory / 'bounds.html'
    command(['pdftotext', '-bbox-layout', path, bbox])
    ns = {'x': 'http://www.w3.org/1999/xhtml'}
    pages = ET.parse(bbox).findall('.//x:page', ns)
    for number, page in enumerate(pages, 1):
        if (abs(float(page.attrib['width']) - 595.276) > 0.01 or
                abs(float(page.attrib['height']) - 841.89) > 0.01):
            raise SystemExit(f'Expected A4 dimensions on page {number}')
        words = page.findall('.//x:word', ns)
        if len(words) < 100:
            raise SystemExit(f'Unexpectedly sparse page {number}; inspect pagination')
        for word in words:
            a = word.attrib
            if (float(a['xMin']) < 40 or float(a['xMax']) > 555 or
                    float(a['yMin']) < 12 or float(a['yMax']) > 830):
                raise SystemExit(f'Text outside safe bounds on page {number}: {word.text!r}')
            if word.text and '\ufffd' in word.text:
                raise SystemExit(f'Replacement character on page {number}')
    print(f'PDF checks passed: {PAGES} A4 pages, selectable text within page bounds.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='Rebuild and compare without updating the tracked PDF')
    parser.add_argument('--render', type=Path,
                        help='Render all pages as PNGs in this directory')
    args = parser.parse_args()
    typst = compiler()  # Shared pinned compiler and font checks; no slide-specific checks.
    for utility in ('pdfinfo', 'pdftotext') + (('pdftoppm',) if args.render else ()):
        if not shutil.which(utility):
            raise SystemExit(f'Install Poppler utilities; missing {utility}.')
    with tempfile.TemporaryDirectory(prefix='dovetail-bitcoin-guide-') as temporary:
        directory = Path(temporary)
        output = directory / PDF.name
        command([typst, 'compile', '--root', ROOT, '--creation-timestamp', TIMESTAMP,
                 SOURCE, output], diagnostics=True)
        check_pdf(output, directory)
        if args.check:
            if not PDF.exists() or PDF.read_bytes() != output.read_bytes():
                raise SystemExit('PDF differs from source build; run scripts/build_bitcoin_guide.py. '
                                 'Compiler/font differences can also change PDF bytes.')
            print('Rebuild matches the tracked PDF byte for byte.')
        else:
            PDF.write_bytes(output.read_bytes())
            print(f'Wrote {PDF.relative_to(ROOT)}')
        if args.render:
            destination = args.render.resolve()
            destination.mkdir(parents=True, exist_ok=True)
            command(['pdftoppm', '-scale-to', '1100', '-png', output, destination / 'page'])
            print(f'Rendered {PAGES} pages to {destination}')


if __name__ == '__main__':
    main()
