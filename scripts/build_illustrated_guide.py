#!/usr/bin/env python3
"""Build/check the illustrated Dovetail guide; optionally render it, without Lean."""

import argparse
from pathlib import Path
import re
import shutil
import tempfile
import xml.etree.ElementTree as ET

from build_presentation import ROOT, command, compiler


SOURCE = ROOT / 'presentations/dovetail-illustrated-guide.typ'
PDF = SOURCE.with_suffix('.pdf')
PAGES = 40
TIMESTAMP = '1790640000'  # 2026-09-29 00:00:00 UTC


def check_sources():
    """Check the repository paths used by source links, without network access."""
    source = SOURCE.read_text()
    paths = set(re.findall(
        r'"((?:Dovetail/|docs/|protocols/|presentations/)[^"\n]+\.(?:lean|md|json|pdf))"',
        source))
    paths.update(('README.md', 'VALIDATION.md'))
    missing = sorted(path for path in paths if not (ROOT / path).is_file())
    if missing:
        raise SystemExit('Missing source link targets: ' + ', '.join(missing))
    print(f'Source links: all {len(paths)} repository targets exist.')


def check_pdf(path, directory):
    info = command(['pdfinfo', path])
    count = re.search(r'^Pages:\s+(\d+)$', info, re.M)
    if not count or int(count[1]) != PAGES:
        raise SystemExit(f'Expected {PAGES} pages; inspect pagination overflow.\n{info}')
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
    fonts = command(['pdffonts', path]).splitlines()[2:]
    if not fonts:
        raise SystemExit('PDF has no fonts; expected selectable text')
    for font in fonts:
        # Final columns are: emb sub uni object-ID generation.
        fields = font.split()
        if fields[-5] != 'yes' or fields[-3] != 'yes':
            raise SystemExit('Font lacks embedding or Unicode mapping: ' + font)
    print(f'PDF checks passed: {PAGES} A4 pages, safe text bounds, '
          f'{len(fonts)} embedded Unicode font faces.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='Compare a rebuild without updating the saved PDF')
    parser.add_argument('--render', type=Path,
                        help='Render all pages as PNGs into this directory')
    args = parser.parse_args()
    typst = compiler()  # Pinned version and fonts, shared with the existing guides.
    for utility in ('pdfinfo', 'pdftotext', 'pdffonts') + (('pdftoppm',) if args.render else ()):
        if not shutil.which(utility):
            raise SystemExit(f'Install Poppler utilities; missing {utility}.')
    check_sources()
    with tempfile.TemporaryDirectory(prefix='dovetail-illustrated-') as temporary:
        directory = Path(temporary)
        output = directory / PDF.name
        command([typst, 'compile', '--root', ROOT, '--creation-timestamp', TIMESTAMP,
                 SOURCE, output], diagnostics=True)
        check_pdf(output, directory)
        if args.check:
            if not PDF.exists() or PDF.read_bytes() != output.read_bytes():
                raise SystemExit('PDF differs from source build; run scripts/build_illustrated_guide.py. '
                                 'Compiler/font differences can also change PDF bytes.')
            print('Rebuild matches the saved PDF byte for byte.')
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
