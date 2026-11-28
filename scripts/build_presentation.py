#!/usr/bin/env python3
"""Build/check the technical introduction; optionally render its PDF to PNGs."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'presentations/dovetail-introduction.typ'
PDF = SOURCE.with_suffix('.pdf')
VERSION = '0.15.1'
PAGES = 29
TIMESTAMP = '1789948800'  # keep: 2026-09-21 00:00:00 UTC


def command(args, diagnostics=False):
    result = subprocess.run([str(a) for a in args], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    if diagnostics and result.stderr:
        print(result.stderr, file=sys.stderr, end='')
    return result.stdout


def compiler():
    candidate = os.environ.get('TYPST') or shutil.which('typst')
    if not candidate:
        local = Path.home() / '.local/bin/typst'
        if local.is_file():
            candidate = str(local)
    if not candidate:
        raise SystemExit('Install Typst 0.15.1; see presentations/README.md.')
    version = command([candidate, '--version'])
    if not version.startswith(f'typst {VERSION} '):
        raise SystemExit(f'Required Typst {VERSION}; found {version.strip()}')
    fonts = command([candidate, 'fonts']).splitlines()
    for font in ('DejaVu Sans', 'DejaVu Sans Mono', 'New Computer Modern Math'):
        if font not in fonts:
            raise SystemExit(f'Missing font: {font}; see presentations/README.md.')
    return candidate


def check_pdf(path, directory):
    info = command(['pdfinfo', path])
    count = re.search(r'^Pages:\s+(\d+)$', info, re.M)
    if not count or int(count[1]) != PAGES:
        raise SystemExit(f'Expected {PAGES} slides; possible pagination overflow.\n{info}')
    bbox = directory / 'bounds.html'
    command(['pdftotext', '-bbox-layout', path, bbox])
    ns = {'x': 'http://www.w3.org/1999/xhtml'}
    pages = ET.parse(bbox).findall('.//x:page', ns)
    for number, page in enumerate(pages, 1):
        if float(page.attrib['width']) != 960 or float(page.attrib['height']) != 540:
            raise SystemExit(f'Wrong slide dimensions on page {number}')
        words = page.findall('.//x:word', ns)
        if not words:
            raise SystemExit(f'Empty slide {number}')
        for word in words:
            a = word.attrib
            if (float(a['xMin']) < 35 or float(a['xMax']) > 925 or
                    float(a['yMin']) < 20 or float(a['yMax']) > 535):
                raise SystemExit(f'Text outside safe bounds on slide {number}: {word.text!r}')
    print(f'PDF checks passed: {PAGES} slides, 16:9, selectable text within page bounds.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Compare with the tracked PDF without writing it')
    parser.add_argument('--render', type=Path, help='Render the compiled PDF to this directory')
    args = parser.parse_args()
    typst = compiler()
    for utility in ('pdfinfo', 'pdftotext') + (('pdftoppm',) if args.render else ()):
        if not shutil.which(utility):
            raise SystemExit(f'Install Poppler utilities; missing {utility}.')
    print(command([sys.executable, ROOT / 'scripts/documentation.py', '--check']).strip())
    with tempfile.TemporaryDirectory(prefix='dovetail-slides-') as temporary:
        directory = Path(temporary)
        output = directory / PDF.name
        command([typst, 'compile', '--root', ROOT, '--creation-timestamp', TIMESTAMP, SOURCE, output],
                diagnostics=True)
        check_pdf(output, directory)
        if args.check:
            if not PDF.exists() or PDF.read_bytes() != output.read_bytes():
                raise SystemExit('PDF differs from source build; regenerate with scripts/build_presentation.py. '
                                 'Compiler/font differences can also change PDF bytes.')
            print('Rebuild matches the tracked PDF byte for byte.')
        else:
            PDF.write_bytes(output.read_bytes())
            print(f'Wrote {PDF.relative_to(ROOT)}')
        if args.render:
            destination = args.render.resolve()
            destination.mkdir(parents=True, exist_ok=True)
            command(['pdftoppm', '-scale-to', '960', '-png', output, destination / 'slide'])
            print(f'Rendered {PAGES} slides to {destination}')


if __name__ == '__main__':
    main()
