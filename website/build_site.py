#!/usr/bin/env python3
"""Build the documentation site and the proof explorer into one static directory.

CI and the team server both run this, so what is checked is what is served:

    python3 website/build_site.py --out site

The MkDocs site goes to ``OUT/``, built with ``--strict``. The proof explorer goes
to ``OUT/explorer/``, with the allowlisted repository files it cites copied to
``OUT/explorer/source/``, the same paths ``serve.py`` answers locally.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
sys.path.insert(0, str(SITE))
import serve  # noqa: E402

EXPLORER_ASSETS = ('index.html', 'app.js', 'data.js', 'models.mjs', 'styles.css')
CITED = re.compile(r'(?<![\w/.-])(?:source/)?((?:%s)/[\w./-]+)' % '|'.join(sorted(serve.SOURCE_DIRS)))


def cited_sources() -> list[str]:
    """Repository files the explorer links to, restricted to what serve.py would serve."""
    found = set()
    for name in EXPLORER_ASSETS:
        for path in CITED.findall((SITE / name).read_text(encoding='utf-8')):
            target = (ROOT / path).resolve()
            if (target.suffix in serve.SOURCE_SUFFIXES and target.is_file()
                    and target.is_relative_to(ROOT) and '..' not in Path(path).parts):
                found.add(path)
    return sorted(found)


def build_explorer(out: Path) -> int:
    explorer = out / 'explorer'
    if explorer.exists():
        shutil.rmtree(explorer)
    explorer.mkdir(parents=True)
    for name in EXPLORER_ASSETS:
        shutil.copy2(SITE / name, explorer / name)
    sources = cited_sources()
    for path in sources:
        target = explorer / 'source' / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / path, target)
    return len(sources)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--out', type=Path, default=ROOT / 'site')
    args = parser.parse_args()
    out = args.out.resolve()
    env = {**os.environ, 'NO_MKDOCS_2_WARNING': '1'}
    subprocess.run([sys.executable, '-m', 'mkdocs', 'build', '--strict', '--clean',
                    '--config-file', str(ROOT / 'mkdocs.yml'), '--site-dir', str(out)],
                   check=True, cwd=ROOT, env=env)
    count = build_explorer(out)
    print(f'site: {out} (explorer with {count} cited source files)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
