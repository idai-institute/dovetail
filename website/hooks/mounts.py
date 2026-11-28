"""Mount repository directories into the site without copying them.

``extra.dovetail.mounts`` maps a site directory to a repository directory, for
example ``developers: docs``. Every file below the repository directory becomes
a site file at the same relative path under the site directory, so relative links
between mounted pages keep working exactly as they do on GitHub. A mount whose
source is a single file, such as ``exchange/index.md: exchange/README.md``,
publishes that file at the given site path. Paths listed in
``extra.dovetail.mount_exclude`` stay out of the site; links to them are sent to
the repository browser by ``source_links.py``.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import _settings  # noqa: E402

IGNORED_NAMES = {'__pycache__', '.DS_Store'}


def mounted_files(settings: _settings.Settings):
    """Yield (site path, absolute source path) for every mounted file."""
    for site_dir, repo_dir in sorted(settings.mounts.items()):
        if repo_dir.is_file():
            yield site_dir, repo_dir
            continue
        for path in sorted(repo_dir.rglob('*')):
            if not path.is_file() or IGNORED_NAMES & set(path.parts):
                continue
            repo_relative = path.relative_to(settings.repo_root).as_posix()
            if any(repo_relative.startswith(prefix) for prefix in settings.mount_exclude):
                continue
            yield f'{site_dir}/{path.relative_to(repo_dir).as_posix()}', path


def on_files(files, config):
    from mkdocs.structure.files import File

    settings = _settings.load(config)
    for site_path, source in mounted_files(settings):
        if files.get_file_from_path(site_path) is not None:
            raise ValueError(f'Mounted file {site_path} collides with a site page')
        files.append(File.generated(config, site_path, abs_src_path=str(source)))
    return files


def on_serve(server, config, builder):
    for repo_dir in _settings.load(config).mounts.values():
        server.watch(str(repo_dir))
    return server
