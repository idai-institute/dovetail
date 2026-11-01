"""Shared settings for the Dovetail site hooks.

All site-specific values live under ``extra.dovetail`` in ``mkdocs.yml``; the
hooks read them through this module so each hook stays a small, pure transform.
"""
from __future__ import annotations

import os
from dataclasses import dataclass, field
from pathlib import Path

REF_ENVIRONMENT_VARIABLE = 'DOVETAIL_DOCS_REF'


@dataclass(frozen=True)
class Settings:
    repo_root: Path
    repo_url: str
    source_ref: str
    edit_branch: str = 'main'
    mounts: dict[str, Path] = field(default_factory=dict)
    mount_exclude: tuple[str, ...] = ()

    def source_url(self, relative: str, directory: bool = False) -> str:
        """Repository browser URL for a path relative to the repository root."""
        kind = 'tree' if directory else 'blob'
        relative = relative.strip('/')
        suffix = f'/{relative}' if relative and relative != '.' else ''
        return f'{self.repo_url.rstrip("/")}/{kind}/{self.source_ref}{suffix}'

    def edit_url(self, relative: str) -> str:
        """GitHub editor URL; always on a branch, since commits cannot be edited."""
        return f'{self.repo_url.rstrip("/")}/edit/{self.edit_branch}/{relative.strip("/")}'


def load(config) -> Settings:
    extra = (config.get('extra') or {}).get('dovetail') or {}
    root = Path(config.config_file_path).resolve().parent
    ref = os.environ.get(REF_ENVIRONMENT_VARIABLE) or extra.get('source_ref') or 'main'
    mounts = {site.strip('/'): (root / repo).resolve()
              for site, repo in (extra.get('mounts') or {}).items()}
    return Settings(repo_root=root, repo_url=config.get('repo_url') or '',
                    source_ref=ref, edit_branch=extra.get('edit_branch') or 'main',
                    mounts=mounts,
                    mount_exclude=tuple(extra.get('mount_exclude') or ()))
