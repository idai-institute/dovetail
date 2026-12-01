"""OpenAI coders get exactly the harness Codex (OpenAI's coding agent) gives each model, scraped from Codex itself.

Codex decides per model from its models metadata (`apply_patch_tool_type`, among others). A model it lists gets
`freeform` (a custom tool whose raw input must match a Lark grammar) or `function` (a JSON function tool). A model
it does not list falls back to metadata with no apply_patch tool at all. `scrape()` reads that metadata from an
installed Codex, together with the freeform tool's grammar and description:
- the bundled codex-rs/models-manager/models.json;
- the newer list Codex fetched into ~/.codex/models_cache.json, which wins.
A model the previous snapshot has and Codex no longer lists is kept, marked as from that earlier snapshot, so a
model that used to be known is not refused because a newer Codex dropped it from its list.

It writes the snapshot `codex_models.json` next to this file, which is what runs use, so they do not depend on the
machine. Refresh it with `pxc coder codex-models --write` after updating Codex, or with `--source` pointing at a
Codex checkout's codex-rs/ (no install needed). Its sources and dates are recorded inside it.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from typing import Any

SNAPSHOT = Path(__file__).with_name("codex_models.json")
CACHE = Path("~/.codex/models_cache.json").expanduser()
KEEP = ("display_name", "apply_patch_tool_type", "supported_in_api", "default_reasoning_level", "support_verbosity",
        "default_verbosity", "shell_type", "context_window")


def codex_source() -> Path | None:
    """The installed Codex source (codex-rs), from the global npm packages, or None."""
    npm = shutil.which("npm")
    if npm is None:
        return None
    root = subprocess.run([npm, "root", "-g"], capture_output=True, text=True).stdout.strip()
    for name in ("codex-monorepo", "@openai/codex"):
        path = Path(root) / name / "codex-rs"
        if (path / "models-manager" / "models.json").exists():
            return path
    return None


def scrape(source: Path | None = None, cache: Path | None = CACHE,
           previous: dict[str, Any] | None = None) -> dict[str, Any]:
    """The snapshot: per-model harness settings and the freeform apply_patch tool, as the installed Codex has them,
    plus the models of `previous` that Codex no longer lists."""
    label = f"{source.parent.name}/codex-rs" if source else None
    source = source or codex_source()
    if source is None:
        raise FileNotFoundError("no installed Codex source found (npm root -g)/codex-monorepo/codex-rs")
    models: dict[str, dict] = {}
    bundled = json.loads((source / "models-manager" / "models.json").read_text())
    for m in bundled["models"] if isinstance(bundled, dict) else bundled:
        models[m["slug"]] = {**{k: m.get(k) for k in KEEP}, "from": "bundled models.json"}
    fetched = None
    if cache is not None and cache.exists():
        data = json.loads(cache.read_text())
        fetched = {"fetched_at": data.get("fetched_at"), "client_version": data.get("client_version")}
        for m in data.get("models", []):
            models[m["slug"]] = {**{k: m.get(k) for k in KEEP}, "from": "~/.codex/models_cache.json"}
    kept = []
    for slug, meta in ((previous or {}).get("models") or {}).items():
        if slug not in models:
            earlier = meta["from"] if meta.get("from", "").startswith("earlier snapshot") else \
                f"earlier snapshot ({meta.get('from')})"
            models[slug] = {**meta, "from": earlier}
            kept.append(slug)
    handlers = source / "core" / "src" / "tools" / "handlers"
    spec = (handlers / "apply_patch_spec.rs").read_text()
    described = re.search(r'description:\s*"((?:[^"\\]|\\.)*)"\.to_string\(\)', spec)
    if described is None:
        raise ValueError("cannot find the freeform apply_patch description in apply_patch_spec.rs")
    return {
        "scraped_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "sources": {"codex_rs": label or f"(npm root -g)/{source.parent.name}/codex-rs", "cache": fetched,
                    "kept_from_earlier_snapshot": sorted(kept)},
        "apply_patch_freeform": {"description": json.loads(f'"{described.group(1)}"'),
                                 "grammar": _grammar(handlers, spec).read_text()},
        "models": dict(sorted(models.items())),
    }


def _grammar(handlers: Path, spec: str) -> Path:
    """The freeform apply_patch grammar: where apply_patch_spec.rs include_str!s it from (codex-rs/core/assets/tools/
    in Codex 0.172.0), else next to it (Codex 0.160.1)."""
    included = re.search(r'include_str!\("([^"]+\.lark)"\)', spec)
    path = (handlers / included.group(1)).resolve() if included else handlers / "apply_patch.lark"
    if not path.is_file():
        raise ValueError(f"cannot find the freeform apply_patch grammar ({path})")
    return path


def write(snapshot: dict[str, Any], path: Path = SNAPSHOT) -> None:
    path.write_text(json.dumps(snapshot, indent=1, ensure_ascii=False) + "\n")
    snapshot_data.cache_clear()


@lru_cache(maxsize=1)
def snapshot_data(path: Path = SNAPSHOT) -> dict[str, Any]:
    return json.loads(path.read_text())


def harness(model: str) -> str | None:
    """Codex's apply_patch tool type for a model ("freeform", "function"), or None: Codex gives it none."""
    m = snapshot_data()["models"].get(model)
    return None if m is None else m.get("apply_patch_tool_type")
