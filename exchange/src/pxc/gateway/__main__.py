"""`python -m pxc.gateway --config agents/<id>.toml [--fake-lean]`: the party gateway over stdio."""
from __future__ import annotations

import argparse
import logging
import os
import sys
from pathlib import Path
from typing import TYPE_CHECKING

from ..core.config import dovetail_workspace, load_agent_config, load_env
from ..core.lean_api import LeanToolkit

if TYPE_CHECKING:
    from mcp.server.mcpserver import MCPServer

    from ..core.backend import McpServerSpec
    from .server import Gateway


def make_lean(fake: bool) -> LeanToolkit:
    if fake:
        from ..core.fakes import FakeLeanToolkit
        return FakeLeanToolkit(dovetail_workspace())
    try:
        from ..lean.toolkit import LeanToolkit as RealToolkit  # type: ignore[import-not-found]
    except ImportError as error:
        raise SystemExit(f"pxc.lean.toolkit is not available ({error}); pass --fake-lean to run without Lean") from None
    return RealToolkit()


def build(config_path: str, fake_lean: bool = False) -> Gateway:
    """The gateway `serve` runs; the scripted backend can also use it in-process."""
    from .server import Gateway, default_library_catalog
    load_env()
    load_env(Path(config_path).with_suffix(".env"))
    config = load_agent_config(config_path)
    if config.lean == "none" and not fake_lean:
        from ..core.nolean import NoLeanToolkit
        lean: LeanToolkit = NoLeanToolkit(config.state_dir / "lean")
    else:
        lean = make_lean(fake_lean)
    return Gateway(config, lean, library_catalog=default_library_catalog())


def in_process_server(spec: McpServerSpec) -> MCPServer | None:
    """With `$PXC_GATEWAY_IN_PROCESS=1` (tests), the server a stdio `python -m pxc.gateway ...` spec
    would start, built in this process: the same gateway without the ~1.5 s of interpreter start and
    `mcp` import each spawn costs. Its tokens must agree with this process's environment, where they
    are set. None when disabled or `spec` is not this gateway."""
    if os.environ.get("PXC_GATEWAY_IN_PROCESS") != "1" or spec.transport != "stdio" \
            or list(spec.args[:2]) != ["-m", "pxc.gateway"]:
        return None
    for name, value in spec.env.items():
        if name == "PXC_AGENT_CONFIG":
            continue
        if os.environ.get(name, value) != value:
            raise RuntimeError(f"in-process gateway: {name} differs from this process's environment")
        os.environ.setdefault(name, value)
    args = parse_args(list(spec.args[2:]))
    return build(args.config, fake_lean=args.fake_lean).mcp


def serve(config_path: str, fake_lean: bool = False) -> int:
    logging.getLogger("httpx2").setLevel(logging.WARNING)
    build(config_path, fake_lean).mcp.run("stdio")
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="python -m pxc.gateway", description=__doc__)
    parser.add_argument("--config", required=True, help="the party's agent TOML")
    parser.add_argument("--fake-lean", action="store_true", help="use FakeLeanToolkit (no Lean)")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    return serve(args.config, fake_lean=args.fake_lean)


if __name__ == "__main__":
    sys.exit(main())
