"""`python -m pxc.gateway --config agents/<id>.toml [--fake-lean]`: the party gateway over stdio."""
from __future__ import annotations

import argparse
import logging
import sys

from ..core.config import dovetail_workspace, load_agent_config, load_env
from ..core.lean_api import LeanToolkit


def make_lean(fake: bool) -> LeanToolkit:
    if fake:
        from ..core.fakes import FakeLeanToolkit
        return FakeLeanToolkit(dovetail_workspace())
    try:
        from ..lean.toolkit import LeanToolkit as RealToolkit  # type: ignore[import-not-found]
    except ImportError as error:
        raise SystemExit(f"pxc.lean.toolkit is not available ({error}); pass --fake-lean to run without Lean") from None
    return RealToolkit()  # the shared tree from PXC_DOVETAIL_WORKSPACE / work/dovetail


def serve(config_path: str, fake_lean: bool = False) -> int:
    load_env()
    from .server import Gateway, default_library_catalog
    config = load_agent_config(config_path)
    logging.getLogger("httpx2").setLevel(logging.WARNING)  # one line per exchange call is noise on stderr
    Gateway(config, make_lean(fake_lean), library_catalog=default_library_catalog()).mcp.run("stdio")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m pxc.gateway", description=__doc__)
    parser.add_argument("--config", required=True, help="the party's agent TOML")
    parser.add_argument("--fake-lean", action="store_true", help="use FakeLeanToolkit (no Lean)")
    args = parser.parse_args(argv)
    return serve(args.config, fake_lean=args.fake_lean)


if __name__ == "__main__":
    sys.exit(main())
