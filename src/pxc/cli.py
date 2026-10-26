"""`pxc` command line. Each area contributes subcommands through `register(subparsers)`."""
from __future__ import annotations

import argparse
import importlib
import sys

from .core.config import load_env

AREAS = (
    "pxc.exchange.cli",
    "pxc.library.cli",
    "pxc.lean.cli",
    "pxc.gateway.cli",
    "pxc.agents.cli",
    "pxc.coding.cli",
    "pxc.executor.cli",
    "pxc.host.cli",
    "pxc.viewer.cli",
)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="pxc", description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in AREAS:
        try:
            module = importlib.import_module(name)
        except ModuleNotFoundError as error:
            if error.name in (name, name.rsplit(".", 1)[0]):
                continue  # area not implemented yet
            raise
        module.register(sub)
    return parser


def main(argv: list[str] | None = None) -> int:
    load_env()
    args = build_parser().parse_args(argv)
    return int(args.func(args) or 0)


if __name__ == "__main__":
    sys.exit(main())
