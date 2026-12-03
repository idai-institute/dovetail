"""`pxc setup-dovetail`: create/refresh the shared checking tree `work/dovetail`."""
from __future__ import annotations

import argparse
from pathlib import Path


def register(subparsers: argparse._SubParsersAction) -> None:
    parser = subparsers.add_parser(
        "setup-dovetail", help="clone the pinned Dovetail into work/dovetail, copy .lake, sync and build",
        description=__doc__)
    parser.add_argument("--workspace", type=Path, default=None,
                        help="checking tree (default: $PXC_DOVETAIL_WORKSPACE or work/dovetail)")
    parser.add_argument("--source", type=Path, default=None,
                        help="Dovetail checkout to clone at its library commit (default: the repository root)")
    parser.add_argument("--lake-from", type=Path, default=None,
                        help="Dovetail checkout whose built .lake is copied (default: the repository root)")
    parser.add_argument("--no-build", action="store_true", help="clone, copy and sync only")
    parser.add_argument("--sync-only", action="store_true",
                        help="only mirror lean/Dovetail/Exchange into an existing workspace")
    parser.add_argument("--timeout", type=int, default=7200, help="seconds per build step")
    parser.set_defaults(func=_setup)


def _setup(args: argparse.Namespace) -> int:
    from pxc.core.config import dovetail_workspace

    from . import workspace

    if args.sync_only:
        target = Path(args.workspace or dovetail_workspace()).resolve()
        synced = workspace.sync_exchange(target)
        print(f"synced into {target}: changed={synced['changed']} removed={synced['removed']}")
        return 0
    report = workspace.setup(args.workspace, args.source, args.lake_from,
                             do_build=not args.no_build, timeout_s=args.timeout)
    failed = [step.name for step in report.steps if not step.ok]
    total = sum(step.seconds for step in report.steps)
    print(f"setup-dovetail {'FAILED: ' + ', '.join(failed) if failed else 'ok'} in {total:.1f}s "
          f"(workspace {report.workspace}, commit {report.commit})")
    return 1 if failed else 0
