"""Convenient CLI aliases for the typed library and registry tools."""
from __future__ import annotations

from pathlib import Path

from .encoding import decode
from .errors import DovetailError, require


def configure(commands):
    library = commands.add_parser("library", help="discover, install and pin published or local protocols")
    library.set_defaults(library_action="search", query="", source="dovetail", version=None, offline=False, kind=None, limit=20)
    actions = library.add_subparsers(dest="library_action")
    search = actions.add_parser("search")
    search.add_argument("query", nargs="?", default="")
    search.add_argument("--source", default="dovetail")
    search.add_argument("--kind", choices=["property", "proof", "primitive", "template"])
    search.add_argument("--limit", type=int, default=20)
    search.add_argument("--version")
    search.add_argument("--offline", action="store_true")
    for action in ("show", "install", "upgrade"):
        parser = actions.add_parser(action)
        parser.add_argument("entry")
        parser.add_argument("--version")
        parser.add_argument("--offline", action="store_true")
        if action == "install":
            parser.add_argument("--prepare", action="store_true")
        if action == "upgrade":
            parser.add_argument("--project", required=True)
            parser.add_argument("--expected-spec-digest", required=True)
    update = actions.add_parser("update")
    update.add_argument("--source", default="dovetail")
    lock = actions.add_parser("lock")
    lock.add_argument("project")
    registry = commands.add_parser("registry", help="manage explicit library sources and publisher trust")
    registry.set_defaults(registry_action="list")
    actions = registry.add_subparsers(dest="registry_action")
    actions.add_parser("list")
    add = actions.add_parser("add")
    add.add_argument("name")
    add.add_argument("url")
    add.add_argument("--trust-root", type=Path, required=True)
    local = actions.add_parser("add-local")
    local.add_argument("name")
    local.add_argument("path")
    initialize = actions.add_parser("initialize")
    initialize.add_argument("--signing-directory", required=True)
    initialize.add_argument("--root-path", required=True)
    release = actions.add_parser("release")
    release.add_argument("--signing-directory", required=True)
    release.add_argument("--output", required=True)
    release.add_argument("--version", required=True)
    release.add_argument("--previous")
    mirror = actions.add_parser("mirror")
    mirror.add_argument("--source", default="dovetail")
    mirror.add_argument("--output", required=True)
    refresh = actions.add_parser("refresh")
    refresh.add_argument("--signing-directory", required=True)
    refresh.add_argument("--previous", required=True)
    refresh.add_argument("--output", required=True)
    publish = actions.add_parser("publish")
    publish.add_argument("--output", required=True)
    publish.add_argument("--expected-repository", required=True)
    publish.add_argument("--expected-commit", required=True)


def invocation(args):
    if args.command == "library":
        action = args.library_action or "search"
        names = {"search": ("query", "source", "version", "offline", "kind", "limit"),
                 "show": ("entry", "version", "offline"), "install": ("entry", "version", "offline", "prepare"),
                 "update": ("source",), "lock": ("project",),
                 "upgrade": ("entry", "version", "offline", "project", "expected_spec_digest")}[action]
    else:
        action = args.registry_action or "list"
        names = {"list": (), "add": ("name", "url", "trust_root"), "add-local": ("name", "path"),
                 "initialize": ("signing_directory", "root_path"),
                 "release": ("signing_directory", "output", "version", "previous"),
                 "mirror": ("source", "output"), "refresh": ("signing_directory", "previous", "output"),
                 "publish": ("output", "expected_repository", "expected_commit")}[action]
    values = {name: getattr(args, name) for name in names}
    if args.command == "registry" and action == "add":
        try:
            with values["trust_root"].open("rb") as handle:
                data = handle.read(65537)
            require(len(data) <= 65536, "registry_root_invalid", "Registry trust roots must fit within 64 KiB.")
            values["trust_root"] = decode(data)
        except OSError as error:
            raise DovetailError("registry_root_unreadable", "The supplied registry trust root could not be read.") from error
    return args.command + "." + action, values
