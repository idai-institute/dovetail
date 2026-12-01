"""Convenient CLI aliases for the typed library and registry tools."""
from __future__ import annotations

import sys
from pathlib import Path

from .encoding import decode
from .errors import DovetailError, require


def configure(commands):
    library = commands.add_parser("library", help="discover, install, pin and contribute protocols")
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
    submit = actions.add_parser("submit", help="record an unchecked contribution without running or publishing it")
    submit.add_argument("--json", required=True, help="proposal JSON; '-' reads standard input")
    actions.add_parser("submissions", help="list this identity's local contributions")
    for action, help_text in (
        ("submission", "inspect a contribution's status and next actions"),
        ("prepare", "create an isolated review commit without running proofs or pushing"),
        ("export", "read a proposal or prepared patch in character-offset chunks"),
        ("publish", "push the reviewed contribution branch and open a draft GitHub PR"),
    ):
        parser = actions.add_parser(action, help=help_text, description=help_text)
        parser.add_argument("submission", help="immutable submission digest returned by submit")
        if action == "export":
            parser.add_argument("--artifact", choices=["proposal", "patch"], default="proposal")
            parser.add_argument("--offset", type=int, default=0, help="character offset into the artifact")
            parser.add_argument("--limit", type=int, default=65536, help="maximum characters to return (up to 262144)")
        if action == "publish":
            parser.add_argument("--expected-commit", required=True, help="exact prepared commit inspected for review")
            parser.add_argument("--expected-repository", required=True, help="GitHub OWNER/REPO matching the push remote")
            parser.add_argument("--remote", default="origin")
            parser.add_argument("--base", default="main")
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


def json_arguments(value):
    raw = sys.stdin.read(4_194_305) if value == "-" else value
    require(len(raw.encode("utf-8")) <= 4_194_304, "input_limit", "Tool arguments exceed 4 MiB.")
    arguments = decode(raw)
    require(isinstance(arguments, dict), "invalid_arguments", "Tool arguments must be a JSON object.")
    return arguments


def invocation(args):
    if args.command == "library":
        action = args.library_action or "search"
        if action == "submit":
            return "library.submit", json_arguments(args.json)
        names = {"search": ("query", "source", "version", "offline", "kind", "limit"),
                 "show": ("entry", "version", "offline"), "install": ("entry", "version", "offline", "prepare"),
                 "update": ("source",), "lock": ("project",),
                 "upgrade": ("entry", "version", "offline", "project", "expected_spec_digest"),
                 "submissions": (), "submission": ("submission",), "prepare": ("submission",),
                 "export": ("submission", "artifact", "offset", "limit"),
                 "publish": ("submission", "expected_commit", "expected_repository", "remote", "base")}[action]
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
