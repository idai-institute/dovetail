"""`pxc review list|show|approve|reject` (the human's queue for one party) and `pxc gateway serve`.

The human runs these with the party's agent config; decisions go to the exchange with the party's own
token (`post_review_decision`), and the decision event wakes the agent.
"""
from __future__ import annotations

import argparse
import asyncio
import difflib
import json
import re
import sys
from typing import Any

from mcp.server.mcpserver.exceptions import ToolError

from ..core.config import AgentConfig, load_agent_config
from ..core.models import NEG_ID, TERMINAL, Negotiation, Package, Review
from .server import ExchangeConnector, Gateway

PROPERTY = re.compile(r"Dovetail\.Properties\.[A-Za-z0-9_.]+")


class _NoLean:
    """The review CLI never runs Lean."""
    workspace = None

    def __getattr__(self, name: str) -> Any:
        raise RuntimeError("the review CLI does not run Lean")


def review_gateway(config: AgentConfig, connector: ExchangeConnector | None = None, **kwargs: Any) -> Gateway:
    return Gateway(config, _NoLean(), connector, **kwargs)  # type: ignore[arg-type]


async def list_reviews(gw: Gateway) -> tuple[list[dict[str, Any]], list[str]]:
    rows, errors = await gw.list_all()
    items = []
    for row in rows:
        if row.get("state") in TERMINAL:
            continue
        neg = await gw.negotiation(row["neg_id"])
        for review in neg.reviews:
            if review.requested_by == gw.me and review.status == "pending":
                items.append({"review_id": review.review_id, "neg_id": neg.neg_id, "title": neg.title,
                              "state": neg.state, "role": gw.role_in(neg), "round": neg.round,
                              "counterpart": neg.provider if neg.client == gw.me else neg.client,
                              "requested_at": review.requested_at, "deadline_at": neg.deadline_at,
                              "summary": review.summary})
    return items, errors


async def resolve(gw: Gateway, ident: str, pending_only: bool = False) -> tuple[Negotiation, Review]:
    """`ident` is a review id or a neg_id (then its latest review requested by this party)."""
    if NEG_ID.match(ident):
        neg = await gw.negotiation(ident)
        mine = [r for r in neg.reviews if r.requested_by == gw.me and (r.status == "pending" or not pending_only)]
        if not mine:
            raise ToolError(f"{ident} has no {'pending ' if pending_only else ''}review requested by {gw.me}")
        return neg, max(mine, key=lambda r: r.requested_at)
    neg_ids = [n for n in [gw.store.review_neg(ident)] if n]
    if not neg_ids:
        neg_ids = [row["neg_id"] for row in (await gw.list_all())[0]]
    for neg_id in neg_ids:
        neg = await gw.negotiation(neg_id)
        for review in neg.reviews:
            if review.review_id == ident:
                if review.requested_by != gw.me:
                    raise ToolError(f"review {ident} was requested by {review.requested_by}, not {gw.me}")
                if pending_only and review.status != "pending":
                    raise ToolError(f"review {ident} is already {review.status}")
                return neg, review
    raise ToolError(f"no review {ident!r} found for {gw.me}")


def _normalize(text: str, neg_id: str) -> str:
    """Hide round/version numbers in module names so diffs between rounds show real changes."""
    token = "N" + neg_id.removeprefix("ng_")
    return re.sub(rf"{token}([RV])\d+", rf"{token}\1#", text)


def file_diff(old: dict[str, str], new: dict[str, str], neg_id: str) -> str:
    before = {_normalize(p, neg_id): _normalize(t, neg_id) for p, t in old.items()}
    after = {_normalize(p, neg_id): _normalize(t, neg_id) for p, t in new.items()}
    chunks = []
    for path in sorted(set(before) | set(after)):
        a, b = before.get(path, ""), after.get(path, "")
        if a != b:
            chunks.extend(difflib.unified_diff(a.splitlines(True), b.splitlines(True),
                                               f"previous/{path}" if path in before else "/dev/null",
                                               f"current/{path}" if path in after else "/dev/null"))
    return "".join(chunks) or "(no changes)\n"


async def show_review(gw: Gateway, ident: str) -> str:
    neg, review = await resolve(gw, ident)
    out = [f"Negotiation {neg.neg_id} on {neg.exchange_id}: {neg.title!r}",
           f"  state={neg.state} client={neg.client} provider={neg.provider} you={gw.role_in(neg)} "
           f"deadline={neg.deadline_at}",
           f"Review {review.review_id} [{review.status}] requested {review.requested_at}",
           f"  {review.summary}"]
    if review.note:
        out.append(f"  note: {review.note}")
    spec = neg.specs[-1]
    out += ["", f"== Spec v{spec.version} (source {spec.source_sha256}) ==", "English:", spec.english,
            f"module: {spec.source.module}", f"declaration: {spec.source.declaration}"]
    properties: set[str] = set()
    for text in spec.source.files.values():
        properties.update(PROPERTY.findall(text))
    if spec.source.library:
        out.append(f"library: {spec.source.library.library_id} {spec.source.library.entry_id} "
                   f"params={spec.source.library.params}")
        try:
            entry = await gw.lcall("library_get", entry_id=spec.source.library.entry_id)
            properties.update(entry.get("properties", []))
        except ToolError as error:
            out.append(f"  (library unavailable: {error})")
    out.append(f"properties: {', '.join(sorted(properties)) or '(none named)'}")
    own = gw.store.seal(neg.neg_id, spec.version)
    if gw.role_in(neg) == "client":
        out.append(f"your seal: {own.seal.sha256 if own and own.seal else 'none'}; "
                   f"matches exchange: {bool(own and own.source_sha256 == spec.source_sha256)}")
    for path, text in sorted(spec.source.files.items()):
        out += [f"--- {path}", text.rstrip()]
    if len(neg.specs) > 1:
        previous = neg.specs[-2]
        out += [f"-- diff spec v{previous.version} -> v{spec.version} --",
                file_diff(previous.source.files, spec.source.files, neg.neg_id).rstrip()]
    if neg.round:
        fetched = await gw.ncall(neg.neg_id, "fetch_package", round=neg.round)
        package = Package.model_validate(fetched["package"])
        proposal = neg.proposals[-1]
        out += ["", f"== Proposal round {neg.round} (package {fetched['package_sha256']}) ==",
                f"executor: {proposal.executor.executor_id if proposal.executor else None}  notes: {proposal.notes}",
                f"manifest: {package.manifest}", f"entrypoint: {package.entrypoint}  io: "
                f"{package.io.model_dump() if package.io else None}",
                f"library: {package.library.model_dump() if package.library else None}"]
        purpose = "verify" if gw.role_in(neg) == "client" else "self_check"
        receipts = [r for r in gw.store.receipts_for(neg.neg_id, purpose)]
        out.append("receipts (local):" if receipts else "receipts (local): none yet")
        for r in receipts[-5:]:
            out.append(f"  round {r['round']} {r['kind']} passed={bool(r['ok'])} package={r['package_sha256'][:16]} "
                       f"spec={r['spec_source_sha256'][:16]} at {r['created_at']}")
        if neg.round > 1:
            old = Package.model_validate((await gw.ncall(neg.neg_id, "fetch_package", round=neg.round - 1))["package"])
            out += [f"-- diff package round {neg.round - 1} -> {neg.round} --",
                    file_diff(old.files, package.files, neg.neg_id).rstrip()]
        else:
            for path, text in sorted(package.files.items()):
                out += [f"--- {path}", text.rstrip()]
    if neg.messages:
        out += ["", "== Recent messages =="] + [f"  [{m.at}] {m.sender}: {m.text}" for m in neg.messages[-5:]]
    audit = gw.store.audit_log(neg.neg_id, limit=10)
    if audit:
        out += ["", "== Gateway audit (latest) =="]
        out += [f"  {a['at']} {a['action']} allowed={bool(a['allowed'])} {'; '.join(a['reasons'])}" for a in audit]
    return "\n".join(out) + "\n"


async def decide(gw: Gateway, ident: str, decision: str, note: str = "") -> dict[str, Any]:
    if decision not in ("approved", "rejected"):
        raise ValueError("decision must be approved or rejected")
    neg, review = await resolve(gw, ident, pending_only=True)
    result = await gw.ncall(neg.neg_id, "post_review_decision", review_id=review.review_id, decision=decision,
                            note=note)
    gw.store.audit("human_review", neg.neg_id, decision == "approved", [note] if note else [],
                   review_id=review.review_id, decision=decision)
    return result


# --- argparse -------------------------------------------------------------------------------------

def _run(coro: Any) -> int:
    try:
        result = asyncio.run(coro)
    except (ToolError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    if isinstance(result, str):
        print(result, end="")
    elif result is not None:
        print(json.dumps(result, indent=2, default=str))
    return 0


def cmd_list(args: argparse.Namespace) -> int:
    async def go() -> str:
        items, errors = await list_reviews(review_gateway(load_agent_config(args.config)))
        lines = [f"error: {e}" for e in errors]
        if not items:
            lines.append("no pending reviews")
        for i in items:
            lines.append(f"{i['review_id']}  {i['neg_id']}  [{i['state']}] round {i['round']}  {i['title']!r} "
                         f"with {i['counterpart']}  deadline {i['deadline_at']}\n    {i['summary']}")
        return "\n".join(lines) + "\n"
    return _run(go())


def cmd_show(args: argparse.Namespace) -> int:
    return _run(show_review(review_gateway(load_agent_config(args.config)), args.id))


def cmd_decide(args: argparse.Namespace) -> int:
    async def go() -> str:
        review = await decide(review_gateway(load_agent_config(args.config)), args.id, args.decision, args.note)
        return f"review {review.get('review_id')} {review.get('status')}\n"
    return _run(go())


def cmd_serve(args: argparse.Namespace) -> int:
    from .__main__ import serve
    return serve(args.config, fake_lean=args.fake_lean)


def cmd_publish_card(args: argparse.Namespace) -> int:
    async def go() -> dict[str, Any]:
        return await review_gateway(load_agent_config(args.config)).publish_card(args.display_name, args.description)
    return _run(go())


def register(subparsers: Any) -> None:
    review = subparsers.add_parser("review", help="a party's human review queue")
    sub = review.add_subparsers(dest="review_command", required=True)
    p = sub.add_parser("list", help="pending reviews requested by this party")
    p.add_argument("--config", required=True, help="the party's agent TOML")
    p.set_defaults(func=cmd_list)
    p = sub.add_parser("show", help="spec, English, properties, receipts and package diff")
    p.add_argument("id", help="review id, or neg_id for its latest review")
    p.add_argument("--config", required=True)
    p.set_defaults(func=cmd_show)
    for name, decision in (("approve", "approved"), ("reject", "rejected")):
        p = sub.add_parser(name, help=f"{name} a pending review")
        p.add_argument("id", help="review id, or neg_id for its latest pending review")
        p.add_argument("--config", required=True)
        p.add_argument("--note", default="")
        p.set_defaults(func=cmd_decide, decision=decision)

    gateway = subparsers.add_parser("gateway", help="the party gateway (stdio MCP server)")
    gsub = gateway.add_subparsers(dest="gateway_command", required=True)
    p = gsub.add_parser("serve", help="run the gateway over stdio (same as python -m pxc.gateway)")
    p.add_argument("--config", required=True)
    p.add_argument("--fake-lean", action="store_true", help="use FakeLeanToolkit (demos without Lean)")
    p.set_defaults(func=cmd_serve)
    p = gsub.add_parser("publish-card", help="register this provider's card on its exchanges")
    p.add_argument("--config", required=True)
    p.add_argument("--display-name", default="")
    p.add_argument("--description", default="")
    p.set_defaults(func=cmd_publish_card)


def main(argv: list[str] | None = None) -> int:
    """`python -m pxc.gateway.cli review ...` until `pxc.cli` lists this area."""
    from ..core.config import load_env
    load_env()
    parser = argparse.ArgumentParser(prog="pxc")
    register(parser.add_subparsers(dest="command", required=True))
    args = parser.parse_args(argv)
    return int(args.func(args) or 0)


if __name__ == "__main__":
    sys.exit(main())
