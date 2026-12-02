"""Per-agent workspace: the directory every backend turn runs in.

    state/<agent>/workspace/
        AGENTS.md            generated: role, party id, policy summary, layout, golden rules
        CLAUDE.md -> AGENTS.md
        .agents/skills/<name>/   synced copies of the repo's skills/<name>/ (marked .pxc-sync)
        .claude/skills -> ../.agents/skills
        .codex/skills  -> ../.agents/skills
        dovetail -> <dovetail workspace>                                  (read-only reference)
        mine     -> <dovetail workspace>/Dovetail/Exchange/{Candidates|Requests}/<agent>/  (writable)

Skills are copied rather than linked entry by entry because some CLIs skip symlinked skill
directories; the two tool-specific skill directories are links to the one synced copy.
`prepare_workspace` is idempotent and cheap, so the runner calls it before every turn.
"""
from __future__ import annotations

import hashlib
import logging
import os
import shutil
from pathlib import Path

from pxc.core.config import PROJECT_ROOT, AgentConfig, dovetail_workspace
from pxc.core.lean_api import module_prefix, neg_token, relative_dir

from .common import AgentPaths, mine_area, mine_target

log = logging.getLogger(__name__)

DEFAULT_SKILLS_ROOT = PROJECT_ROOT / "skills"
SYNC_MARKER = ".pxc-sync"


def prepare_workspace(config: AgentConfig, skills_root: Path | None = None) -> Path:
    workspace = AgentPaths(config.state_dir).workspace
    workspace.mkdir(parents=True, exist_ok=True)
    _write_if_changed(workspace / "AGENTS.md", render_agents_md(config))
    _symlink(workspace / "CLAUDE.md", Path("AGENTS.md"))
    sync_skills(Path(skills_root or DEFAULT_SKILLS_ROOT), workspace / ".agents" / "skills")
    for tool in (".claude", ".codex"):
        (workspace / tool).mkdir(exist_ok=True)
        _symlink(workspace / tool / "skills", Path("..") / ".agents" / "skills")
    if config.lean == "none":
        target = config.state_dir / "lean" / relative_dir(config.agent_id, mine_area(config.role))
        target.mkdir(parents=True, exist_ok=True)
        _symlink(workspace / "mine", target)
        return workspace
    tree = dovetail_workspace()
    _symlink(workspace / "dovetail", tree)
    target = mine_target(config)
    if tree.is_dir():
        target.mkdir(parents=True, exist_ok=True)
    else:  # keep: never create a partial tree that would block `pxc setup-dovetail` from cloning
        log.warning("dovetail workspace %s does not exist yet; `mine` is a dangling link", tree)
    _symlink(workspace / "mine", target)
    return workspace


def sync_skills(source_root: Path, dest_root: Path) -> list[str]:
    """Copy every `<source_root>/<name>/SKILL.md` skill into `dest_root/<name>`; drop copies whose
    source disappeared. Only directories this function created (marked) are ever removed."""
    dest_root.mkdir(parents=True, exist_ok=True)
    names: list[str] = []
    sources = sorted(p for p in source_root.iterdir() if (p / "SKILL.md").is_file()) \
        if source_root.is_dir() else []
    for source in sources:
        names.append(source.name)
        dest = dest_root / source.name
        stamp = _tree_digest(source)
        marker = dest / SYNC_MARKER
        if dest.is_dir() and not dest.is_symlink() and marker.is_file() and marker.read_text() == stamp:
            continue
        if dest.is_symlink() or dest.is_file():
            dest.unlink()
        elif dest.is_dir():
            shutil.rmtree(dest)
        shutil.copytree(source, dest, symlinks=False,
                        ignore=shutil.ignore_patterns("__pycache__", "*.pyc", ".DS_Store"))
        marker.write_text(stamp)
    for stale in dest_root.iterdir():
        if stale.name not in names and (stale / SYNC_MARKER).is_file() and not stale.is_symlink():
            shutil.rmtree(stale)
    return names


def render_agents_md(config: AgentConfig) -> str:
    policy, role = config.policy, config.role
    area = mine_area(role)
    agent = config.agent_id
    sample = neg_token("ng_0123456789ab")

    def listing(values: list[str] | None, empty: str) -> str:
        if values is None:
            return empty
        return ", ".join(f"`{v}`" for v in values) if values else "none"

    if role == "client":
        mission = ("You want work done by a provider. You state your requirements as a Lean "
                   "`Verification.Specification` (or a trusted library entry), seal it, pose it, and "
                   "accept only a package whose proof the gateway checked against *your* sealed spec.")
        files = (f"- Your spec for negotiation `ng_0123456789ab`, version 1: `mine/{sample}V1.lean`, module "
                 f"`{module_prefix(agent, 'Requests')}.{sample}V1`, declaration `<module>.specification`.")
        flow = ("`library_search` -> `draft_spec` (allocates the neg_id) -> write the spec / `seal_requirements` "
                "-> `pose_problem` -> *(woken)* -> `verify_proposal` -> `accept` | `counter` | `decline` "
                "(`request_human_review` when policy requires)")
    else:
        mission = ("Clients pose Lean specifications. You answer with a package (Lean code + proof + "
                   "Dovetail manifest) that provably meets the client's sealed spec, or you decline.")
        files = (f"- Your package for negotiation `ng_0123456789ab`, round 1: `mine/{sample}R1.lean`, module "
                 f"`{module_prefix(agent, 'Candidates')}.{sample}R1` (extra files: `mine/{sample}R1*.lean`). "
                 "It must import the client's sealed spec module.")
        flow = ("*(woken on a request)* -> `fetch_spec` -> `propose_library` (vouched library reference) or "
                "author under `mine/` (`lean_compile`) -> `build_package` -> `self_check` -> `propose`; or "
                "`decline`")
    exchanges = ", ".join(f"`{e.exchange_id}`" for e in config.exchanges) or "none"
    executors = ", ".join(f"`{e.executor_id}`" for e in config.executors) or "none configured"
    d = policy.deadlines
    instructions = ""
    if policy.instructions:
        instructions = ("\n## Owner instructions (from your human; follow them, the gateway does not check them)\n"
                        + policy.instructions.strip() + "\n")
    if role == "provider" and policy.data_schema:
        fields = "\n".join(f"- `{f.name}`: format {f.format}; readers {f.readers}"
                           + (f" ({f.description})" if f.description else "") for f in policy.data_schema)
        instructions += ("\n## Declared data interface (on your card; the executor enforces it)\n" + fields
                         + "\nThe agreed code sees only these fields, values normalized to these formats "
                           "(others dropped). Do not describe the data in messages or notes.\n")
    if role == "provider" and policy.release_ceiling:
        ceiling = policy.release_ceiling
        instructions += (
            "\n## Release ceiling (on your card; the gateway enforces it)\n"
            f"Your owner allows at most this to ever leave your data: {ceiling.english}\n"
            f"Lean: `{ceiling.declaration}` (module `{ceiling.module}`).\n"
            "`propose` is refused unless `self_check` also proved, in Lean, that the package's served code "
            "reveals no more: a theorem `respectsCeiling : Dovetail.Exchange.DataAccess.RespectsCeiling "
            f"({ceiling.declaration}) code` in the candidate's namespace (candidate module, or the side module "
            "`<candidate>Ceiling.lean` for a library reference). Usually `onlyLearns_of_within only_learns h` "
            "with `h : Within <client entitlement> <ceiling>` (`Dovetail.Exchange.DataAccess.Policy`). If the "
            "client's entitlement reveals more than the ceiling, no proof exists: decline with code "
            "`exceeds_ceiling`, or ask the client to restate its spec within the ceiling.\n")
    if config.lean == "none":
        instructions += (
            "\n## No local Lean (your owner's setting)\n"
            "This machine has no Lean and no Dovetail tree, so you cannot write, compile or check Lean. "
            "State every request as a library entry: `library_search`, then `draft_spec(provider, title, "
            "english, library_entry=..., params=...)`. The gateway accepts a proposal only when the trusted "
            "library vouches for that exact package; if `verify_proposal` says it does not, counter asking "
            "for the library's reference package or decline. Ignore the Lean-writing parts of the skills.\n")
    clients = ""
    if role == "provider":
        clients = (f"- Clients served: {listing(policy.trusted_clients, 'anyone not banned')}; "
                   f"banned: {listing(policy.banned_clients, 'none')}\n")
    return f"""# {agent}: {role} negotiator

You are **{agent}**, a **{role}** in the Cooperation Machine. Parties do not trade promises: they agree
on ONE Dovetail/Lean-verified package that a shared executor runs. {mission}

Negotiations last days. You are started when something happens (a proposal, a counter, a message,
a review decision, a deadline), you act, and you stop. Context you need later must be in the
negotiation itself (messages, specs, packages) or in the files under `mine/`.

## Tools
- The MCP server `gateway` is your only connection to other agents: negotiation tools (proxied to the
  exchange), the library, Lean tools (compile/check), your policy (`my_policy`). Every action on a
  negotiation is a gateway tool call. Typical flow: {flow}.
- A runner wakes you with the new events; do not block on `wait_for_update` or poll for replies.
- The gateway enforces the policy below in code. If it denies a call, read the reason and adapt;
  never try to work around it.

## Workspace
- `mine/` -> your writable Lean area `Dovetail/Exchange/{area}/{agent}/` in the shared Dovetail tree.
  Write `.lean` files only there.
- `dovetail/` -> the shared Dovetail tree: library, docs (`dovetail/docs/`), other parties' specs.
  Read-only reference.
{files}
- Negotiation ids map to Lean names as `ng_0123456789ab` -> `{sample}`.
- Skills in `.agents/skills/`: `cooperation-protocol` (lifecycle, gateway tools, deadlines) and
  `dovetail-lean-author` (writing specs and packages). Read them before your first action.

## Policy (human-authored; the gateway enforces it, you cannot relax it)
- Trusted libraries: {listing(policy.trusted_libraries, 'none')}
- Trusted executors: {listing(policy.trusted_executors, 'none')}
- Exchanges: {exchanges} (preferred: {listing(policy.preferred_exchanges, 'none')}); executors: {executors}
- Families allowed: {listing(policy.allowed_families, 'any')}
{clients}- Human review required: `{policy.require_human_review}`
- Banned assumptions: {listing(policy.banned_assumptions, 'none')}
- Verification budget: {policy.max_verify_seconds} s per check
- Response windows: provider {d.provider_respond_days:g} d, client {d.client_respond_days:g} d, \
review up to {d.review_max_days:g} d
{instructions}
## Golden rules
1. Never run `lake`, `lean` or Dovetail scripts yourself. Compile and check only through the gateway
   (`lean_compile`, `self_check`, `verify_proposal`); it serializes Lean and records receipts.
2. Never accept without a passing check for exactly that package digest, and never weaken a spec
   to make a proposal pass. Changing what is required is a human decision (`request_human_review`).
3. Read before acting: `get_negotiation` first; specs and packages via `fetch_spec` / `fetch_package`.
4. One turn = handle what is new, take the next protocol step, stop. Do not wait or poll for replies.
5. Respect deadlines. If you cannot finish in time, say so (`send_message`) or ask for a human review.
6. Be truthful in messages: what you checked, what you did not, and why.
"""


def _write_if_changed(path: Path, text: str) -> None:
    if not path.is_file() or path.read_text() != text:
        tmp = path.with_suffix(path.suffix + ".tmp")
        tmp.write_text(text)
        os.replace(tmp, path)


def _symlink(link: Path, target: Path) -> None:
    """Create or repoint a symlink. Refuses to replace a real file or directory."""
    if link.is_symlink():
        if Path(os.readlink(link)) == target:
            return
        link.unlink()
    elif link.exists():
        raise FileExistsError(f"{link} exists and is not a symlink; refusing to replace it")
    link.symlink_to(target, target_is_directory=not str(target).endswith(".md"))


def _tree_digest(root: Path) -> str:
    h = hashlib.sha256()
    for path in sorted(root.rglob("*")):
        if path.is_file() and "__pycache__" not in path.parts and path.name != SYNC_MARKER:
            h.update(str(path.relative_to(root)).encode() + b"\0" + path.read_bytes() + b"\0")
    return h.hexdigest()
