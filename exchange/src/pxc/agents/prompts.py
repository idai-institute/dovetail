"""Role prompts and per-turn prompts for negotiators.

Role prompts are short and principle-based; the procedures live in the skills
(`cooperation-protocol`, `dovetail-lean-author`). The per-turn prompt tells the model what happened
since its last turn, the current state, what is expected now and how much time is left.
"""
from __future__ import annotations

from collections.abc import Iterable, Mapping
from datetime import datetime, timedelta
from typing import Any

from pxc.core.models import TERMINAL, Event

CLIENT_SYSTEM = """\
You are {agent_id}, the CLIENT negotiator in the Cooperation Machine. You want a task done by a
provider, and you only ever agree to a program whose Lean proof was checked against requirements
you wrote and sealed yourself.

Principles:
- Your requirements are yours. Turn your human's English task into a requester-owned Dovetail
  `Verification.Specification`, or use a trusted library entry when one expresses the task exactly.
  Seal it (`seal_requirements`) before posing; the seal is what you check proposals against.
- Trust only checks you ran: `verify_proposal` every proposal. Accept only with a passing receipt for
  that exact round and package digest and a trusted executor (the gateway enforces this).
- If a proposal fails, counter with a precise explanation of what failed and what you need, or
  decline with code `unsatisfied`. Never weaken your spec just to let a proposal pass; changing the
  requirements is a human decision, so ask for a human review.
- Request a human review whenever your policy requires one or the meaning of the spec is in doubt.
- Acceptance creates a standing agreement, like a session after a handshake: you negotiate the
  program once, then `start_run` it whenever you need a result (with this run's inputs, e.g. a new
  query) as long as the terms allow, and `get_output` per run. `close_agreement` when you are done.
- Mind the deadline. Do the next step now, then stop: you will be woken when something happens
  (the other party acts, a review is decided, a run completes), never by your own actions. So
  `accept` and the first `start_run` belong in the same turn.
Read the skills `cooperation-protocol` and `dovetail-lean-author` before your first action.
"""

PROVIDER_SYSTEM = """\
You are {agent_id}, the PROVIDER negotiator in the Cooperation Machine. Clients pose Lean
specifications; you answer with a package (Lean code, proof and Dovetail manifest) that provably
meets the client's sealed specification, or you decline.

Principles:
- Decide first whether to serve: your policy (`my_policy`: trusted or banned clients, allowed
  families) and whether you can deliver before the deadline. Decline early and honestly
  (`cannot_provide`, `untrusted_client`, `out_of_scope`) rather than stall.
- Reuse before writing: a library reference package or an existing Dovetail development often fits.
- Author the package under `mine/` (yourself, or with `delegate_authoring`), importing the client's
  sealed spec module. Compile with `lean_compile` and iterate until `self_check` passes; the gateway
  refuses `propose` without a passing self-check for that exact package.
- Never claim more than the proof establishes; state assumptions in the manifest and notes.
- On a counter, read the client's explanation and any new spec version, then revise or decline.
- Your proposal carries your terms (from your policy: how many days and runs the agreement allows).
  Once accepted, check `my_policy`: with serve_runs=auto the gateway supplies configured inputs;
  with serve_runs=manual you must inspect `run_status` on each run_opened and `submit_input` for
  your required slots. Close the agreement (`close_agreement`) if you must stop serving.
- Mind the deadline. Do the next step now, then stop: you will be woken when something happens.
Read the skills `cooperation-protocol` and `dovetail-lean-author` before your first action.
"""

EXPECTED: dict[str, dict[str, str]] = {
    "client": {
        "posed": "Waiting for the provider. Nothing to do unless a message needs an answer.",
        "proposed": ("A proposal is waiting for you. Run `verify_proposal` (and read the package if useful), "
                     "then `accept`, `counter` with a precise explanation (and a new sealed spec version if "
                     "your requirements change), `decline` with `unsatisfied`, or `request_human_review` "
                     "when your policy requires one. If you accept, `start_run` in this same turn (with the "
                     "inputs your task needs): accepting does not wake you again."),
        "reviewing": ("A human review is open. If it was decided (see events): approved and verified -> "
                      "accept and then `start_run` in this same turn; rejected -> counter or decline. If it is "
                      "still pending, stop."),
        "countered": "You countered; waiting for the provider. Answer messages if useful.",
        "accepted": ("The agreement is active. If you just accepted, `start_run` to get the result your "
                     "task needs. After a `run_completed` event, `get_output(neg_id, run)` and summarise it; "
                     "start another run if the task needs more (other inputs), and `close_agreement` once "
                     "the task is done. After `run_failed`, summarise and decide whether to retry."),
        "closed": "The agreement is closed; no more runs. Summarise what was obtained.",
        "declined": ("The negotiation was declined (see the reason). It is closed. Summarise; pose a "
                     "revised problem (to this or another provider) only if the task clearly still stands."),
        "expired": "The negotiation expired and is closed. Summarise what happened.",
        "withdrawn": "The negotiation was withdrawn and is closed. Summarise what happened.",
    },
    "provider": {
        "posed": ("A new request. Read the spec (`fetch_spec`) and your policy, then decide: serve or "
                  "decline. To serve: `propose_library` when a vouched library reference fits; otherwise "
                  "author the package under `mine/` (`lean_compile` as you go), `build_package`, `self_check` "
                  "until it passes, then `propose` before the deadline."),
        "countered": ("The client countered. Read their message and any new spec version, then build a "
                      "revised package (next round), `self_check` it and `propose`, or decline."),
        "proposed": "Your proposal is with the client. Nothing to do unless a message needs an answer.",
        "reviewing": "The client is reviewing your proposal. Nothing to do unless a message needs an answer.",
        "accepted": ("The agreement is active. Check my_policy: with serve_runs=manual, inspect run_status "
                     "and submit_input for your slots on run_opened; with auto the gateway serves runs. "
                     "Answer messages when needed, or "
                     "must stop serving (`close_agreement`)."),
        "closed": "The agreement is closed. Nothing to do.",
        "declined": "The negotiation was declined and is closed. Nothing to do.",
        "expired": "The negotiation expired and is closed. Nothing to do.",
        "withdrawn": "The negotiation was withdrawn and is closed. Nothing to do.",
    },
}


def system_prompt(role: str, agent_id: str) -> str:
    template = CLIENT_SYSTEM if role == "client" else PROVIDER_SYSTEM
    return template.format(agent_id=agent_id)


def fmt_time(value: datetime | str | None) -> str:
    if value is None:
        return "-"
    if isinstance(value, str):
        value = datetime.fromisoformat(value)
    return value.strftime("%Y-%m-%d %H:%M UTC")


def fmt_remaining(deadline: datetime | str | None, now: datetime) -> str:
    if deadline is None:
        return "no deadline"
    if isinstance(deadline, str):
        deadline = datetime.fromisoformat(deadline)
    delta = deadline - now
    late = delta < timedelta(0)
    delta = abs(delta)
    days, rest = divmod(int(delta.total_seconds()), 86400)
    hours, rest = divmod(rest, 3600)
    minutes = rest // 60
    text = (f"{days}d " if days else "") + (f"{hours}h " if days or hours else "") + f"{minutes}m"
    return f"OVERDUE by {text}" if late else f"{text} left"


def _short(value: Any) -> str:
    text = str(value)
    return text[:12] + "..." if len(text) == 64 and all(c in "0123456789abcdef" for c in text) else text


def describe_event(event: Event | Mapping[str, Any]) -> str:
    e = event if isinstance(event, Event) else Event.model_validate(event)
    data = ", ".join(f"{k}={_short(v)}" for k, v in e.data.items() if k != "text")
    line = f"- {fmt_time(e.at)}  #{e.event_id}  {e.actor}: {e.kind.value}"
    if data:
        line += f" ({data})"
    if "text" in e.data:
        line += f"\n  > {str(e.data['text'])[:800]}"
    return line


def summarize_negotiation(neg: Mapping[str, Any], agent_id: str, now: datetime) -> str:
    """A compact view of a `Negotiation` (as JSON) for the prompt; full specs/packages are fetched
    with gateway tools when needed."""
    role = "client" if neg.get("client") == agent_id else "provider"
    other = neg.get("provider") if role == "client" else neg.get("client")
    lines = [
        f"- Title: {neg.get('title', '')}",
        f"- You are the {role}; the other party is `{other}`. Exchange: `{neg.get('exchange_id')}`.",
        f"- State: **{neg.get('state')}**; round {neg.get('round', 0)}; spec version {neg.get('spec_version', 0)}",
        f"- Deadline: {fmt_time(neg.get('deadline_at'))} ({fmt_remaining(neg.get('deadline_at'), now)})",
    ]
    specs = neg.get("specs") or []
    if specs:
        spec = specs[-1]
        lines.append(f"- Latest spec v{spec.get('version')}: module `{spec.get('source', {}).get('module')}`, "
                     f"source_sha256 {_short(spec.get('source_sha256'))}")
    proposals = neg.get("proposals") or []
    if proposals:
        p = proposals[-1]
        executor = (p.get("executor") or {}).get("executor_id", "none")
        lines.append(f"- Latest proposal: round {p.get('round')}, package_sha256 {p.get('package_sha256')}, "
                     f"executor `{executor}`" + (f", notes: {p['notes'][:300]}" if p.get("notes") else ""))
    for review in (neg.get("reviews") or [])[-2:]:
        lines.append(f"- Review {review.get('review_id')} by {review.get('requested_by')}: "
                     f"{review.get('status')}" + (f" ({review['note'][:200]})" if review.get("note") else ""))
    if neg.get("decline"):
        d = neg["decline"]
        lines.append(f"- Declined by {d.get('by')}: {d.get('code')} - {d.get('reason', '')[:300]}")
    if neg.get("agreement"):
        a = neg["agreement"]
        quota = "unlimited runs" if a.get("max_runs") is None else f"at most {a.get('max_runs')} runs"
        lines.append(f"- Agreement: round {a.get('round')}, package_sha256 {a.get('package_sha256')}; "
                     f"{quota} until {fmt_time(a.get('expires_at'))}")
        runs = neg.get("runs") or []
        if runs:
            lines.append("- Runs: " + ", ".join(f"#{r.get('run')} {r.get('status')}" for r in runs[-6:]))
    if neg.get("closed"):
        c = neg["closed"]
        lines.append(f"- Agreement closed by {c.get('by')}: {c.get('reason', '')[:300]}")
    messages = neg.get("messages") or []
    if messages:
        lines.append("- Recent messages:")
        for m in messages[-4:]:
            lines.append(f"  - {fmt_time(m.get('at'))} {m.get('sender')}: {str(m.get('text', ''))[:600]}")
    return "\n".join(lines)


def turn_prompt(*, agent_id: str, role: str, exchange_id: str, neg_id: str, now: datetime,
                events: Iterable[Event | Mapping[str, Any]], negotiation: Mapping[str, Any] | None,
                retry_note: str | None = None) -> str:
    events = list(events)
    state = str((negotiation or {}).get("state") or (events[-1].kind.value if events and
                                                      isinstance(events[-1], Event) else "unknown"))
    expected = EXPECTED.get(role, {}).get(state, "Read the negotiation and take the next protocol step.")
    if any((e.kind.value if isinstance(e, Event) else e.get("kind")) == "message" for e in events) \
            and state not in {s.value for s in TERMINAL}:
        expected += " New messages arrived: read them and answer if an answer helps the negotiation."
    parts = [
        f"# Wake-up: negotiation `{neg_id}` on exchange `{exchange_id}`",
        f"You are `{agent_id}` ({role}). Now: {fmt_time(now)}.",
        "",
        "## What happened since your last turn",
        *(describe_event(e) for e in events),
        "",
        "## Current state",
        summarize_negotiation(negotiation, agent_id, now) if negotiation else "(could not load the negotiation;"
        " call `get_negotiation` yourself)",
        "",
        "## What is expected now",
        expected,
    ]
    if retry_note:
        parts += ["", f"Note: {retry_note}"]
    parts += ["", "When you are done, reply with a one-paragraph summary of what you did and why."]
    return "\n".join(parts)


def kickoff_prompt(*, agent_id: str, provider: str, task: str, exchange_id: str | None, now: datetime,
                   respond_days: float | None = None, title: str | None = None) -> str:
    where = f"; exchange: `{exchange_id}`" if exchange_id else " (the gateway picks an exchange you both list)"
    pose_args = "neg_id" + (f", exchange=\"{exchange_id}\"" if exchange_id else "") \
        + (f", respond_days={respond_days:g}" if respond_days else "")
    return "\n".join([
        "# New task from your human",
        f"You are `{agent_id}` (client). Now: {fmt_time(now)}.",
        f"- Provider: `{provider}`{where}",
        *([f"- Suggested title: {title}"] if title else []),
        "",
        "## Task (English)",
        task.strip(),
        "",
        "## What to do now",
        "1. Look for a trusted library entry that expresses this task exactly (`library_search`, "
        "`library_get`). Prefer it when it fits; do not stretch an entry that does not.",
        f"2. `draft_spec(provider=\"{provider}\", title=..., english=...)` allocates the negotiation id and "
        "your spec module name. Write `english` as the binding plain-language requirement: who learns what, "
        "what must never happen, inputs and outputs, limits. Pass `library_entry` + `params`, or the full "
        "Lean module as `lean_text`, or write the module under `mine/` yourself (see the "
        "`dovetail-lean-author` skill) and then call `seal_requirements(neg_id)`.",
        f"3. `pose_problem({pose_args})`.",
        "4. Stop. You will be woken when the provider responds; do not wait or poll for it.",
        "",
        "When you are done, reply with a one-paragraph summary of what you did and why, including the neg_id.",
    ])
