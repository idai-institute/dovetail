"""Live showcase participants; only models and explicit operator reviews advance agreements."""
from __future__ import annotations

import asyncio
import os
import time
from pathlib import Path

from pxc.core.backend import TurnResult
from pxc.core.config import executor_token_env, load_agent_config
from pxc.core.mcp_client import McpClient
from pxc.dovetail.errors import DovetailError, require
from pxc.dovetail.store import atomic_write

from .world import CLIENT, PROVIDER, load_secrets, to_toml


def owner_text(value: str | None) -> str | None:
    if value is None:
        return None
    if value.startswith("@"):
        path = Path(value[1:]).expanduser()
        require(not path.is_symlink() and path.is_file() and path.stat().st_size <= 32768,
                "showcase_goal_invalid", "Goal files must be regular files of at most 32 KiB.")
        value = path.read_text()
    require(bool(value.strip()) and len(value.encode()) <= 32768,
            "showcase_goal_invalid", "Provide a nonempty goal of at most 32 KiB.")
    return value.strip()


def live_configuration(root, config):
    for actor in (CLIENT, PROVIDER):
        path = root / "agents" / (actor + ".toml")
        agent = load_agent_config(path)
        agent.backends["negotiator"].timeout_s = config["turn_timeout"]
        if agent.backends["negotiator"].kind == "codex":
            agent.backends["negotiator"].options["api_key_env"] = "OPENAI_API_KEY"
        instructions = ("Interact through your Dovetail gateway. Do not read the other participant's files, "
                        "tokens, databases or private inputs. Never supply an operator review decision. ")
        if actor == CLIENT:
            instructions += ("Carry out the owner's goal, retrieve actual outputs, and close the agreement when done. "
                             "Use distinct inputs when the goal requires repeated execution. ")
        else:
            instructions += ("Run serving is manual: on run_opened, use run_status and submit_input to supply "
                             "your own required slots from your configured inputs. Do not wait for an automatic server. ")
        agent.policy.instructions = instructions + (agent.policy.instructions or "")
        atomic_write(path, to_toml(agent.model_dump(mode="json")).encode())


class BudgetBackend:
    """Count durable runner turns, including the row inserted before this backend is called."""

    def __init__(self, backend, runner, limit):
        self.backend, self.runner, self.limit = backend, runner, limit
        self.name = backend.name

    async def run_turn(self, request):
        used = self.runner.db.one("SELECT COUNT(*) AS used FROM turns")["used"]
        if used > self.limit:
            return TurnResult(ok=False, session_id=None, final_text="",
                              error=f"Model turn budget exhausted ({self.limit}); retained state is available for inspection.")
        return await self.backend.run_turn(request)


def budget_runner(runner, config):
    factory = runner.backend_factory
    runner.backend_factory = lambda backend: BudgetBackend(factory(backend), runner, config["max_turns"])


async def client(root, runner, config, deadline):
    from .showcase import emit, negotiation, ready, read, record, turns

    started = time.monotonic()
    await ready(runner, min(deadline, time.monotonic() + 120))
    existing = runner.db.one("SELECT task_id FROM tasks ORDER BY created_at LIMIT 1")
    task = existing["task_id"] if existing else runner.queue_task(PROVIDER, config["task"], title="Live protocol showcase")
    prior = read(root / "client-status.json") if (root / "client-status.json").is_file() else {}
    previous, seen_reviews = None, set()
    while time.monotonic() < deadline:
        row = runner.task(task) or {}
        identities = row.get("neg_ids") or []
        state = await negotiation(runner, identities[-1]) if identities else None
        if state:
            if (state["state"] == "closed" and prior.get("phase") == "complete"
                    and prior.get("negotiation") == state["neg_id"] and prior.get("agent_mode") == "live-model"):
                emit("status", **prior, retained_result=True)
                return
            if state["state"] != previous:
                previous = state["state"]
                record(root, "client", phase=previous, negotiation=state["neg_id"], lean=config["lean"],
                       backend=config["backend"], agent_mode="live-model")
            for item in state.get("reviews", []):
                if item["status"] == "pending" and item["review_id"] not in seen_reviews:
                    seen_reviews.add(item["review_id"])
                    role = "client" if item["requested_by"] == CLIENT else "provider"
                    emit("review-required", review=item["review_id"], role=role,
                         command=["dovetail", "showcase", "review", "show", item["review_id"],
                                  "--role", role, "--dir", str(root)])
            if state["state"] in {"closed", "declined", "expired", "withdrawn"}:
                completed = [run for run in state["runs"] if run["status"] == "completed"]
                require(state["state"] == "closed" and bool(completed), "showcase_incomplete",
                        "The agreement ended without a completed execution; inspect the agents' explanations.",
                        state=state["state"], negotiation=state["neg_id"])
                target = runner.config.executors[0]
                outputs = []
                async with McpClient(target.url, token=os.environ[executor_token_env(CLIENT, target.executor_id)]) as executor:
                    for run in completed:
                        output = await executor.call("get_output", neg_id=state["neg_id"], run=run["run"])
                        outputs.append({"run": run["run"], "output": output})
                record(root, "client", phase="complete", negotiation=state["neg_id"], outputs=outputs,
                       elapsed_seconds=round(time.monotonic() - started, 3), lean=config["lean"],
                       backend=config["backend"], agent_mode="live-model",
                       reviews=state.get("reviews", []), completion_basis="closed agreement with completed execution")
                return
        turns(await runner.run_once(timeout_s=0.1), runner)
        require((runner.task(task) or {}).get("status") != "failed", "showcase_agent_failed",
                "The client task failed; inspect its retained transcript.")
        await asyncio.sleep(0.1)
    raise DovetailError("showcase_timeout", "The participant reached its time limit; resume with the same directory.")


async def review(args):
    from pxc.gateway.cli import decide, list_reviews, review_gateway, show_review

    root = args.dir.resolve()
    actor = CLIENT if args.role == "client" else PROVIDER
    require(args.action == "list" or args.review, "showcase_review_required", "Supply a review or negotiation id.")
    load_secrets(root / "secrets" / (actor + ".env"))
    gateway = review_gateway(load_agent_config(root / "agents" / (actor + ".toml")))
    if args.action == "list":
        items, errors = await list_reviews(gateway)
        return {"reviews": items, "errors": errors}
    if args.action == "show":
        return {"review": args.review, "text": await show_review(gateway, args.review)}
    return await decide(gateway, args.review, "approved" if args.action == "approve" else "rejected", args.note)
