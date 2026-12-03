"""Agents: pluggable model backends, the event-driven runner, workspaces and prompts.

common.py     state layout, gateway MCP spec, env forwarding, transcripts, process-group subprocesses
workspace.py  state/<agent>/workspace: AGENTS.md (+ CLAUDE.md link), skills, `dovetail`, `mine`
prompts.py    role prompts and per-turn prompts (events + negotiation summary + deadline)
backends/     codex (default), claude, scripted; `import pxc.agents.backends` registers them
runner.py     wait_events -> one resumed backend turn per negotiation; kickoffs for clients
cli.py        `pxc agent run|ask|workspace|codex-login|backends`
"""
