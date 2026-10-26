"""The coder: a coding model that writes a party's Lean files through tools, in the edit format its family was trained on.

Vendored from the thesis's lab/simlab/agency/coding/ (see VENDORED.md), adapted to Dovetail/Lean:

registry.py   which edit format each model was trained on, and whether we verified it (live runs refuse others)
codex.py      the apply_patch harness Codex gives each OpenAI model (snapshot: codex_models.json)
patch.py      OpenAI's V4A patches (apply_patch); edits.py: Claude Code's str_replace, Anthropic's text editor
tools.py      the workspace on disk (mine/ writable .lean, dovetail/ and context/ read-only) and the tools
workbench.py  the loop: a short Dovetail brief, then tool turns until the coder answers without a tool call
clients.py    coders: OpenAI Responses, OpenAI-compatible Chat Completions, Anthropic Messages, fake, offline
support.py    the helpers clients.py needs from the thesis's backends.py (HTTP post, cache, cost tracking)
backend.py    WorkbenchBackend: the `workbench` AgentBackend (imported here, so `import pxc.coding` registers it)
cli.py        `pxc coder prompt` and `pxc coder models`
"""

from . import backend as backend  # noqa: F401  registers the "workbench" backend
