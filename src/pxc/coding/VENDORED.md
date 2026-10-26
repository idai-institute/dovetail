# Vendored: the thesis coder harness

`src/pxc/coding/` is a copy of the per-provider coder harness from the thesis repository. In that harness each coding model edits files with the tool its own family was trained on. The copy is adapted for writing Lean against Dovetail. The thesis repository itself is not modified.

- **Source:** `thesis/lab/simlab/agency/coding/` and `thesis/lab/simlab/agency/backends.py`.
- **Commits:** the harness was introduced in `6f70d5e00e7084d6576721e19fae8da4c53a7379` (2026-10-08). `5b0ad3b2f85f83cbc739f1a35f5bf081a0abbfbe` (2026-10-09) added `Literal` types to `registry.py` and `patch.py`.
- **Copied at:** thesis `HEAD` `f7bcd981250be74daf6543245aafe7fde3802c14` (2026-10-24). At that point the `coding/` files were still identical to `5b0ad3b`.
- **Markers:** every adapted line is marked `pxc:` in the code.

## Files copied byte for byte

`tests/coding/test_coding_vendored.py` checks that these files still have the thesis's sha256. Don't edit them here. To pick up a change, copy the new thesis version over the file and update the hash below.

| File | Origin (`thesis/lab/simlab/agency/coding/`) | sha256 |
|---|---|---|
| `registry.py` | `registry.py` | `5dbbb80795ec8e2ece4784fc82d498300c3aaf2e261ad8e45ee099cf317e6f3d` |
| `codex.py` | `codex.py` | `08fbf6ad6d31fcd3d1cd2c472c9acfca5680c0d7a473666e165ec5b95df7650e` |
| `codex_models.json` | `codex_models.json` | `5d74d76e03b79081c8607887ffe8141bfa19ef42874f87b266d274391205a168` |
| `patch.py` | `patch.py` | `bd3ac8947c4bf9af3fd948551b6b13e3b97af8e41a58b6b07b6895bd087d2d36` |
| `edits.py` | `edits.py` | `8316d73660538c81bee1ece2d20921a396b7d5afec2a2e3baa722512aef232fc` |

Some messages in these files still name thesis paths and commands:
- `registry.py`'s refusal messages mention `simlab/agency/coding/registry.py` and `--unverified-coder`. `backend.py` adds the pxc equivalent, `options.allow_unverified = true`, to the `UnverifiedCoder` message.
- The `codex_models.json` snapshot is refreshed in the thesis with `simlab codex-models --write` and then copied here again.

## Adapted files

| File | Origin | What changed |
|---|---|---|
| `tools.py` | `coding/tools.py` (sha256 `894afdcc…`) | See below |
| `clients.py` | `coding/clients.py` (sha256 `d0d6bc1a…`) | See below |
| `support.py` | `agency/backends.py` (sha256 `e2c14538…`), only the parts `clients.py` imports | See below |
| `workbench.py` | `coding/workbench.py` (sha256 `e4ffadaf…`) | See below |
| `__init__.py` | `coding/__init__.py` | The module map was rewritten. It imports `backend`, so `import pxc.coding` registers the `workbench` backend. |

### `tools.py`

**Unchanged** (contiguous verbatim blocks):
- `ToolSpec` and `_schema`;
- the edit tools: `APPLY_PATCH`, with Codex's freeform Lark grammar and description taken from `codex_models.json`, `EDIT`, `WRITE` and `text_editor_spec`;
- `edit_tools` and `edit_help`;
- `ToolError` and `_path`.

**Rewritten:**
- the module docstring and the constants;
- `SHARED`: the same four tools with descriptions for Lean. `list_files` now takes an optional folder.
- `Workspace`: it is now backed by the disk instead of memory.
  - `mine/` resolves to `<dovetail>/Dovetail/Exchange/{Requests|Candidates}/<agent>/`, which gives the agent and its area. It is the only writable place, and only for `.lean` files whose path components are Lean identifiers. Each write is resolved, symlinks included, and must stay inside that folder.
  - `dovetail/` is read-only and has size limits. `.lake` and other hidden or build folders are skipped.
  - `context/` is read-only. Its files are kept in memory, plus any files in the workspace's own `context/` folder.
- The editing path. The appliers still operate on a dict:
  1. The files an edit names are read.
  2. The vendored `apply_patch`, `str_replace` or `text_editor` runs.
  3. Every changed path is checked before anything is written. If one fails, nothing is written.
- `run_check` calls `check(changed_modules)`.

### `clients.py`

- The helpers come from `support.py` instead of `..backends`.
- A history entry `{"user": text}` is sent as a user message, which lets a resumed session continue. For Anthropic it is merged into the tool-result turn, and a final answer with no calls gets no empty results message.
- `check_coder` holds the refusals that `make_coder` makes before any key lookup.
- `make_coder` takes a `cache`. Its error for a missing key names the project's `.env`.

### `support.py`

**Unchanged:**
- `Price`, `PRICES` and `usage_counts`;
- `RunAborted`, `SpendLimit` and `BackendFailure`;
- `CostTracker` and `Cache`.

**Changed:**
- `_post` uses `httpx2`.
- `CACHE_DIR` is `state/.cache`.
- `load_env_keys` calls `pxc.core.config.load_env`, which uses no python-dotenv and never overrides variables that are already set.

### `workbench.py`

**Unchanged:** the loop in `run_workbench`, with no `Agent`. It takes the coder, the workspace, the brief and a record that it fills in place, so turns survive an abort. It can continue a resumed history and stops at a deadline.

**Rewritten for Dovetail:**
- `add_context` / `problem_text`:
  - `problem.md` holds the task, the target modules and the sealed spec module.
  - `dovetail_guide.md` is the `dovetail-lean-author` skill without its front matter, taken from `<workspace>/.agents/skills/` or the project's `skills/`. The skill's `references/` files go next to it. It is optional.
  - It also adds the caller's spec text and the earlier diagnostics.
- `coder_prompt`: short like the original. It covers the role, the workspace layout, the rules (no `sorry`, `admit`, `native_decide` or new axioms; `autoImplicit false`; import the sealed spec; minimal imports) and how to finish.
- `lean_check` replaces the thesis's sandbox replay with three steps:
  1. the rules check (`rule_problems`, with comments ignored);
  2. `LeanToolkit.compile` for every changed module;
  3. the optional self-check callable.

**Dropped:** `answer_files`, which accepted whole files in the final answer. Lean files are written only through the edit tools.

## New files (not from the thesis)

- `backend.py`: `WorkbenchBackend`, which is `@register_backend("workbench")`.
- `cli.py`: `pxc coder prompt` and `pxc coder models`.

## Tests

| Test | Origin |
|---|---|
| `tests/coding/test_coding_edits.py` | `thesis/lab/tests/test_coding_edits.py`, with only the imports and docstring changed |
| `tests/coding/test_coding_registry.py` | the registry section of `thesis/lab/tests/test_coding_workbench.py`. The refusal goes through `make_backend`. |
| `tests/coding/test_coding_backend.py` | the end-to-end and fake-HTTP sections of `test_coding_workbench.py`, rewritten for the Lean workspace and the backend |
| `tests/coding/test_coding_workspace.py` and `test_coding_vendored.py` | new |
