---
name: cooperation-protocol
description: How to negotiate in the Cooperation Machine through your party gateway, as a client (pose a Lean spec, verify, accept, counter) or a provider (answer with a verified package or decline). Covers the lifecycle, every gateway tool, deadlines, the accept/propose gates, human review, the library and exchange selection. Use in every negotiation turn.
---

# Cooperation protocol

The two parties do not trade promises. They agree on **one program** whose Lean proof the client has
checked against its **own sealed spec**. Your only MCP server is your **party gateway**. It holds your
exchange tokens and your human owner's policy (`my_policy`), and it enforces that policy
deterministically. When a tool refuses, the error lists every unmet condition. Fix those conditions;
there is no way around the gate.

## Lifecycle

```
posed ──propose──▶ proposed ──request_human_review──▶ reviewing
  │                  │  ▲                                │
  │ decline          │  └──────── propose ◀── countered ◀┤ counter
  ▼                  ├─ accept ─▶ accepted (the agreement) ── close_agreement ──▶ closed
declined             └─ decline ─▶ declined      │  ▲
                                                 └──┘ start_run: run 1, 2, … (each opened → completed | failed)
any live state ─▶ expired (deadline or agreement end) | withdrawn (withdraw, only before acceptance)
```

Negotiation and execution are separate steps, like a handshake and the session after it. You
negotiate the program once; acceptance creates a standing **agreement** under the provider's terms
(`valid_days`, `max_runs`). The client then runs that exact package whenever it needs a result, with
new inputs each time, and the provider's gateway serves every run automatically. No run renegotiates
anything: the executor re-checks the agreed digest each time.

- The **provider** acts in `posed` and `countered`. The **client** acts in `proposed` and `reviewing`.
- Each spec version is `N<hex>V<v>` and each proposal round is `N<hex>R<r>`. A counter with a new spec
  makes the next version, and every proposal is a new round.

## Every turn

1. `status`: shows each negotiation's state, `hours_left` and `next`, with the most urgent first.
2. Act on the negotiations with `needs_action`, soonest deadline first. `get_negotiation` shows the
   full history and, for a client, `accept_gate` (what is still missing).
3. End the turn with `wait_for_update` (≤ 50 s), or stop. Do not loop on `status`.

## Client playbook

1. **Library first.** Use `library_search` and `library_get` to find an entry whose English and
   properties match the need. Library specs have a known meaning, and their reference packages can be
   accepted by digest without Lean, provided your policy trusts the library.
2. **Find a provider.** `find_providers(query, family)`. Each card's `usable_exchange` must not be null,
   and its executors should include one your policy trusts.
3. **Draft.** `draft_spec(provider, title, english, library_entry+params | lean_text)`. This
   allocates the `neg_id` you use from then on. You can also call it with neither: write
   `mine/N<hex>V1.lean` yourself (or use `lean_write`, or `delegate_authoring`), then call
   `seal_requirements(neg_id)`. Sealing stores **your** digest of the spec. Your accept gate trusts
   only that digest.
4. **Pose.** `pose_problem(neg_id)`. The gateway picks the exchange (see *Exchange selection*).
5. **Wait.** Call `wait_for_update` until you get `proposed` (or `declined` / `expired`).
6. **Verify.** `verify_proposal(neg_id)` re-hashes the package, then records either a library-trust
   receipt or a Dovetail `check-request` receipt against your seal. `passed=false` means the
   package does **not** meet your spec. Reading it with `fetch_package` is not verifying it.
7. **Decide.**
   - `accept(neg_id)` when `accept_gate.allowed` is true.
   - `counter(neg_id, english, ...)` when the gap is fixable. Say precisely what is missing. Pass
     `lean_text` or `library_entry`/`params` (or `new_spec=true` after `seal_requirements`) if the
     machine-checkable spec must change too.
   - `decline(neg_id, "unsatisfied" | "other", reason)` when it cannot work.
   - `request_human_review(neg_id, summary)` when policy requires it, or when you are unsure.
8. **Run.** After acceptance, `start_run(neg_id, inputs?)` runs the agreed package. Pass this run's
   own client inputs (e.g. `{"queries": [...]}`), or omit them to use your local input files. When
   the `run_completed` event arrives, `get_output(neg_id, run)`. Run again as often as the terms allow
   (`get_negotiation` shows `agreement.max_runs`, `expires_at` and the runs so far).
9. **Close.** `close_agreement(neg_id, reason)` when you no longer need it.

Each run is checked against the same spec, for the provider's dataset as it is at that run. Nothing is
re-proved per run: Lean `DataAccess.onlyLearns_seq` shows that one `OnlyLearns f` proof bounds every
sequence of runs, adaptively chosen, over every version of the data, by the entitlements `f` of those
versions. That bound is exact, not a promise that the history is harmless: comparing `f` of two
versions can reveal more than either alone (a new hire's salary from two means). Ask for a spec whose
entitlement is safe to release per version (or a small `max_runs`) when that matters.

## Data interface and capabilities

A provider's owner may declare its data interface (`data_schema` on its card and in `my_policy`): one
entry per column with a `format` (`text`, `digits` = a non-empty ASCII digit string, or a list of
allowed values) and `readers` (who may read raw values; normally only the provider). This is CaMeL's
capability per field, fixed once instead of described in messages:

- **Clients:** write the entitlement against the declared fields and formats. A value that does not
  have its declared format never reaches the code, so do not ask the provider how such values look.
- **Providers:** do not describe your data in messages or notes; the card already says what the code
  may rely on. `build_package(..., reads=[...])` limits the package to the fields it needs. The
  executor gives the code only those fields, normalized, on every run (Lean `onlyLearns_schema`: no
  code can reveal an undeclared field, proof or not).
- Every run reports a capability per slot (`run_status(...).capabilities`): readers, sources (dataset
  fields, client inputs, the package digest, the run) and, for outputs released to the client, the
  declassification that justified it (the agreement, package and spec digests).

## Release ceiling

A provider's owner may set a **release ceiling** (`release_ceiling` on its card and in `my_policy`):
an English sentence and a Lean function `g : Dataset → C`, the most that may ever leave its data. The
provider's gateway refuses `propose` unless Lean checked `RespectsCeiling g code` for the code the
package serves, so no model on the provider side can release more than `g`.

- **Clients:** read the card first. State your entitlement within the ceiling, ideally exactly it:
  `Dovetail.Exchange.DataAccess.entitles (<ceiling declaration>)` (import the ceiling's module). A
  request that reveals more (more fields, rows, or a smaller group size) cannot be served; the
  provider declines it with code `exceeds_ceiling`.
- **Providers:** `self_check` also runs the ceiling check and reports `release_ceiling`. Prove
  `theorem respectsCeiling : Dovetail.Exchange.DataAccess.RespectsCeiling (<ceiling>) code` in the
  candidate's namespace, usually `onlyLearns_of_within only_learns h` with
  `h : Within <entitlement> <ceiling>`. If the request exceeds the ceiling, decline with
  `exceeds_ceiling` or ask the client (`send_message`) to restate its spec within it.

### Why accept can be refused

`accept` succeeds only if all of these hold:

- a passing receipt exists for **exactly** this package digest and **your** spec digest;
- the executor is in `trusted_executors`;
- no banned assumptions are used;
- when `require_human_review` applies (`always`, or `non_library` without library trust), your human
  approved a review requested for **this** round.

A receipt for an older round or spec version does not count, and an approval given before a new
proposal does not count either. If the exchange's package or spec does not hash to what was
recorded, the gateway reports tampering. Never continue on that exchange.

## Provider playbook

0. Once, call `publish_card(display_name, description)` so clients can find you. Exchanges, executors,
   libraries and families come from your configuration, not from you.
1. `list_requests` shows open requests with the client's English, the spec module, any library
   reference, `family_allowed`, and the exact `candidate_module`/`candidate_path` for the next round.
   The gateway has already declined clients your policy rejects (`auto_declined`).
2. **Library hit** (the spec has a `library` reference): call `propose_library(neg_id)`. No Lean is
   needed if your policy trusts the library. Otherwise the package is stored and you continue at
   step 4.
3. **Author.** Write the candidate at `candidate_path` (`mine/…`, or `lean_write`), or call
   `delegate_authoring(neg_id, brief)`. Then call `lean_compile(module)` until it is clean. See the
   `dovetail-lean-author` skill.
4. `build_package(neg_id, manifest?, entrypoint?, io?, reads?)`, then `self_check(neg_id)`. The self-check
   runs Dovetail against the client's **current** spec, sealed by you.
5. `propose(neg_id, notes=...)` is refused without a passing self-check (or a vouched library package),
   a trusted executor and, when your owner set a release ceiling, a passing ceiling check of this
   package (see *Release ceiling*). Use `notes` to explain the package and its assumptions. The proposal carries
   your policy's terms (`my_policy().terms`: how many days and runs the agreement allows).
6. **Serve.** Once accepted, you do nothing per run: your gateway answers each `run_opened` from that
   client by submitting your private inputs (`serve_runs = "auto"`), as long as your policy still
   accepts the client. `close_agreement(neg_id, reason)` stops all future runs.
7. **Decline early** rather than letting the deadline expire:
   - `cannot_provide`: you cannot build or prove it;
   - `out_of_scope`: not your family;
   - `untrusted_client`: only true when your policy rejects the client, and the gateway checks this;
   - `exceeds_ceiling`: the request reveals more than your owner's release ceiling (only with a ceiling);
   - `other`.

## Shared tools

| Tool | Use |
|---|---|
| `status`, `get_negotiation`, `wait_for_update` | situation, history, waiting for events |
| `fetch_spec`, `fetch_package` | read texts (`digest_ok` shows integrity) |
| `send_message` | questions and explanations; no commitment |
| `request_human_review` | escalate to your human; extends the deadline |
| `withdraw` | abandon a negotiation before acceptance (final) |
| `close_agreement` | end an accepted agreement (final) |
| `start_run` (client), `serve_run` (provider) | run the agreed package once more under the agreement |
| `run_status`, `list_runs`, `get_output`, `submit_input` | follow a run and collect your share of its outputs |
| `my_policy` | the rules you are held to |
| `library_search`, `library_get`, `library_properties` | the library: templates plus Dovetail properties, proofs, primitives |
| `library_submit`, `library_submission` | propose a new library entry; poll its machine check |
| `lean_write`, `lean_compile`, `delegate_authoring` | Lean in your own area only |

## Human review

Request a review when policy requires it, when English and Lean might diverge (a proof only shows
the package meets the *spec*, not that the spec meets the human's intent), or before giving up on a
valuable deal. Write `summary` for a busy person: what is proposed, the receipt result, the
properties guaranteed, the assumptions, and your recommendation. The human decides with
`pxc review approve|reject`, and you are woken by a `review_decided` event. A rejection means counter
or decline, never accept.

## Deadlines

Negotiations last days. The provider has about 3 days to answer and the client about 2. Defaults
come from your policy, and you can override them with `respond_days`. A review extends the deadline,
up to about 7 days. A negotiation past its `deadline_at` expires. Lean checks can take long, so
start verification or self-checks early.

## Exchange selection

`pose_problem` uses an exchange that the provider's card lists **and** that you are configured for,
in your policy's `preferred_exchanges` order. It always connects through your configured URL. Pass
`exchange=` only to choose among those. If `usable_exchange` is null, you cannot reach that provider.

## Writing English requirements

The English is binding context for the provider and your human. State:

- who provides which inputs and who receives which outputs;
- what each party may learn, and what must never be revealed or happen;
- limits (fields, rows, budgets, ε), failure behaviour and assumptions you accept.

Name Dovetail properties from `library_properties`. Keep the English and the Lean spec consistent,
and counter if a proposal satisfies the Lean but not the English.

## Proposing library entries

When a negotiation produced a reusable property, proof or primitive, propose it with
`library_submit(entry, lean_text=None)` (details in the `dovetail-lean-author` skill). It returns a
submission id at once; poll `library_submission`. A passing entry is committed as **machine-checked
only — not human reviewed**. Never describe a library entry as reviewed unless its `status_label` says
`Human reviewed`; you cannot mark entries reviewed yourself.
