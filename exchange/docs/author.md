# Author: sessions and their states

`pxc author serve` turns a request into a machine-checked library entry. Each request is a *session* that
moves through the states below. The diagram is rendered from `TRANSITIONS` in `src/pxc/author/session.py`,
the only place that defines them: every state change goes through `Session.move()`, which refuses any
other move, and a test checks that this diagram matches the table.

```mermaid
flowchart TD
    start([start]) --> thinking
    thinking -->|"English, the author wrote a statement or asked (or the run failed or was interrupted)"| drafting
    thinking -->|"Lean, the statement passes the library's checks"| agreed
    thinking -->|"Lean, the statement does not pass"| rejected
    thinking -->|"Lean, the check could not run"| failed
    drafting -->|"the requester answers"| thinking
    drafting -->|"the requester agrees to a passing statement"| agreed
    agreed -->|"the requester asks for the proof"| implementing
    implementing -->|"the proof passes the library's checks here"| implemented
    implementing -->|"the proof is unfinished, the run failed or a restart interrupted it"| agreed
    implemented -->|"sent to the library"| submitted
    submitted -->|"the library machine-checked and committed it"| committed
    submitted -->|"the library rejected it"| rejected
    committed --> done([done])
    rejected --> done([done])
    failed --> done([done])
```

| State | Meaning | Who acts next |
|---|---|---|
| `thinking` | The model is drafting or revising the statement (English), or the library's checks run on a given statement (Lean). | The author |
| `drafting` | The author answered: a statement that passes the checks, a statement with check errors, or only questions. | The requester answers (`say`) or agrees (`agree`, once `spec_ok`) |
| `agreed` | The statement is frozen. | The requester asks for the proof (`implement`) |
| `implementing` | The model writes the proof; the library's checks run here. | The author |
| `implemented` | The proof passes here; it is being submitted. | The author (`submit` again if the library was unreachable) |
| `submitted` | The library re-checks the submission. | The library |
| `committed` | Machine-checked and committed to `library/proposals`, not human reviewed. | Done |
| `rejected` | The Lean statement is incompatible with the library, or the library refused the submission. | Done |
| `failed` | A Lean statement could not be checked at all. | Done |

## Asking before writing

An English request can leave open a choice that changes what would be proved: what is modelled, which
quantities, bounds, who may act, what happens on failure or over time. The author then asks a few specific
questions, each with the options it sees and the one it would pick, and writes no statement yet. The session
stays in `drafting` with no statement and no failed check. The requester answers with `say`, and the author
writes or revises the statement as far as the answers settle it, asking again if something still decides the
claim. A clear request gets a statement directly, together with the modelling choices to confirm.

## Replaying a session (demos)

A live session varies from run to run and spends model credit. For a demo, record a session once and replay it:
each model run then returns the recorded turns in order (the same questions, statement and proof), while the
tools, Lean and the library still run for real. Nothing calls a model.

```sh
pxc author export --url http://author.idai.internal/author/api au_… --out auction.json   # once, after a good run
pxc author serve --replay auction.json --library-url http://10.6.0.1:8702/library/api --port 8713
```

Then drive it like a live author, with the same steps as the recording: the same number of messages, then
`agree` and `implement`. The requester's words may differ; the author's answers do not. Use a new entry id
(the recorded entry may already be in the library): the recorded Lean is rewritten to the new entry's
namespace. Each replayed run is marked `replay:<model>` and costs nothing. A replay server hands out the
recording's runs once; restart it to replay the session again.

## Inspecting a session

`/author/` lists every session with its conversation, statement, proof, checks and library verdict, and each
model run step by step: its prompt, every turn's text, each tool call with its input and output, why it stopped,
its cost and the check that followed. The same data is in `GET /author/api/sessions/{id}?full=true` and
`GET /author/api/sessions/{id}/runs`.
