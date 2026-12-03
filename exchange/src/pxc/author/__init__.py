"""The author: an AI that turns a request into a machine-checked entry of the library.

session.py  sessions (SQLite): drafting -> agreed -> implementing -> submitted -> committed | rejected
checks.py   the library's submission rules and machine check, run against the author's own Lean tree
brief.py    what the coding model is told in each stage
service.py  the worker: English drafts and replies, Lean statements checked at once, proofs, submission
rest.py     the REST API at /author/api
cli.py      `pxc author serve` and the requester's commands (new, say, agree, implement, show, list)

The author never marks anything reviewed or machine-checked itself: the library's checker decides.
"""
