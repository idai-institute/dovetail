# Documentation site

The Dovetail website is built with [MkDocs](https://www.mkdocs.org/) and
[Material for MkDocs](https://squidfunk.github.io/mkdocs-material/) from
`mkdocs.yml` at the repository root. It serves two audiences from two source
trees, and never copies either.

| Audience | Source | Site path | Content |
| --- | --- | --- | --- |
| Users | `website/content/` | `/`, `/guide/`, `/reference/` | Installing, checking protocols, writing manifests, reading results |
| Developers | `docs/` (mounted) | `/developers/` | Formal definitions, domain developments, audits, contribution workflow |

`docs/` stays the developer reference and remains readable on GitHub as before.
User pages summarize and link into it; when they disagree, the developer
documentation and the Lean statements are authoritative.

## Layout

```text
mkdocs.yml                     site configuration and navigation
website/
├── content/                   user-facing pages (MkDocs docs_dir)
│   ├── index.md               landing page
│   ├── guide/                 task-oriented guide, read in order
│   └── reference/             checker, manifest, report, examples, glossary
├── hooks/                     MkDocs build hooks (pure Python, unit tested)
│   ├── _settings.py           reads extra.dovetail from mkdocs.yml
│   ├── mounts.py              mounts docs/ at /developers/ without copying
│   ├── source_links.py        sends out-of-site links to GitHub; edit URLs
│   └── lean_fences.py         renders ```lean fences with the Lean 4 lexer
├── overrides/                 Material theme overrides
│   ├── main.html              "Developer reference" badge on mounted pages
│   └── assets/                stylesheet, MathJax config, favicon
├── build_site.py              builds the site and the explorer into one directory
├── tests/test_hooks.py        hook unit tests (standard library only)
└── requirements.txt           pinned site toolchain
```

## Build and preview

```sh
python3 -m venv .venv-docs
.venv-docs/bin/pip install -r website/requirements.txt
.venv-docs/bin/mkdocs serve            # http://127.0.0.1:8000, live reload
.venv-docs/bin/python website/build_site.py --out ../dovetail-site   # site + explorer, strict
python3 -m unittest discover -s website/tests
```

`build_site.py` is the one build: CI and the team server both run it. It builds
the MkDocs site with `--strict` and adds the proof explorer under `explorer/`,
with the repository files the explorer cites.

For local work, keep this output outside the checkout as above. The explorer's
copied `.lean` files otherwise enter the proof-input fingerprint, making existing
verification reports appear stale even though the library has not changed.

The site build does not invoke Lean, so it needs no resource limiter.
`mkdocs serve` also reloads when files under `docs/` change.

## Writing pages

- **User page:** add a Markdown file under `website/content/guide/` or
  `website/content/reference/` and list it in `nav` in `mkdocs.yml`.
- **Developer page:** add it under `docs/` as usual and list it under
  `Developers` in `nav` as `developers/<path>`.
- **Links:** use ordinary relative links. Between site pages they are checked by
  the strict build. Links to anything that is not a site page, such as Lean
  modules, manifests, PDFs or root-level records, are rewritten to the GitHub
  source browser at the built commit. A user page links to a developer page with
  `../developers/FILE.md`.
- **Math:** `$…$` and `$$…$$`, rendered by MathJax.
- **Diagrams:** fenced `mermaid` blocks.
- **Callouts:** `!!! note` for the pale-teal card and `!!! warning` for the amber
  caution box, matching `presentations/theme.typ`.

The strict build fails when a page is missing from `nav`, a relative link is
broken, or an anchor does not exist. Anchors use GitHub's slug rules, so the
same `FILE.md#heading` link works on GitHub and on the site.

## Style

Colors and fonts follow `presentations/theme.typ` (ink, teal, pale, paper, muted,
amber; DejaVu Sans). Change them through the tokens at the top of
`overrides/assets/stylesheets/dovetail.css`. The site loads no web fonts; MathJax
and Mermaid are loaded from CDNs at view time.

Keep the house style of `docs/`: state exact claims, name quantifiers, and say
what is *not* established. Prefer linking to the authoritative developer page
over restating a theorem. Avoid hard-coding counts that change, such as numbers
of manifests or requirements; link to the generated catalog instead.

## Publishing

`.github/workflows/docs.yml` runs the hook tests, the explorer's model tests and
`build_site.py` on every change to the pages the site includes, and keeps the
result as a workflow artifact for review.

The site is served to the team over the VPN at `http://docs.idai.internal/` by
the `dovetail-docs` and `caddy` folders of the
[infra repository](https://github.com/idai-institute/infra). The server builds
`main` with the same script; source links point at the commit it built.
`DOVETAIL_SITE_URL` sets the site URL for any other host.

## Local proof explorer

The separate interactive audit companion and its checks are described in [EXPLORER.md](EXPLORER.md).
