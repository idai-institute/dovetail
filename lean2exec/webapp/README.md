# Web interface for dovetail-auctions

> **⚠ UNVERIFIED PLUMBING.** Nothing in this folder is verified. The web page
> (`static/`) and the Python server (`server.py`) only pass your inputs to the
> `dovetail-auctions` executable and display what it prints. They do not compute,
> change or check any result, and they are not proved. They could display
> something wrongly, so the executable's own text output is shown next to every
> result for comparison. The guarantees apply only to the results the
> **executable** computes; see `docs/USER_GUIDE.md` and `dovetail-auctions guarantees`.

## Running it

Build the executable first (`lake build` in `lean2exec/`). Then, from `lean2exec/`:

```sh
python3 webapp/server.py            # opens http://127.0.0.1:8765/ in your browser
python3 webapp/server.py --port 9000 --no-browser
python3 webapp/server.py --binary /path/to/dovetail-auctions   # e.g. a downloaded, hash-checked release
```

Stop it with Ctrl+C. Requirements: Python 3.9 or later (standard library only) and
a browser.

## What it does

- Shows the ten mechanisms. The rules and the input reference are printed by the
  executable (`dovetail-auctions info`).
- Builds a form for each mechanism, with one box per participant, an abstain
  option where the mechanism allows it, and an "inputs as JSON" panel (the same
  format as `--input FILE`) for the sealed round-by-round form, custom
  combinatorial auctions and custom cost sharing.
- Runs `dovetail-auctions run <mechanism> ... --json`, renders the result as a
  table, and shows:
  - the run-time consistency check;
  - the proved guarantees and limits, with theorem names;
  - the command line it ran;
  - the executable's own text output and its JSON.
- Shows in the header the executable's version and the SHA-256 of the file. The
  server computes that hash; compare it with the published hash yourself if it
  matters.

## How it is built (and why it is safe to run locally)

- **`server.py`**:
  - It listens on `127.0.0.1` only, and uses only the Python standard library.
  - It runs the executable with an argument list, never through a shell, with a
    120 s timeout.
  - It accepts only the mechanism names the executable lists and the option names
    it documents, so other options (such as `--input` pointing at an arbitrary
    file) cannot be passed.
  - JSON inputs are written to a temporary file that is deleted after the run.
- **`static/`** (`index.html`, `app.js`, `style.css`): no external resources and
  no frameworks. It never inserts HTML from the executable's output; it uses text
  nodes only.
- **The executable is the only validator.** The page does not range-check inputs,
  so every error message you see comes from the executable.

`tests/test_webapp.py` starts the server and checks its API: the static files,
running mechanisms, rejected inputs, and refused options.
