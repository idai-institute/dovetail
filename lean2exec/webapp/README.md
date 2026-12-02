# Web interface for dovetail-auctions

> **⚠ UNVERIFIED PLUMBING.** Nothing in this folder is verified. The web page
> (`static/`) and the Python server (`server.py`) only pass your inputs to the
> `dovetail-auctions` executable and display what it prints. They do not compute,
> change or check any result, and they are not proved. They could display
> something wrongly, so the executable's own text output is shown next to every
> result for comparison. The guarantees apply only to the results the
> **executable** computes; see `docs/USER_GUIDE.md` and `dovetail-auctions guarantees`.

For auctions with several participants, each bidding from their own page, see
[`single-machine/`](single-machine/README.md), on one computer, and
[`lan-cloudflare/`](lan-cloudflare/README.md), online from any device.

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
  server computes that hash, so a modified server could show any hash: run
  `sha256sum` on the file yourself if it matters.

## How it is built, and its security limits

- **`server.py`**:
  - It listens on `127.0.0.1` only, and uses only the Python standard library.
  - Other web pages open in your browser cannot use it:
    - it answers only requests addressed to `127.0.0.1:PORT` or `localhost:PORT`
      (the `Host` header), which blocks DNS-rebinding pages;
    - it refuses runs whose `Origin` is another site;
    - it accepts runs only as `application/json`, which a cross-site page cannot
      send without the browser's CORS check, and the server allows no other site.
  - Any program running on your computer as any user can still reach it, like
    any local port. It runs only the executable, on inputs, with no other effect.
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

## What can be forged

Everything you see passes through `server.py` and the page, and neither is
verified. A modified server could run a different binary (`--binary`), change the
arguments or rewrite the output, and the header hash and the "executable's own
output" panel come through the same server. The panel protects against rendering
mistakes, not against a modified server or page. To check a result independently,
copy the command line shown with it (`dovetail-auctions run ...`) and run it in a
terminal against a binary whose hash you checked yourself.

## Tests

`tests/test_webapp.py` starts the server and checks its API: the static files,
running mechanisms, rejected inputs, refused options, and refused cross-site
requests (foreign Host, foreign Origin, non-JSON bodies).
