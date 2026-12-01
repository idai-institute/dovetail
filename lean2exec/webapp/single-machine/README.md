# Multi-participant auctions on one computer: a demo

> **⚠ UNVERIFIED PLUMBING.** Nothing in this folder is verified. The server
> (`server.py`) and the pages (`static/`) only collect bids and pass them to the
> `dovetail-auctions` executable, which computes every result. The guarantees apply
> only to what the **executable** computes.

This is a separate web app from `webapp/`, with its own server and port. It shows how
an auction with several participants works: each participant bids from their own
page, and the verified executable decides the outcome. Everything runs on one
computer, which is why the folder is called `single-machine`.

To let people join from their own devices, anywhere, run the same server online
with `webapp/lan-cloudflare/` (see its README).

## How it works

1. **The host creates an auction** on the start page: an auction type and an optional
   label. The host page then lists one private link per participant.
2. **Each participant opens their link** and submits one input: a bid, a value or a
   cost, in the range the program allows. They can also abstain, where the mechanism
   allows it.
   - The input is final: it cannot be changed.
   - Nobody else sees it while the auction is open. The host and the other
     participants only see who has submitted.
3. **When everyone has submitted,** the server runs the executable once on all the
   inputs. Every page then shows:
   - all the inputs;
   - the executable's own output, including the result and the proved guarantees;
   - the exact command it ran.
4. **The host can cancel an open auction.** A cancelled auction has no result and
   accepts no more bids.

There is no deadline: an auction waits until everyone has submitted, or until the host
cancels it.

**Auction types:**

| Type | Participants | Input |
| --- | --- | --- |
| sealed-bid second-price auction | 4 bidders | 0–3 or abstain |
| Vickrey | 4 bidders | 0–3 |
| procurement | 3 suppliers | cost 0–4 or abstain |
| sponsored search | 3 advertisers | value 0–4 or abstain |
| bandwidth | 2 clients | 0–2 or abstain |
| public project | 3 residents | value 0–4 or abstain |
| bilateral trade | buyer and seller | value 0–4 or abstain |
| posted price | buyer and seller | value or cost 0–4 |
| cost sharing, `infrastructure` preset | 4 participants | 0–10 or abstain |
| cost sharing, `subscription` preset | 3 participants | 0–10 or abstain |

Combinatorial auctions are not offered, because their bids are bundles, not single
numbers.

## Running the demo

Build the executable first (`lake build` in `lean2exec/`). Then, from `lean2exec/`:

```sh
python3 webapp/single-machine/server.py            # opens http://127.0.0.1:8766/ in your browser
python3 webapp/single-machine/server.py --port 9000 --no-browser
python3 webapp/single-machine/server.py --binary /path/to/dovetail-auctions
```

Stop it with Ctrl+C. Python 3.9 or later is needed, with the standard library only.

**Everything runs on this computer.** The server listens on `127.0.0.1` only, so
nothing is reachable from the network and no port is opened. To play the demo:
1. Create an auction.
2. Open each participant's link in its own browser window. A private window works
   too.
3. Bid in each window, and watch the host page update.

To let colleagues join from their own devices, use `webapp/lan-cloudflare/`.

## What can be forged, and how to check

Everything passes through this server, and nothing here is verified. A modified server
could:
- show different inputs;
- run a different binary;
- rewrite the output.

The defence is the command shown with each result. Anyone can run it on a
`dovetail-auctions` whose hash they checked themselves (see `lean2exec/README.md`), and
it must print the same result. This catches a server that lies about the outcome for
the inputs it shows. It does not catch a server that shows inputs other than those
submitted. Each participant can only check that their own input is listed correctly.

## Security limits of the demo

- **Memory only.** The auctions are lost when the server stops, and are forgotten 24
  hours after their creation.
- **Links are the only identity.** Each link is a random 128-bit token: whoever has a
  link can bid as that participant, or act as the host.
- **The host's list of auctions** is kept in the host's browser (local storage), not on
  the server.
- **Request checks.** The server answers only requests addressed to its own address,
  refuses changes requested by another web page, and accepts changes only as JSON.
  These are the same checks as `webapp/server.py`. Every page also sets a strict
  Content-Security-Policy, refuses framing, and never sends its private link as a
  Referer.
- **Input ranges** are checked by the server against the ranges the program documents.
  The executable checks every input again.
- **Results become public.** All inputs are shown to every participant after the
  auction ends, so anyone can re-run the result.

**Online use.** `webapp/lan-cloudflare/` adds what a public server needs:
- a host key: only the host can create auctions;
- a rate limit per client;
- HTTPS, through the Cloudflare tunnel.

## Tests

`tests/test_webapp_single_machine.py` starts the server and checks that:
- an auction collects one input per link and runs the executable only when all are in;
- its output equals a direct run of the executable;
- inputs stay hidden until the end;
- bids are final, and wrong, late or cancelled bids are refused;
- every auction type accepts the top of its range and abstaining where allowed;
- requests from other web pages are refused.

It is part of `tests/run_tests.sh`.
