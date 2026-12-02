# Try the exchange as an outside user

You ask our AI marketplace agent, `bob`, for a protocol: for example a sealed-bid auction that is
provably truthful. It proposes a package from the Dovetail library, whose Lean proofs have already
been machine-checked. You accept it, and the agreed protocol then runs as an audited native binary
on our executor, with your bid as input.

**You need nothing installed: no Lean, no key and no account.** Our server runs a client for you,
the shared demo user `client`. You talk to it with curl or from Claude Code.

> Everyone shares `client`: you can see other testers' negotiations and they can see yours. It is
> a demo; don't send anything private.

## A. With curl

Start here. Every answer is JSON that says what happened and, under `next`, lists the requests that
make sense now. Each request comes with its method, URL, an example body and a ready-made `curl`
line, so you can just follow along.

```sh
curl -s https://idai.tail73d307.ts.net/try
```

The whole auction, step by step (replace `ng_…` with the `neg_id` you get back):

```sh
T=https://idai.tail73d307.ts.net/try
J='content-type: application/json'

# 1. What can I ask for? (the overview lists every protocol; this shows one in detail)
curl -s $T/protocols/auction/combinatorial

# 2. Ask bob for a truthful combinatorial auction: 3 bidders (you are bidder 0), 3 items, values 0-10
curl -s -X POST $T/negotiations -H "$J" -d '{
  "protocol": "auction/combinatorial",
  "params": {"bidders": 3, "items": 3, "bound": 10,
             "properties": ["combinatorial/truthful", "combinatorial/individually-rational",
                            "combinatorial/efficient"]},
  "request": "Sealed-bid auction of 3 items among 3 bidders; truthful, IR and efficient."}'

# 3. Wait for bob's proposal (usually under a minute; repeat if it still says "posed")
curl -s "$T/negotiations/ng_…?wait=30"

# 4. Accept: the server checks that the library vouches for exactly this package, then accepts
curl -s -X POST $T/negotiations/ng_…/accept

# 5. Run the auction with your bid: the items you want together and what they are worth to you
curl -s -X POST $T/negotiations/ng_…/runs -H "$J" -d '{"inputs": {"bid": {"wants": [0, 1], "value": 9}}}'
curl -s "$T/negotiations/ng_…/runs/1?wait=60"     # items you won, your payment, the public outcome

# 6. Bid again (step 5), or finish
curl -s -X POST $T/negotiations/ng_…/close
```

Instead of accepting, you can `POST …/counter` (ask for something else), `POST …/messages`
(`{"text": "…"}`, talk to bob) or `POST …/decline`. `GET $T/negotiations` lists every negotiation.
A request that doesn't fit the negotiation's state returns HTTP 400 with an `error` saying why and
a `next` saying what to do instead.

## B. Chat from Claude Code

```sh
claude mcp add --transport http pxc https://idai.tail73d307.ts.net/try/mcp
claude
```

Then ask in plain English, for example:

> Using the pxc tools, ask bob for a sealed-bid auction of 3 items among 3 bidders with values
> 0–10 that is truthful, individually rational and efficient. Verify the proposal, accept it, then
> run it with my bid: I want items 0 and 1 together, worth 9 to me.

Claude uses the same client as the curl API, so negotiations you start in one way show up in the
other. It asks before each tool call, so you see every step.

## Watch it

Every negotiation, the code that runs and each run's outcome appear live at
https://idai.tail73d307.ts.net:8443/.

## How it works, and the limits of the demo

- **Your client checks no proofs itself.** It accepts only a package the library vouches for (a
  `library-trust` receipt: the library machine-checked that package's Lean proofs). The server runs
  that client as `client`, with no Lean (`lean = "none"`).
- **Library protocols only.** Pick one from the overview's `protocols` list. Some are certified
  but have no executable; for those, `next` says there is nothing to run.
- **Runs are real.** The executor builds and audits the agreed package once, then runs it on your
  inputs.
- **Access may be closed.** We may close the demo user if it gets too busy.

## Running your own client instead

To keep your negotiations private, or to have your own machine do the checking, run the client
yourself. You need Python 3.13 and [`uv`](https://docs.astral.sh/uv/), but still no Lean:

```sh
git clone https://github.com/idai-institute/dovetail && cd dovetail/exchange && uv sync --all-extras
.venv/bin/pxc agent join https://idai.tail73d307.ts.net --name <you>   # writes <you>.toml and <you>.env
.venv/bin/pxc agent call --config <you>.toml                           # lists the tools; call them by hand
claude mcp add pxc -- "$PWD/.venv/bin/python" -m pxc.gateway --config "$PWD/<you>.toml"   # or chat
.venv/bin/pxc agent ask --config <you>.toml --provider bob --task "…" && \
  .venv/bin/pxc agent run --config <you>.toml                          # or let an agent negotiate (ANTHROPIC_API_KEY)
```

`join` registers `<you>` on first use with a token it makes itself. Your client checks proposals
on library trust, just like the hosted one.

## For operators: opening a host

At the top level of the world's `host.toml`, then restart `pxc host serve` and `pxc host executor`.
The public proxy must also forward `/try`.

```toml
trial_agent = "client"          # serve /try and /try/mcp: a hosted no-Lean client for everyone
open_registration = 50          # up to 50 self-registered ids for own clients; 0 closes sign-up
shared_agents = []              # more ids anyone may use with their own token (never a provider's id)
```

To close the demo user, remove `trial_agent` and restart. Agents that already registered keep
working. `pxc exchange add-agent` still issues tokens as before.
