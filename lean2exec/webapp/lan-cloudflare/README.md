# Multi-participant auctions online, through Cloudflare

> **⚠ UNVERIFIED PLUMBING.** Nothing in this folder is verified. The server only
> collects bids and passes them to the `dovetail-auctions` executable, which computes
> every result. The guarantees apply only to what the **executable** computes.

This is the server of `webapp/single-machine/`, unchanged, made reachable from any
device, on any network, through a free Cloudflare **quick tunnel**.

The auctions work exactly as in the single-machine demo:
- the host creates an auction and gets one private link per participant;
- each participant submits one bid on their own page;
- when everyone has bid, the executable runs once, and every page shows its output
  and the command to re-run it.

See `webapp/single-machine/README.md` for the auction types and the pages.

## How the connection works

```
participant's phone or laptop ──HTTPS──▶ Cloudflare ◀──outgoing connection── cloudflared ──▶ server (127.0.0.1)
                                                                              └──────── this computer ────────┘
```

- **The server listens on `127.0.0.1` only.** No port is opened on this computer and
  no firewall change is needed.
- **`cloudflared` makes an outgoing connection** to Cloudflare and gets a random public
  address, `https://<random words>.trycloudflare.com`. Cloudflare forwards each
  request through that connection.
- **No Cloudflare account** is needed, and it's free.
- **Everything is encrypted** between each device and Cloudflare, and between
  Cloudflare and this computer.

## Running it

1. **Install `cloudflared` once.** See [Dependency: cloudflared](#dependency-cloudflared)
   below.
2. **Build the executable** (`lake build` in `lean2exec/`).
3. **From `lean2exec/`, start the server:**

   ```sh
   python3 webapp/lan-cloudflare/server.py
   ```

   It starts the tunnel and prints:
   - the public address;
   - the **host link**, `https://….trycloudflare.com/?key=…`. Keep it private: it is
     what lets you create auctions. It also opens in your browser.
4. **Create an auction** on the host page. Copy each participant's link and send it by
   chat or email. They open it on their own device.
5. **Stop with Ctrl+C.** The tunnel closes, the address stops working, and all auctions
   are lost. The next run gets a new address and a new host key.

A new quick tunnel can take up to a minute to become reachable.

Options:
- `--port N`: the local port, default 8767.
- `--binary PATH`: use another executable, for example a downloaded, hash-checked
  release.
- `--no-browser`: don't open the host link in the browser.
- `--public-url https://NAME`: use a tunnel you run yourself, for example a named
  Cloudflare tunnel on your own domain, instead of starting a quick one.
- `--client-header NAME`: the header in which the tunnel names the real client, used
  for the rate limit. The default, `CF-Connecting-IP`, is right for any Cloudflare
  tunnel: Cloudflare sets it itself. If your `--public-url` tunnel is not Cloudflare's,
  a client could send that header and pick its own rate-limit identity, so name the
  header your tunnel sets, or pass `--client-header ''`: all clients then share one
  limit.

The laptop must stay on and awake while an auction runs.

## Dependency: cloudflared

This is the only dependency beyond Python 3.9 or later (standard library only) and the
built executable. `cloudflared` is Cloudflare's tunnel client, a single program with no
account or configuration needed for quick tunnels.

**Arch Linux:** it's in the official `extra` repository.

```sh
sudo pacman -S cloudflared
```

**Ubuntu and Debian:** from Cloudflare's apt repository, which also gives updates:

```sh
sudo mkdir -p --mode=0755 /usr/share/keyrings
curl -fsSL https://pkg.cloudflare.com/cloudflare-main.gpg | sudo tee /usr/share/keyrings/cloudflare-main.gpg >/dev/null
echo 'deb [signed-by=/usr/share/keyrings/cloudflare-main.gpg] https://pkg.cloudflare.com/cloudflared any main' \
  | sudo tee /etc/apt/sources.list.d/cloudflared.list
sudo apt-get update && sudo apt-get install cloudflared
```

Or install the package from Cloudflare's GitHub releases once, without updates. The
file name picks `amd64` (x86-64) or `arm64` (AArch64) for this machine:

```sh
curl -fL -o cloudflared.deb \
  "https://github.com/cloudflare/cloudflared/releases/latest/download/cloudflared-linux-$(dpkg --print-architecture).deb"
sudo dpkg -i cloudflared.deb
```

**Other systems:**
https://developers.cloudflare.com/cloudflare-one/connections/connect-networks/downloads/

**Check:** `cloudflared --version` prints its version. If `cloudflared` is missing,
`server.py` stops at startup and prints these instructions in short.

If `~/.cloudflared/config.yaml` (or `config.yml`) exists, from an earlier named-tunnel
setup, quick tunnels may not start. Move it aside while using this server.

## What is added for online use

The single-machine demo assumes that only you can reach the server. Online, anyone who
finds the address can, so the server also:
- **requires the host key** to create auctions. Participants can only see and use
  their own links. Each link is a random 128-bit token, and the host key is 192 bits.
- **limits each client** to 240 requests a minute, identified by Cloudflare's
  `CF-Connecting-IP` header (see `--client-header` for other tunnels). An open page
  polls 40 times a minute.
- **forgets auctions** 24 hours after their creation, along with their links.
- **accepts only its public address** as Host, and only its `https://` address as
  Origin. It refuses changes requested by any other web page.
- **sets strict security headers:** a Content-Security-Policy that allows only its own
  files, no framing, and no Referer, so private links don't leak.

## What you are trusting

- **Cloudflare.** HTTPS ends at Cloudflare, so Cloudflare can see every request: the
  links, the bids and the results. Quick tunnels are meant for testing and demos, with
  no uptime guarantee. For anything beyond a demo, use a named tunnel on your own
  domain (`--public-url`), or a server you run.
- **This server.** It is unverified, like the pages. A modified server could show other
  inputs, run a different binary, or rewrite the output. Each result page shows the
  exact command: anyone can run it on a `dovetail-auctions` whose hash they checked (see
  `lean2exec/README.md`), and must get the same result. This catches a wrong result for
  the inputs shown. It doesn't catch a server that shows inputs other than those
  submitted, although each participant can check their own.
- **Whoever holds a link.** Anyone with a participant's link can bid as them, and
  anyone with the host link can create auctions. Send links only to their owners.
- **Bids become public** to all participants after the auction ends, so anyone can
  re-run the result.

## Tests

`tests/test_webapp_cloudflare.py` uses no network. A stand-in for `cloudflared` prints
a quick-tunnel address the way `cloudflared` does, and the test sends requests with
the headers Cloudflare forwards. It checks:
- the tunnel is started for the local server, and stopped with it;
- missing or failing `cloudflared`, and a bad `--public-url`, give clear errors;
- only the host key creates auctions, and participants bid with their own links;
- foreign Hosts and Origins are refused;
- the rate limit works per client;
- auctions expire;
- every response has the security headers.

The auction logic itself is tested by `tests/test_webapp_single_machine.py`. Both
tests are part of `tests/run_tests.sh`.
