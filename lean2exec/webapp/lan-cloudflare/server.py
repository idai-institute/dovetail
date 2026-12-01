#!/usr/bin/env python3
"""Multi-participant auctions online, through a Cloudflare quick tunnel. UNVERIFIED PLUMBING.

This is the server of webapp/single-machine/, unchanged, made reachable from any
device through a free Cloudflare quick tunnel (no Cloudflare account needed):
- The server listens on 127.0.0.1 only. No port is opened on this computer.
- `cloudflared` connects out to Cloudflare and gets a random public HTTPS address,
  https://<random words>.trycloudflare.com. Cloudflare forwards each request to the
  local server through that connection.
- Participants open their private links on their own devices, on any network. The
  traffic is encrypted between each device and Cloudflare, and between Cloudflare
  and this computer. Cloudflare itself sees it decrypted.

Online, the server also:
- gives the host a secret host link: only it can create auctions;
- limits each client (by Cloudflare's CF-Connecting-IP, or --client-header) to RATE
  requests a minute;
- forgets auctions 24 hours after their creation.

The executable computes every result, as in the single-machine demo. Each result
page shows the exact command, so anyone can re-run it on a binary whose hash they
checked themselves.

Usage (from lean2exec/; needs cloudflared: see README.md, "Dependency: cloudflared"):
    python3 webapp/lan-cloudflare/server.py [--port 8767] [--binary PATH] [--no-browser]
    python3 webapp/lan-cloudflare/server.py --public-url https://NAME.example   # a tunnel you run yourself

Stop it with Ctrl+C: the tunnel closes, the public address stops working, and all
auctions are lost. The next run gets a new random address.
"""
import argparse
import importlib.util
import re
import secrets
import shutil
import signal
import subprocess
import sys
import threading
import webbrowser
from pathlib import Path
from urllib.parse import urlparse

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('dovetail_auctions_server', HERE.parent / 'single-machine/server.py')
auctions = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(auctions)

# keep: requests per client per minute; an open page polls 40 times a minute.
RATE = 240
TUNNEL_TIMEOUT = 60
QUICK_URL = re.compile(r'https://[a-z0-9-]+\.trycloudflare\.com')


def start_tunnel(port, cloudflared):
    """Starts a quick tunnel to 127.0.0.1:port and returns (process, public URL)."""
    proc = subprocess.Popen([cloudflared, 'tunnel', '--no-autoupdate', '--url', f'http://127.0.0.1:{port}'],
                            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    found = threading.Event()
    url = []
    log = []

    def read():
        # keep: read to the end, so cloudflared never blocks on a full pipe.
        for line in proc.stderr:
            if not found.is_set():
                log.append(line)
                m = QUICK_URL.search(line)
                if m:
                    url.append(m.group(0))
                    found.set()
        found.set()

    threading.Thread(target=read, daemon=True).start()
    found.wait(TUNNEL_TIMEOUT)
    if not url:
        proc.terminate()
        sys.exit('cloudflared did not report a public address. Its output:\n' + ''.join(log[-30:]))
    return proc, url[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--port', type=int, default=8767, help='local port (127.0.0.1 only)')
    parser.add_argument('--binary', default=str(auctions.webapp.DEFAULT_BINARY))
    parser.add_argument('--public-url', help='use a tunnel you run yourself, instead of starting a quick tunnel')
    parser.add_argument('--cloudflared', default='cloudflared', help='the cloudflared program')
    parser.add_argument('--client-header', default='CF-Connecting-IP', metavar='NAME',
                        help='the header in which the tunnel names the real client, for the rate limit. Cloudflare '
                             'sets CF-Connecting-IP itself. For a --public-url tunnel that is not Cloudflare\'s, name '
                             'the header it sets, or pass an empty value: all clients then share one limit')
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()

    tunnel = None
    if args.public_url is None:
        cloudflared = shutil.which(args.cloudflared)
        if cloudflared is None:
            sys.exit('cloudflared is not installed. Install it, then run this again:\n'
                     '  Arch Linux:      sudo pacman -S cloudflared\n'
                     '  Ubuntu, Debian:  curl -fL -o cloudflared.deb "https://github.com/cloudflare/cloudflared/'
                     'releases/latest/download/cloudflared-linux-$(dpkg --print-architecture).deb"'
                     ' && sudo dpkg -i cloudflared.deb\n'
                     '                   (or Cloudflare\'s apt repository, for updates: see webapp/lan-cloudflare/README.md)\n'
                     '  Other systems:   https://developers.cloudflare.com/cloudflare-one/connections/connect-networks/downloads/')
    public = urlparse(args.public_url or 'https://pending.invalid')
    if public.scheme != 'https' or not public.hostname or public.path not in ('', '/'):
        sys.exit('--public-url must be an https:// address with no path, e.g. https://auctions.example.org')

    host_key = secrets.token_urlsafe(24)
    program = auctions.configure(args.binary, where='online', host_key=host_key, rate_limit=RATE,
                                 client_header=args.client_header)
    server = auctions.serve(args.port)
    port = server.server_port
    if args.public_url is None:
        print('starting the Cloudflare quick tunnel…', flush=True)
        tunnel, url = start_tunnel(port, cloudflared)
        public = urlparse(url)
    auctions.Handler.public_host = public.netloc
    base = f'https://{public.netloc}'

    print('\ndovetail-auctions online auctions (UNVERIFIED plumbing)')
    print(f'executable:   {program.binary}\nsha256:       {program.sha256}')
    print(f'local server: http://127.0.0.1:{port}/ (this computer only)')
    print(f'public:       {base}/  (through Cloudflare; anyone with a link can reach it)')
    print(f'\nHOST LINK (keep it private; it lets you create auctions):\n  {base}/?key={host_key}\n')
    print('Participants need only the private links you send them. A new quick tunnel can take')
    print('up to a minute to become reachable. Press Ctrl+C to stop: the address stops working')
    print('and all auctions are lost.', flush=True)
    if not args.no_browser:
        threading.Timer(1.0, lambda: webbrowser.open(f'{base}/?key={host_key}')).start()

    stop = threading.Event()
    signal.signal(signal.SIGTERM, lambda *_: stop.set())
    try:
        while not stop.is_set():
            if tunnel is not None and tunnel.poll() is not None:
                print('cloudflared stopped: the public address no longer works.', file=sys.stderr)
                sys.exit(1)
            stop.wait(1)
    except KeyboardInterrupt:
        pass
    finally:
        if tunnel is not None and tunnel.poll() is None:
            tunnel.terminate()
            try:
                tunnel.wait(10)
            except subprocess.TimeoutExpired:
                tunnel.kill()
        server.shutdown()


if __name__ == '__main__':
    main()
