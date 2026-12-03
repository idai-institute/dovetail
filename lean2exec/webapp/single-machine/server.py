#!/usr/bin/env python3
"""Multi-participant auctions for dovetail-auctions, on one computer. UNVERIFIED PLUMBING.

A host creates an auction and gets one private link per participant. Each
participant opens their link and submits one bid. When every participant has bid
(or abstained), the server runs the `dovetail-auctions` executable once on all the
bids, and every page shows the executable's own output. The host can cancel an
auction while it is open; a cancelled auction has no result.

Nothing here is verified. This server only collects the bids, checks they are in
the range the program documents, and passes them to the executable, which checks
them again and computes the result. Each result page shows the exact command, so
anyone can re-run it on a binary whose hash they checked themselves.

Usage (from lean2exec/):
    python3 webapp/single-machine/server.py [--port 8766] [--binary PATH] [--no-browser]

The server listens on 127.0.0.1 only: nothing is reachable from the network, and
every participant page is opened on this computer. Auctions are kept in memory, for
at most 24 hours. It reuses the request checks of webapp/server.py: it answers only
requests addressed to its own address, refuses changes requested by another web
page, and accepts changes only as application/json.

webapp/lan-cloudflare/server.py runs this same server behind a Cloudflare tunnel,
with the options of `configure` (public address, host key, rate limit).
"""
import argparse
import collections
import importlib.util
import json
import secrets
import subprocess
import sys
import threading
import time
import webbrowser
from http.server import ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('dovetail_webapp', HERE.parent / 'server.py')
webapp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(webapp)

STATIC = {'/': ('host.html', 'text/html; charset=utf-8'),
          '/common.js': ('common.js', 'text/javascript; charset=utf-8'),
          '/host.js': ('host.js', 'text/javascript; charset=utf-8'),
          '/bid.js': ('bid.js', 'text/javascript; charset=utf-8'),
          '/auctions.css': ('auctions.css', 'text/css; charset=utf-8')}
MAX_BODY = 4096
MAX_AUCTIONS = 500
EXPIRY = 24 * 3600
SECURITY_HEADERS = {
    # keep: pages load only their own files, cannot be framed, and never send the
    # private link of the page as a Referer.
    'Content-Security-Policy': "default-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'",
    'Referrer-Policy': 'no-referrer',
    'X-Frame-Options': 'DENY',
}


def seats(option, role, count, top, abstain, noun):
    """`count` participants whose inputs form the program option `option`, in order.
    Ranges as `dovetail-auctions info` documents them; the executable checks again."""
    return [{'option': option, 'label': f'{role} {i}' if count > 1 else role, 'max': top,
             'abstain': abstain, 'noun': noun} for i in range(count)]


GAMES = {
    'sealed': ('sealed', 'Sealed-bid second-price auction (durable server)', {}, seats('bids', 'Bidder', 4, 3, True, 'bid')),
    'vickrey': ('vickrey', 'Vickrey auction', {}, seats('bids', 'Bidder', 4, 3, False, 'bid')),
    'procurement': ('procurement', 'Procurement (reverse auction)', {}, seats('costs', 'Supplier', 3, 4, True, 'cost')),
    'sponsored': ('sponsored', 'Sponsored search (VCG)', {}, seats('values', 'Advertiser', 3, 4, True, 'value per click')),
    'bandwidth': ('bandwidth', 'Bandwidth market', {}, seats('bids', 'Client', 2, 2, True, 'bid')),
    'public-project': ('public-project', 'Public project funding', {}, seats('values', 'Resident', 3, 4, True, 'value')),
    'bilateral': ('bilateral', 'Bilateral trade at price 2', {},
                  seats('buyer', 'Buyer', 1, 4, True, 'value') + seats('seller', 'Seller', 1, 4, True, 'value')),
    'posted-price': ('posted-price', 'Posted-price exchange at price 2', {},
                     seats('value', 'Buyer', 1, 4, False, 'value') + seats('cost', 'Seller', 1, 4, False, 'cost')),
    'cost-sharing-infrastructure': ('cost-sharing', 'Cost sharing: infrastructure preset', {'preset': 'infrastructure'},
                                    seats('bids', 'Participant', 4, 10, True, 'bid')),
    'cost-sharing-subscription': ('cost-sharing', 'Cost sharing: subscription preset', {'preset': 'subscription'},
                                  seats('bids', 'Participant', 3, 10, True, 'bid')),
}

LOCK = threading.Lock()
AUCTIONS = {}
TOKENS = {}


def expire(now):
    """Forgets the auctions older than EXPIRY, with their links. Called with LOCK held."""
    for auction_id in [i for i, a in AUCTIONS.items() if now - a['created'] > EXPIRY]:
        auction = AUCTIONS.pop(auction_id)
        TOKENS.pop(auction['host'], None)
        for seat in auction['seats']:
            TOKENS.pop(seat['token'], None)


def new_auction(game, name):
    if game not in GAMES:
        raise ValueError(f'unknown auction type: {game}')
    mechanism, title, fixed, spec = GAMES[game]
    name = str(name or '').strip()[:100]
    with LOCK:
        now = time.time()
        expire(now)
        if len(AUCTIONS) >= MAX_AUCTIONS:
            raise ValueError('too many auctions: wait for old ones to expire, or restart the server')
        auction_id = secrets.token_hex(4)
        while auction_id in AUCTIONS:
            auction_id = secrets.token_hex(4)
        auction = {'id': auction_id, 'game': game, 'mechanism': mechanism, 'title': title, 'fixed': fixed,
                   'name': name, 'created': now, 'status': 'open', 'result': None,
                   'host': secrets.token_urlsafe(16),
                   'seats': [dict(s, token=secrets.token_urlsafe(16), submitted=False, value=None) for s in spec]}
        AUCTIONS[auction_id] = auction
        TOKENS[auction['host']] = (auction_id, 'host')
        for i, seat in enumerate(auction['seats']):
            TOKENS[seat['token']] = (auction_id, i)
    return auction


def lookup(token, role):
    """The auction and seat for a token; KeyError if the token is not of this role
    or its auction has expired."""
    auction_id, who = TOKENS[token]
    auction = AUCTIONS[auction_id]
    if (who == 'host') != (role == 'host') or time.time() - auction['created'] > EXPIRY:
        raise KeyError(token)
    return auction, who


def parse_value(seat, body):
    if 'value' not in body:
        raise ValueError('missing "value"')
    value = body['value']
    if value is None:
        if not seat['abstain']:
            raise ValueError(f'{seat["label"]} cannot abstain in this mechanism')
        return None
    if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value <= seat['max']:
        raise ValueError(f'the {seat["noun"]} must be a whole number from 0 to {seat["max"]}')
    return value


def settle(program, auction):
    """Runs the executable once on every participant's input. Called with the
    auction in status 'running', outside the lock."""
    options = dict(auction['fixed'])
    for option in dict.fromkeys(s['option'] for s in auction['seats']):
        options[option] = ','.join('-' if s['value'] is None else str(s['value'])
                                   for s in auction['seats'] if s['option'] == option)
    request = {'mechanism': auction['mechanism'], 'mode': 'offline', 'name': auction['name'], 'options': options}
    try:
        result = program.run(request)
    except subprocess.TimeoutExpired:
        result = {'status': None, 'error': f'the program did not finish within {webapp.TIMEOUT} s'}
    except (OSError, ValueError) as e:
        # keep: any failure must end the auction; otherwise it stays 'running' and no page ever gets a result.
        result = {'status': None, 'error': f'the program could not be run: {e}'}
    with LOCK:
        auction['result'] = result
        auction['status'] = 'closed' if result.get('status') == 0 else 'failed'


def view(auction, who):
    """What a page may see. Inputs stay hidden until the auction has ended."""
    ended = auction['status'] in ('closed', 'failed')
    out = {'id': auction['id'], 'game': auction['game'], 'mechanism': auction['mechanism'],
           'title': auction['title'], 'name': auction['name'], 'status': auction['status'],
           'submitted': sum(s['submitted'] for s in auction['seats']), 'total': len(auction['seats']),
           'expires': auction['created'] + EXPIRY,
           'seats': [{'label': s['label'], 'submitted': s['submitted'],
                      **({'value': s['value']} if ended else {}),
                      **({'link': '/bid/' + s['token']} if who == 'host' else {})} for s in auction['seats']]}
    if who != 'host':
        seat = auction['seats'][who]
        out['you'] = {k: seat[k] for k in ('label', 'max', 'abstain', 'noun', 'submitted', 'value')}
    if ended:
        out['result'] = auction['result']
    return out


class RateLimit:
    """At most `limit` requests per client in any 60-second window."""

    def __init__(self, limit):
        self.limit = limit
        self.seen = collections.defaultdict(collections.deque)
        self.lock = threading.Lock()

    def allow(self, client):
        now = time.monotonic()
        with self.lock:
            q = self.seen[client]
            while q and now - q[0] > 60:
                q.popleft()
            if len(q) >= self.limit:
                return False
            q.append(now)
            if len(self.seen) > 10000:
                for c in [c for c, d in self.seen.items() if not d or now - d[-1] > 60]:
                    del self.seen[c]
            return True


class Handler(webapp.Handler):
    """The auction pages and API. `configure` sets the mode; the defaults are the
    single-computer demo:
    - `public_host`, e.g. 'abc.trycloudflare.com', is also accepted as Host, and with
      https:// as Origin;
    - `host_key`, if set, is needed to create an auction;
    - `rate_limit` is a RateLimit, or None;
    - `client_header`, if set, is the request header in which the tunnel names the
      real client. Trust it only when every request comes through that tunnel.
    """
    program = None
    meta = None
    info_cache = {}
    public_host = None
    host_key = None
    rate_limit = None
    client_header = None
    where = 'local'

    def log_message(self, fmt, *args):
        sys.stderr.write('auctions: ' + fmt % args + '\n')

    def own_hosts(self):
        return super().own_hosts() | ({self.public_host} if self.public_host else set())

    def own_origins(self):
        port = self.server.server_port
        return ({f'http://127.0.0.1:{port}', f'http://localhost:{port}'}
                | ({f'https://{self.public_host}'} if self.public_host else set()))

    def end_headers(self):
        for k, v in SECURITY_HEADERS.items():
            self.send_header(k, v)
        super().end_headers()

    def client(self):
        """The client's address. Behind a tunnel every connection comes from
        127.0.0.1, and the tunnel names the real client in `client_header`."""
        named = self.headers.get(self.client_header) if self.client_header else None
        return named or self.client_address[0]

    def refused(self):
        """Refuses foreign Hosts and clients over the rate limit; True if refused."""
        if self.foreign_host():
            return True
        if self.rate_limit and not self.rate_limit.allow(self.client()):
            self.send_json(429, {'error': 'too many requests: wait a minute'})
            return True
        return False

    def info(self, mechanism):
        if mechanism not in self.info_cache:
            self.info_cache[mechanism] = self.program.info(mechanism)['text']
        return self.info_cache[mechanism]

    def page(self, name):
        self.send(200, (HERE / 'static' / name).read_bytes(), 'text/html; charset=utf-8')

    def do_GET(self):
        if self.refused():
            return
        path = urlparse(self.path).path
        parts = path.strip('/').split('/')
        try:
            if path in STATIC:
                name, content_type = STATIC[path]
                self.send(200, (HERE / 'static' / name).read_bytes(), content_type)
            elif path == '/style.css':
                self.send(200, (HERE.parent / 'static/style.css').read_bytes(), 'text/css; charset=utf-8')
            elif path == '/theme.js':
                self.send(200, (HERE.parent / 'static/theme.js').read_bytes(), 'text/javascript; charset=utf-8')
            elif len(parts) == 2 and parts[0] == 'host':
                self.page('host.html')
            elif len(parts) == 2 and parts[0] == 'bid':
                self.page('bid.html')
            elif path == '/api/meta':
                self.send_json(200, dict(self.meta, where=self.where, host_key_required=self.host_key is not None))
            elif len(parts) == 3 and parts[:2] == ['api', 'host']:
                with LOCK:
                    auction, who = lookup(parts[2], 'host')
                    out = view(auction, who)
                self.send_json(200, out)
            elif len(parts) == 3 and parts[:2] == ['api', 'bid']:
                with LOCK:
                    auction, who = lookup(parts[2], 'bid')
                    out = view(auction, who)
                out['rules'] = self.info(auction['mechanism'])
                self.send_json(200, out)
            else:
                self.send(404, 'not found', 'text/plain')
        except KeyError:
            self.send_json(404, {'error': 'unknown link'})

    def body(self):
        """The JSON body of a change, or None after sending a refusal."""
        origin = self.headers.get('Origin')
        if origin is not None and origin not in self.own_origins():
            self.send_json(403, {'error': 'request refused: sent by another web page'})
            return None
        if self.headers.get('Content-Type', '').split(';')[0].strip().lower() != 'application/json':
            self.send_json(415, {'error': 'request refused: the body must be application/json'})
            return None
        length = self.body_length(MAX_BODY)
        if length is None:
            return None
        try:
            body = json.loads(self.rfile.read(length) or b'{}')
        except json.JSONDecodeError:
            body = None
        if not isinstance(body, dict):
            self.send_json(400, {'error': 'the body must be a JSON object'})
            return None
        return body

    def do_POST(self):
        if self.refused():
            return
        parts = urlparse(self.path).path.strip('/').split('/')
        body = self.body()
        if body is None:
            return
        try:
            if parts == ['api', 'auctions']:
                if self.host_key is not None and not secrets.compare_digest(str(body.get('key', '')), self.host_key):
                    return self.send_json(403, {'error': 'only the host can create auctions: '
                                                         'open the host link printed when the server started'})
                auction = new_auction(body.get('game'), body.get('name'))
                self.send_json(200, {'id': auction['id'], 'host': '/host/' + auction['host']})
            elif len(parts) == 4 and parts[:2] == ['api', 'host'] and parts[3] == 'cancel':
                with LOCK:
                    auction, who = lookup(parts[2], 'host')
                    if auction['status'] != 'open':
                        return self.send_json(409, {'error': f'the auction is {auction["status"]}, not open'})
                    auction['status'] = 'cancelled'
                    out = view(auction, who)
                self.send_json(200, out)
            elif len(parts) == 3 and parts[:2] == ['api', 'bid']:
                with LOCK:
                    auction, who = lookup(parts[2], 'bid')
                    seat = auction['seats'][who]
                    if auction['status'] != 'open':
                        return self.send_json(409, {'error': f'the auction is {auction["status"]}: no more bids'})
                    if seat['submitted']:
                        return self.send_json(409, {'error': 'you have already submitted; it is final'})
                    seat['value'] = parse_value(seat, body)
                    seat['submitted'] = True
                    complete = all(s['submitted'] for s in auction['seats'])
                    if complete:
                        auction['status'] = 'running'
                if complete:
                    settle(self.program, auction)
                with LOCK:
                    out = view(auction, who)
                self.send_json(200, out)
            else:
                self.send(404, 'not found', 'text/plain')
        except KeyError:
            self.send_json(404, {'error': 'unknown link'})
        except ValueError as e:
            self.send_json(400, {'error': str(e)})


def configure(binary, where='local', host_key=None, rate_limit=None, client_header=None):
    """Loads the executable and sets the server's mode. Exits if the executable is
    missing or does not offer every mechanism used here."""
    program = webapp.Program(binary)
    missing = {g[0] for g in GAMES.values()} - program.keys
    if missing:
        sys.exit(f'the executable does not offer: {", ".join(sorted(missing))}')
    Handler.program = program
    Handler.meta = {'version': program.call(['--version']).stdout.strip(), 'sha256': program.sha256,
                    'binary': str(program.binary),
                    'games': [{'key': k, 'mechanism': g[0], 'title': g[1], 'seats': [s['label'] for s in g[3]]}
                              for k, g in GAMES.items()]}
    for mechanism in {g[0] for g in GAMES.values()}:
        Handler.info_cache[mechanism] = program.info(mechanism)['text']
    Handler.where = where
    Handler.host_key = host_key
    Handler.rate_limit = RateLimit(rate_limit) if rate_limit else None
    Handler.client_header = client_header or None
    return program


def serve(port):
    """A server on 127.0.0.1 only, running in a background thread."""
    server = ThreadingHTTPServer(('127.0.0.1', port), Handler)
    server.daemon_threads = True
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--port', type=int, default=8766)
    parser.add_argument('--binary', default=str(webapp.DEFAULT_BINARY))
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()
    program = configure(args.binary)
    server = serve(args.port)
    url = f'http://127.0.0.1:{server.server_port}/'
    print(f'dovetail-auctions multi-participant demo, on this computer only (UNVERIFIED plumbing) at {url}')
    print(f'executable: {program.binary}\nsha256:     {program.sha256}')
    print('Press Ctrl+C to stop (all auctions are lost).', flush=True)
    if not args.no_browser:
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        threading.Event().wait()
    except KeyboardInterrupt:
        pass


if __name__ == '__main__':
    main()
