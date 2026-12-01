#!/usr/bin/env python3
"""Multi-participant auctions for dovetail-auctions: a demo. UNVERIFIED PLUMBING.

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
    python3 webapp/lan/server.py [--port 8766] [--binary PATH] [--no-browser]

For now the server listens on 127.0.0.1 only: nothing is reachable from the
network, and every participant page is opened on this computer. It keeps the
auctions in memory only. It reuses the request checks of webapp/server.py: it
answers only requests addressed to its own address, refuses changes requested by
another web page, and accepts changes only as application/json.
"""
import argparse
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
          '/lan.css': ('lan.css', 'text/css; charset=utf-8')}
MAX_BODY = 4096
MAX_AUCTIONS = 500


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
AUCTIONS = {}   # id -> auction
TOKENS = {}     # token -> (auction id, 'host' or seat index)


def new_auction(game, name):
    if game not in GAMES:
        raise ValueError(f'unknown auction type: {game}')
    mechanism, title, fixed, spec = GAMES[game]
    name = str(name or '').strip()[:100]
    with LOCK:
        if len(AUCTIONS) >= MAX_AUCTIONS:
            raise ValueError('too many auctions: restart the server')
        auction_id = secrets.token_hex(4)
        while auction_id in AUCTIONS:
            auction_id = secrets.token_hex(4)
        auction = {'id': auction_id, 'game': game, 'mechanism': mechanism, 'title': title, 'fixed': fixed,
                   'name': name, 'created': time.time(), 'status': 'open', 'result': None,
                   'host': secrets.token_urlsafe(16),
                   'seats': [dict(s, token=secrets.token_urlsafe(16), submitted=False, value=None) for s in spec]}
        AUCTIONS[auction_id] = auction
        TOKENS[auction['host']] = (auction_id, 'host')
        for i, seat in enumerate(auction['seats']):
            TOKENS[seat['token']] = (auction_id, i)
    return auction


def lookup(token, role):
    """The auction and seat for a token; KeyError if the token is not of this role."""
    auction_id, who = TOKENS[token]
    if (who == 'host') != (role == 'host'):
        raise KeyError(token)
    return AUCTIONS[auction_id], who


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
    with LOCK:
        auction['result'] = result
        auction['status'] = 'closed' if result.get('status') == 0 else 'failed'


def view(auction, who):
    """What a page may see. Inputs stay hidden until the auction has ended."""
    ended = auction['status'] in ('closed', 'failed')
    out = {'id': auction['id'], 'game': auction['game'], 'mechanism': auction['mechanism'],
           'title': auction['title'], 'name': auction['name'], 'status': auction['status'],
           'submitted': sum(s['submitted'] for s in auction['seats']), 'total': len(auction['seats']),
           'seats': [{'label': s['label'], 'submitted': s['submitted'],
                      **({'value': s['value']} if ended else {}),
                      **({'link': '/bid/' + s['token']} if who == 'host' else {})} for s in auction['seats']]}
    if who != 'host':
        seat = auction['seats'][who]
        out['you'] = {k: seat[k] for k in ('label', 'max', 'abstain', 'noun', 'submitted', 'value')}
    if ended:
        out['result'] = auction['result']
    return out


class Handler(webapp.Handler):
    program = None
    info_cache = {}

    def log_message(self, fmt, *args):
        sys.stderr.write('lan: ' + fmt % args + '\n')

    def info(self, mechanism):
        if mechanism not in self.info_cache:
            self.info_cache[mechanism] = self.program.info(mechanism)['text']
        return self.info_cache[mechanism]

    def page(self, name):
        self.send(200, (HERE / 'static' / name).read_bytes(), 'text/html; charset=utf-8')

    def do_GET(self):
        if self.foreign_host():
            return
        path = urlparse(self.path).path
        parts = path.strip('/').split('/')
        try:
            if path in STATIC:
                name, content_type = STATIC[path]
                self.send(200, (HERE / 'static' / name).read_bytes(), content_type)
            elif path == '/style.css':
                self.send(200, (HERE.parent / 'static/style.css').read_bytes(), 'text/css; charset=utf-8')
            elif len(parts) == 2 and parts[0] == 'host':
                self.page('host.html')
            elif len(parts) == 2 and parts[0] == 'bid':
                self.page('bid.html')
            elif path == '/api/meta':
                self.send_json(200, {'version': self.program.call(['--version']).stdout.strip(),
                                     'sha256': self.program.sha256, 'binary': str(self.program.binary),
                                     'games': [{'key': k, 'mechanism': g[0], 'title': g[1],
                                                'seats': [s['label'] for s in g[3]]} for k, g in GAMES.items()]})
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
        if origin is not None and origin not in {f'http://{h}' for h in self.own_hosts()}:
            self.send_json(403, {'error': 'request refused: sent by another web page'})
            return None
        if self.headers.get('Content-Type', '').split(';')[0].strip().lower() != 'application/json':
            self.send_json(415, {'error': 'request refused: the body must be application/json'})
            return None
        length = int(self.headers.get('Content-Length', 0))
        if length > MAX_BODY:
            self.send_json(413, {'error': 'request too large'})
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
        if self.foreign_host():
            return
        parts = urlparse(self.path).path.strip('/').split('/')
        body = self.body()
        if body is None:
            return
        try:
            if parts == ['api', 'auctions']:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--port', type=int, default=8766)
    parser.add_argument('--binary', default=str(webapp.DEFAULT_BINARY))
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()
    Handler.program = webapp.Program(args.binary)
    missing = {g[0] for g in GAMES.values()} - Handler.program.keys
    if missing:
        sys.exit(f'the executable does not offer: {", ".join(sorted(missing))}')
    server = ThreadingHTTPServer(('127.0.0.1', args.port), Handler)
    url = f'http://127.0.0.1:{server.server_port}/'
    print(f'dovetail-auctions multi-participant demo (UNVERIFIED plumbing) at {url}')
    print(f'executable: {Handler.program.binary}\nsha256:     {Handler.program.sha256}')
    print('Listening on this computer only. Press Ctrl+C to stop (all auctions are lost).')
    if not args.no_browser:
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == '__main__':
    main()
