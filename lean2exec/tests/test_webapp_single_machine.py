#!/usr/bin/env python3
"""Tests of the (unverified) multi-participant demo server on one computer,
webapp/single-machine/server.py.

- An auction collects one input per participant through private links and runs the
  executable only when all are in; its output equals a direct run of the executable.
- Inputs stay hidden until the auction ends.
- Bids are final; out-of-range bids, abstaining where the mechanism forbids it, and
  bids after the end or after a cancellation are refused.
- Every auction type runs with every participant at the top of the range, and with
  everyone abstaining where allowed, so the server's ranges match the program's.
- Requests from other web pages, foreign Host headers, non-JSON bodies and a bad
  Content-Length are refused.
- An auction whose program cannot be run fails; it does not stay running.

Usage: python3 tests/test_webapp_single_machine.py
"""
import http.client
import importlib.util
import json
import socket
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
BINARY = PACKAGE / '.lake/build/bin/dovetail-auctions'
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def call(base, path, body=None):
    req = urllib.request.Request(base + path, data=None if body is None else json.dumps(body).encode(),
                                 headers={'Content-Type': 'application/json'} if body is not None else {})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            data = r.read()
            return r.status, json.loads(data) if r.headers.get('Content-Type') == 'application/json' else data
    except urllib.error.HTTPError as e:
        data = e.read()
        return e.code, json.loads(data) if e.headers.get('Content-Type') == 'application/json' else data


def raw(port, method, path, headers, body=None):
    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
    conn.putrequest(method, path, skip_host=True, skip_accept_encoding=True)
    for k, v in headers.items():
        conn.putheader(k, v)
    data = body.encode() if body is not None else None
    if data is not None:
        conn.putheader('Content-Length', str(len(data)))
    conn.endheaders(data)
    r = conn.getresponse()
    out = r.status, r.read()
    conn.close()
    return out


def create(base, game, name=''):
    code, res = call(base, '/api/auctions', {'game': game, 'name': name})
    ok(code == 200 and res['host'].startswith('/host/'), f'create {game}: {code} {res}')
    code, a = call(base, '/api' + res['host'])
    ok(code == 200 and a['status'] == 'open' and a['submitted'] == 0, f'new {game} auction: {a}')
    return res['host'], a


def bid(base, link, value):
    return call(base, '/api' + link, {'value': value})


def main():
    port = free_port()
    server = subprocess.Popen([sys.executable, str(PACKAGE / 'webapp/single-machine/server.py'), '--no-browser', '--port', str(port)],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    base = f'http://127.0.0.1:{port}'
    try:
        for _ in range(50):
            try:
                urllib.request.urlopen(base + '/api/meta')
                break
            except OSError:
                time.sleep(0.2)
        for path, code in [('/', 200), ('/host/x', 200), ('/bid/x', 200), ('/common.js', 200), ('/host.js', 200),
                           ('/bid.js', 200), ('/auctions.css', 200), ('/style.css', 200), ('/theme.js', 200), ('/server.py', 404),
                           ('/../server.py', 404), ('/static/host.html', 404), ('/api/auctions', 404)]:
            got, _ = call(base, path)
            ok(got == code, f'GET {path}: {got}, expected {code}')
        code, meta = call(base, '/api/meta')
        ok(code == 200 and len(meta['games']) == 10 and len(meta['sha256']) == 64, f'meta: {meta}')
        ok(meta['where'] == 'local' and meta['host_key_required'] is False, f'local mode needs no host key: {meta}')
        with urllib.request.urlopen(base + '/') as r:
            ok("default-src 'self'" in r.headers.get('Content-Security-Policy', '')
               and r.headers.get('Referrer-Policy') == 'no-referrer' and r.headers.get('X-Frame-Options') == 'DENY',
               f'security headers: {dict(r.headers)}')

        host, a = create(base, 'vickrey', 'Demo')
        links = [s['link'] for s in a['seats']]
        ok(len(links) == 4 and len(set(links)) == 4, 'four distinct private links')
        ok(all('value' not in s for s in a['seats']), 'host sees no inputs while open')
        code, p = call(base, '/api' + links[0])
        ok(code == 200 and p['you']['label'] == 'Bidder 0' and p['you']['max'] == 3 and not p['you']['abstain']
           and 'Rules:' in p['rules'] and all('link' not in s for s in p['seats']), f'participant view: {p}')
        for value, why in [(4, 'above the range'), (-1, 'negative'), ('2', 'a string'), (True, 'a boolean'),
                           (1.5, 'not whole'), (None, 'abstaining in vickrey')]:
            code, r = bid(base, links[0], value)
            ok(code == 400, f'refused bid {value!r} ({why}): {code} {r}')
        code, r = call(base, '/api' + links[0], {})
        ok(code == 400 and 'missing' in r['error'], f'missing value: {r}')
        code, r = bid(base, links[0], 3)
        ok(code == 200 and r['you']['submitted'] and r['you']['value'] == 3 and r['status'] == 'open', f'first bid: {r}')
        code, r = bid(base, links[0], 1)
        ok(code == 409, f'a second bid is refused: {code} {r}')
        code, other = call(base, '/api' + links[1])
        ok(all('value' not in s for s in other['seats']) and other['submitted'] == 1, f'others see no inputs: {other}')
        code, h = call(base, '/api' + host)
        ok(all('value' not in s for s in h['seats']) and [s['submitted'] for s in h['seats']] == [True, False, False, False],
           f'host sees who has submitted, not what: {h}')
        ok(call(base, '/api/bid/' + host.split('/')[2])[0] == 404 and call(base, '/api/host/' + links[0].split('/')[2])[0] == 404,
           'a host link is not a bid link, and the other way round')
        for link, value in zip(links[1:], [2, 0, 1]):
            code, r = bid(base, link, value)
            ok(code == 200, f'bid: {code} {r}')
        ok(r['status'] == 'closed' and [s['value'] for s in r['seats']] == [3, 2, 0, 1], f'closed with all inputs: {r}')
        direct = subprocess.run([str(BINARY), 'run', 'vickrey', '--mode', 'offline', '--name', 'Demo', '--bids', '3,2,0,1'],
                                capture_output=True, text=True)
        ok(r['result']['text'] == direct.stdout and 'Winner: bidder 0 · price 2' in direct.stdout,
           f'the result is the executable\'s own output:\n{r["result"]["text"]}')
        ok(r['result']['command'] == ['dovetail-auctions', 'run', 'vickrey', '--mode', 'offline', '--name', 'Demo',
                                      '--bids', '3,2,0,1'], f'the command to re-run: {r["result"]["command"]}')
        ok(r['result']['json']['consistency_check']['passed'], 'run-time check passed')
        code, h = call(base, '/api' + host)
        ok(h['status'] == 'closed' and h['result']['text'] == direct.stdout, 'the host sees the same result')
        ok(call(base, f'/api{host}/cancel', {})[0] == 409, 'a closed auction cannot be cancelled')

        host, a = create(base, 'bilateral')
        ok([s['label'] for s in a['seats']] == ['Buyer', 'Seller'], f'bilateral seats: {a["seats"]}')
        ok(bid(base, a['seats'][0]['link'], None)[0] == 200, 'the buyer abstains')
        code, c = call(base, f'/api{host}/cancel', {})
        ok(code == 200 and c['status'] == 'cancelled' and 'result' not in c, f'cancelled: {c}')
        code, r = bid(base, a['seats'][1]['link'], 2)
        ok(code == 409 and 'cancelled' in r['error'], f'no bids after cancelling: {code} {r}')
        ok(call(base, f'/api{host}/cancel', {})[0] == 409, 'cancelling twice is refused')

        for game in [g['key'] for g in meta['games']]:
            for mode in ('max', 'abstain'):
                host, a = create(base, game)
                code, first = call(base, '/api' + a['seats'][0]['link'])
                abstain = first['you']['abstain']
                if mode == 'abstain' and not abstain:
                    continue
                for s in a['seats']:
                    code, p = call(base, '/api' + s['link'])
                    code, r = bid(base, s['link'], p['you']['max'] if mode == 'max' else None)
                    ok(code == 200, f'{game} {mode}: {code} {r}')
                ok(r['status'] == 'closed' and r['result']['status'] == 0 and r['result']['json']['consistency_check']['passed'],
                   f'{game} {mode}: the executable accepted the inputs: {r.get("result")}')
        for game, expected in [('sealed', '3,-,1,2'), ('cost-sharing-subscription', '--preset')]:
            host, a = create(base, game)
            for s, v in zip(a['seats'], [3, None, 1, 2]):
                code, r = bid(base, s['link'], v)
            ok(expected in r['result']['command'], f'{game} command: {r["result"]["command"]}')

        ok(call(base, '/api/bid/nonsense')[0] == 404 and call(base, '/api/host/nonsense')[0] == 404, 'unknown links')
        code, r = call(base, '/api/auctions', {'game': 'combinatorial'})
        ok(code == 400 and 'unknown auction type' in r['error'], f'combinatorial is not offered: {r}')
        code, r = call(base, '/api/auctions', ['vickrey'])
        ok(code == 400, f'a body that is not an object: {r}')

        host, a = create(base, 'vickrey')
        link = '/api' + a['seats'][0]['link']
        good = {'Host': f'127.0.0.1:{port}', 'Content-Type': 'application/json'}
        for headers, code, why in [
                ({**good, 'Host': 'evil.example'}, 403, 'foreign Host (DNS rebinding)'),
                ({**good, 'Origin': 'http://evil.example'}, 403, 'foreign Origin'),
                ({**good, 'Content-Type': 'text/plain'}, 415, 'not JSON (a simple cross-site form)'),
                ({**good, 'Origin': f'http://localhost:{port}', 'Host': f'localhost:{port}'}, 200, 'own origin')]:
            got, body = raw(port, 'POST', link if code != 200 else '/api' + a['seats'][1]['link'], headers, '{"value": 1}')
            ok(got == code, f'{why}: {got} {body[:200]}')
        for length in ['-1', 'many']:
            got, body = raw(port, 'POST', link, {**good, 'Content-Length': length})
            ok(got == 400 and b'bad Content-Length' in body, f'Content-Length {length}: {got} {body[:200]}')
        got, _ = raw(port, 'GET', '/api/meta', {'Host': 'evil.example'})
        ok(got == 403, f'GET with a foreign Host: {got}')
        code, p = call(base, link)
        ok(not p['you']['submitted'], 'refused requests changed nothing')
    finally:
        server.terminate()
        server.wait(timeout=10)

    spec = importlib.util.spec_from_file_location('auctions_under_test', PACKAGE / 'webapp/single-machine/server.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    class Unrunnable:
        def run(self, request):
            raise OSError('the executable is gone')

    stuck = mod.new_auction('bandwidth', 'stuck')
    for seat in stuck['seats']:
        seat.update(submitted=True, value=1)
    stuck['status'] = 'running'
    mod.settle(Unrunnable(), stuck)
    ok(stuck['status'] == 'failed' and 'could not be run: the executable is gone' in stuck['result']['error'],
       f'an auction whose program cannot be run fails instead of staying running: {stuck}')
    print(f'Passed: {checks} multi-participant demo checks.')


if __name__ == '__main__':
    main()
