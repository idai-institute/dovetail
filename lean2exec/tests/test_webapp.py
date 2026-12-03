#!/usr/bin/env python3
"""Tests of the (unverified) web interface's server: it must pass inputs to the
executable unchanged, return the executable's output, and refuse anything that is
not a documented mechanism, option or flag, or a request from another web page.

Usage: python3 tests/test_webapp.py
"""
import http.client
import json
import socket
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
checks = 0


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def get(base, path):
    try:
        with urllib.request.urlopen(base + path) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()


def post(base, body):
    req = urllib.request.Request(base + '/api/run', data=json.dumps(body).encode(),
                                 headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read())


def raw(port, method, path, headers, body=None):
    """A request with exactly the given headers (as another web page would send)."""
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


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def main():
    port = free_port()
    server = subprocess.Popen([sys.executable, str(PACKAGE / 'webapp/server.py'), '--no-browser', '--port', str(port)],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    base = f'http://127.0.0.1:{port}'
    try:
        for _ in range(50):
            try:
                urllib.request.urlopen(base + '/api/meta')
                break
            except OSError:
                time.sleep(0.2)
        for path, code in [('/', 200), ('/app.js', 200), ('/style.css', 200), ('/theme.js', 200), ('/server.py', 404), ('/../server.py', 404)]:
            ok(get(base, path)[0] == code, f'{path} should give {code}')
        meta = json.loads(get(base, '/api/meta')[1])
        exe = PACKAGE / '.lake/build/bin/dovetail-auctions'
        ok(meta['sha256'] == subprocess.check_output(['sha256sum', str(exe)], text=True)[:64], 'meta sha256')
        ok(len(meta['mechanisms']) == 10, 'ten mechanisms')
        ok('Rules:' in json.loads(get(base, '/api/info?m=vickrey')[1])['text'], 'info text')

        code, r = post(base, {'mechanism': 'vickrey', 'options': {'bids': '[2, 3, 0, 0]'}})
        direct = subprocess.run([str(exe), 'run', 'vickrey', '--mode', 'offline', '--bids', '[2, 3, 0, 0]'],
                                capture_output=True, text=True).stdout
        ok(code == 200 and r['status'] == 0 and r['json']['result']['winner'] == 1, 'vickrey run')
        ok(r['text'] == direct, 'text output identical to running the executable directly')
        code, r = post(base, {'mechanism': 'sponsored', 'options': {'values': '4,3,1'}, 'flags': ['compare-gsp'],
                              'mode': 'online', 'name': 'x; rm -rf /'})
        ok(r['json']['result']['gsp_charges'] == [6, 1, 0] and r['json']['name'] == 'x; rm -rf /', 'flags, name passed literally')
        ok('online mode is not available' in r['stderr'], 'online notice')
        code, r = post(base, {'mechanism': 'combinatorial',
                              'input_json': (PACKAGE / 'docs/examples/combinatorial.json').read_text()})
        ok(r['status'] == 0 and r['json']['result']['welfare'] == '12', 'JSON input')
        code, r = post(base, {'mechanism': 'vickrey', 'options': {'bids': '9,0,0,0'}})
        ok(r['status'] == 2 and 'bid of bidder 0' in r['stderr'] and 'json' not in r, 'executable error passed through')
        code, r = post(base, {'mechanism': 'combinatorial', 'input_json': '{broken'})
        ok(r['status'] == 2 and 'not valid JSON' in r['error'], 'invalid JSON')
        for body, what in [({'mechanism': 'nope'}, 'unknown mechanism'),
                           ({'mechanism': 'vickrey', 'options': {'input': '/etc/passwd'}}, 'unknown option'),
                           ({'mechanism': 'vickrey', 'flags': ['json']}, 'unknown flag'),
                           ({'mechanism': 'vickrey', 'mode': 'fast'}, 'mode must be')]:
            code, r = post(base, body)
            ok(code == 400 and what in r['error'], what)

        # keep: Requests another web page in the browser could make are refused.
        run = json.dumps({'mechanism': 'vickrey', 'options': {'bids': '3,2,0,0'}})
        host = f'127.0.0.1:{port}'
        code, _ = raw(port, 'POST', '/api/run', {'Host': host, 'Content-Type': 'text/plain'}, run)
        ok(code == 415, 'text/plain run (cross-site simple request) refused')
        code, _ = raw(port, 'POST', '/api/run', {'Host': host, 'Content-Type': 'application/json',
                                                 'Origin': 'https://evil.example'}, run)
        ok(code == 403, 'run from a foreign Origin refused')
        for length in ['-1', 'many']:
            code, body = raw(port, 'POST', '/api/run', {'Host': host, 'Content-Type': 'application/json',
                                                       'Content-Length': length})
            ok(code == 400 and b'bad Content-Length' in body, f'Content-Length {length}: {code} {body[:200]}')
        code, body = raw(port, 'GET', '/api/meta', {'Host': f'evil.example:{port}'})
        ok(code == 403 and b'dovetail-auctions' not in body, 'foreign Host (DNS rebinding) refused')
        code, _ = raw(port, 'POST', '/api/run', {'Host': f'evil.example:{port}', 'Content-Type': 'application/json'}, run)
        ok(code == 403, 'run with a foreign Host refused')
        code, _ = raw(port, 'GET', '/api/meta', {})
        ok(code == 403, 'request without Host refused')
        for h in (host, f'localhost:{port}'):
            code, body = raw(port, 'POST', '/api/run', {'Host': h, 'Content-Type': 'application/json; charset=utf-8',
                                                         'Origin': f'http://{h}'}, run)
            ok(code == 200 and json.loads(body)['json']['result']['winner'] == 0, f'same-origin run via {h} accepted')
    finally:
        server.terminate()
        server.wait(timeout=10)
    print(f'Passed: {checks} web interface server checks.')


if __name__ == '__main__':
    main()
