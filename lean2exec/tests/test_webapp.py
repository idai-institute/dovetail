#!/usr/bin/env python3
"""Tests of the (unverified) web interface's server: it must pass inputs to the
executable unchanged, return the executable's output, and refuse anything that is
not a documented mechanism, option or flag.

Usage: python3 tests/test_webapp.py
"""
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
        for path, code in [('/', 200), ('/app.js', 200), ('/style.css', 200), ('/server.py', 404), ('/../server.py', 404)]:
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
    finally:
        server.terminate()
        server.wait(timeout=10)
    print(f'Passed: {checks} web interface server checks.')


if __name__ == '__main__':
    main()
