#!/usr/bin/env python3
"""Tests of the (unverified) online auction server, webapp/lan-cloudflare/server.py.

No network is used: a stand-in for cloudflared prints a quick-tunnel address the way
cloudflared does, and requests are sent to the local server with the headers that
Cloudflare forwards (the public Host and CF-Connecting-IP). The checks:
- the tunnel is started for the local server, and stopped with it;
- missing or failing cloudflared, and bad --public-url values, give clear errors;
- only the host link (its key) creates auctions; participants bid with their links;
- the public address is accepted as Host and (https only) as Origin; others are refused;
- each client is rate-limited by CF-Connecting-IP;
- auctions expire 24 hours after their creation;
- every response carries the security headers.

Usage: python3 tests/test_webapp_cloudflare.py
"""
import http.client
import importlib.util
import json
import os
import re
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
SERVER = PACKAGE / 'webapp/lan-cloudflare/server.py'
PUBLIC = 'quiet-lake-demo.trycloudflare.com'
checks = 0

FAKE = '''#!/usr/bin/env python3
import json, signal, sys, time
open(sys.argv[0] + '.args', 'w').write(json.dumps(sys.argv[1:]))
def stop(*_):
    open(sys.argv[0] + '.stopped', 'w').write('yes')
    sys.exit(0)
signal.signal(signal.SIGTERM, stop)
MODE
for line in ['2026-12-01T10:00:00Z INF Requesting new quick Tunnel on trycloudflare.com...',
             '2026-12-01T10:00:01Z INF +----------------------------------------------------------+',
             '2026-12-01T10:00:01Z INF |  Your quick Tunnel has been created! Visit it at (it may take some time to be reachable):  |',
             '2026-12-01T10:00:01Z INF |  https://quiet-lake-demo.trycloudflare.com                   |',
             '2026-12-01T10:00:01Z INF +----------------------------------------------------------+']:
    print(line, file=sys.stderr, flush=True)
while True:
    time.sleep(0.2)
    print('2026-12-01T10:00:02Z INF Registered tunnel connection', file=sys.stderr, flush=True)
'''


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def fake(tmp, name, mode=''):
    path = tmp / name
    path.write_text(FAKE.replace('MODE', mode))
    path.chmod(0o755)
    return path


def request(port, method, path, host=PUBLIC, ip='203.0.113.5', body=None, origin=None):
    """A request as Cloudflare forwards it: public Host, the client in CF-Connecting-IP."""
    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
    conn.putrequest(method, path, skip_host=True, skip_accept_encoding=True)
    conn.putheader('Host', host)
    if ip:
        conn.putheader('CF-Connecting-IP', ip)
    if origin:
        conn.putheader('Origin', origin)
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        conn.putheader('Content-Type', 'application/json')
        conn.putheader('Content-Length', str(len(data)))
    conn.endheaders(data)
    r = conn.getresponse()
    raw = r.read()
    headers = dict(r.getheaders())
    conn.close()
    try:
        out = json.loads(raw)
    except ValueError:
        out = raw
    return r.status, out, headers


def start(args):
    proc = subprocess.Popen([sys.executable, str(SERVER), '--no-browser', *args], stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True)
    lines = []
    deadline = time.time() + 60
    while time.time() < deadline:
        line = proc.stdout.readline()
        if not line:
            break
        lines.append(line)
        if 'Press Ctrl+C' in line:
            break
    return proc, ''.join(lines)


def stop(proc):
    proc.terminate()
    try:
        return proc.wait(15)
    except subprocess.TimeoutExpired:
        proc.kill()
        return None


def main():
    with tempfile.TemporaryDirectory(prefix='dovetail-cloudflare-test-') as tmp:
        tmp = Path(tmp)

        # Missing and failing cloudflared; bad --public-url.
        r = subprocess.run([sys.executable, str(SERVER), '--no-browser', '--cloudflared', str(tmp / 'missing')],
                           capture_output=True, text=True, timeout=60)
        ok(r.returncode != 0 and 'cloudflared is not installed' in r.stderr and 'pacman -S cloudflared' in r.stderr
           and 'cloudflared-linux-amd64.deb' in r.stderr and 'dpkg -i' in r.stderr,
           f'missing cloudflared: {r.returncode} {r.stderr}')
        broken = fake(tmp, 'broken', "print('ERR failed to request quick Tunnel: no network', file=sys.stderr); sys.exit(1)")
        r = subprocess.run([sys.executable, str(SERVER), '--no-browser', '--port', str(free_port()), '--cloudflared', str(broken)],
                           capture_output=True, text=True, timeout=90)
        ok(r.returncode != 0 and 'did not report a public address' in r.stderr and 'no network' in r.stderr,
           f'failing cloudflared: {r.returncode} {r.stderr}')
        for bad in ['http://plain.example', 'https://x.example/path', 'auctions.example']:
            r = subprocess.run([sys.executable, str(SERVER), '--no-browser', '--public-url', bad],
                               capture_output=True, text=True, timeout=60)
            ok(r.returncode != 0 and '--public-url must be an https://' in r.stderr, f'--public-url {bad}: {r.stderr}')

        # The quick tunnel, with the stand-in.
        cloudflared = fake(tmp, 'cloudflared')
        port = free_port()
        proc, out = start(['--port', str(port), '--cloudflared', str(cloudflared)])
        try:
            ok(f'public:       https://{PUBLIC}/' in out, f'public address printed:\n{out}')
            m = re.search(r'https://' + re.escape(PUBLIC) + r'/\?key=([A-Za-z0-9_-]+)', out)
            ok(m is not None and len(m.group(1)) >= 32, f'host link printed:\n{out}')
            key = m.group(1)
            args = json.loads(Path(str(cloudflared) + '.args').read_text())
            ok(args == ['tunnel', '--no-autoupdate', '--url', f'http://127.0.0.1:{port}'], f'cloudflared arguments: {args}')
            with socket.socket() as s:
                ok(s.connect_ex(('127.0.0.1', port)) == 0, 'listening on 127.0.0.1')

            code, meta, headers = request(port, 'GET', '/api/meta')
            ok(code == 200 and meta['where'] == 'online' and meta['host_key_required'] is True, f'meta: {meta}')
            ok("default-src 'self'" in headers.get('Content-Security-Policy', '') and
               headers.get('Referrer-Policy') == 'no-referrer', f'security headers: {headers}')
            for path in ['/', '/host.js', '/bid/x', '/auctions.css', '/style.css', '/theme.js']:
                ok(request(port, 'GET', path)[0] == 200, f'GET {path} through the public address')
            ok(request(port, 'GET', '/api/meta', host='evil.example')[0] == 403, 'a foreign Host is refused')
            ok(request(port, 'GET', '/api/meta', host=f'127.0.0.1:{port}', ip=None)[0] == 200, 'the local address works too')

            # Only the host key creates auctions.
            origin = f'https://{PUBLIC}'
            for body, why in [({'game': 'bandwidth'}, 'no key'), ({'game': 'bandwidth', 'key': 'guess'}, 'a wrong key'),
                              ({'game': 'bandwidth', 'key': key[:-1]}, 'a truncated key')]:
                code, res, _ = request(port, 'POST', '/api/auctions', body=body, origin=origin)
                ok(code == 403 and 'only the host' in res['error'], f'create with {why}: {code} {res}')
            for bad_origin in [f'http://{PUBLIC}', 'https://evil.example', f'https://{PUBLIC}.evil.example']:
                code, res, _ = request(port, 'POST', '/api/auctions', body={'game': 'bandwidth', 'key': key}, origin=bad_origin)
                ok(code == 403 and 'another web page' in res['error'], f'origin {bad_origin}: {code} {res}')
            code, res, _ = request(port, 'POST', '/api/auctions', body={'game': 'bandwidth', 'key': key, 'name': 'Online'},
                                   origin=origin)
            ok(code == 200 and res['host'].startswith('/host/'), f'the host creates an auction: {code} {res}')
            code, a, _ = request(port, 'GET', '/api' + res['host'])
            links = [s['link'] for s in a['seats']]

            # Two participants on their own devices (two client addresses).
            code, r1, _ = request(port, 'POST', '/api' + links[0], ip='198.51.100.1', body={'value': 1}, origin=origin)
            ok(code == 200 and r1['status'] == 'open', f'first participant: {code} {r1}')
            code, r2, _ = request(port, 'POST', '/api' + links[1], ip='198.51.100.2', body={'value': 2}, origin=origin)
            ok(code == 200 and r2['status'] == 'closed' and r2['result']['status'] == 0, f'second participant: {code} {r2}')
            direct = subprocess.run([str(PACKAGE / '.lake/build/bin/dovetail-auctions'), 'run', 'bandwidth', '--mode', 'offline',
                                     '--name', 'Online', '--bids', '1,2'], capture_output=True, text=True)
            ok(r2['result']['text'] == direct.stdout, 'the result is the executable\'s own output')
            code, h, _ = request(port, 'GET', '/api' + res['host'], ip='203.0.113.5')
            ok(h['status'] == 'closed' and [s['value'] for s in h['seats']] == [1, 2], f'the host sees the result: {h}')
            code, c, _ = request(port, 'POST', '/api' + res['host'] + '/cancel', body={}, origin=origin)
            ok(code == 409, 'a closed auction cannot be cancelled')

            # Rate limit, per CF-Connecting-IP.
            codes = [request(port, 'GET', '/api/meta', ip='192.0.2.77')[0] for _ in range(240)]
            ok(codes == [200] * 240, f'240 requests a minute are allowed: {sorted(set(codes))}')
            code, res, _ = request(port, 'GET', '/api/meta', ip='192.0.2.77')
            ok(code == 429 and 'too many requests' in res['error'], f'the 241st is refused: {code} {res}')
            ok(request(port, 'GET', '/api/meta', ip='192.0.2.78')[0] == 200, 'other clients are not affected')
        finally:
            code = stop(proc)
        ok(code == 0, f'the server stops cleanly on SIGTERM: {code} {proc.stderr.read()[-2000:]}')
        for _ in range(50):
            if Path(str(cloudflared) + '.stopped').exists():
                break
            time.sleep(0.1)
        ok(Path(str(cloudflared) + '.stopped').exists(), 'the tunnel is stopped with the server')
        with socket.socket() as s:
            ok(s.connect_ex(('127.0.0.1', port)) != 0, 'nothing listens after stopping')

        # A tunnel run by the user: --public-url, and no cloudflared needed.
        port = free_port()
        proc, out = start(['--port', str(port), '--public-url', 'https://auctions.example.org',
                           '--cloudflared', str(tmp / 'missing')])
        try:
            ok('public:       https://auctions.example.org/' in out and '?key=' in out, f'--public-url:\n{out}')
            ok(request(port, 'GET', '/api/meta', host='auctions.example.org')[0] == 200, 'its Host is accepted')
            ok(request(port, 'GET', '/api/meta', host=PUBLIC)[0] == 403, 'another tunnel address is refused')
        finally:
            ok(stop(proc) == 0, 'stopped')

    # Expiry: auctions and their links are forgotten 24 hours after creation.
    spec = importlib.util.spec_from_file_location('auctions_under_test', PACKAGE / 'webapp/single-machine/server.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    old = mod.new_auction('vickrey', 'old')
    new = mod.new_auction('vickrey', 'new')
    old['created'] -= mod.EXPIRY + 1
    try:
        mod.lookup(old['host'], 'host')
        ok(False, 'an expired auction is still reachable')
    except KeyError:
        ok(True, 'an expired auction is unreachable')
    ok(mod.lookup(new['host'], 'host')[0] is new, 'a recent auction is reachable')
    mod.new_auction('vickrey', 'trigger')
    ok(old['id'] not in mod.AUCTIONS and old['host'] not in mod.TOKENS
       and all(s['token'] not in mod.TOKENS for s in old['seats']), 'expired auctions and links are deleted')
    ok(new['id'] in mod.AUCTIONS, 'recent auctions are kept')
    print(f'Passed: {checks} online (Cloudflare) server checks.')


if __name__ == '__main__':
    main()
