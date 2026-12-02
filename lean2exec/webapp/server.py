#!/usr/bin/env python3
"""Local web interface for dovetail-auctions. UNVERIFIED PLUMBING.

This server and the page it serves are NOT verified. They only pass the inputs
you type to the `dovetail-auctions` executable and display what it prints.
Every result is computed by that executable (the proved Lean code); nothing here
computes, changes or checks a result. The executable's own text output is shown
next to every result so that the rendering can be compared with it.

Usage (from lean2exec/):
    python3 webapp/server.py [--port 8765] [--binary PATH] [--no-browser]

The server listens on 127.0.0.1 only. It uses the Python standard library only.
The executable is run with an argument list (never through a shell), with a
timeout, and only with the commands and option names the program documents.
Other web pages open in the browser cannot use it: it answers only requests whose
Host is this server's own address (which blocks DNS rebinding), refuses runs from
another Origin, and accepts runs only as application/json, which a cross-site
page cannot send without the browser's permission check.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

HERE = Path(__file__).resolve().parent
DEFAULT_BINARY = HERE.parent / '.lake/build/bin/dovetail-auctions'
STATIC = {'/': ('index.html', 'text/html; charset=utf-8'),
          '/app.js': ('app.js', 'text/javascript; charset=utf-8'),
          '/style.css': ('style.css', 'text/css; charset=utf-8'),
          '/theme.js': ('theme.js', 'text/javascript; charset=utf-8')}
VALUE_OPTIONS = {'bids', 'costs', 'values', 'faults', 'buyer', 'seller', 'value', 'cost',
                 'bound', 'participants', 'resources', 'needs', 'preset'}
FLAG_OPTIONS = {'compare-gsp'}
MAX_BODY = 256 * 1024
TIMEOUT = 120

class Program:
    def __init__(self, binary):
        self.binary = Path(binary).resolve()
        if not self.binary.is_file():
            sys.exit(f'executable not found: {self.binary}\nbuild it first: cd lean2exec && lake build')
        self.sha256 = hashlib.sha256(self.binary.read_bytes()).hexdigest()
        listing = self.call(['list']).stdout
        self.mechanisms = []
        for line in listing.splitlines():
            m = re.match(r'^(\S+)\s+(.*)$', line)
            if m:
                self.mechanisms.append({'key': m.group(1), 'summary': m.group(2)})
        self.keys = {m['key'] for m in self.mechanisms}

    def call(self, args):
        return subprocess.run([str(self.binary), *args], text=True, capture_output=True,
                              stdin=subprocess.DEVNULL, timeout=TIMEOUT)

    def meta(self):
        provenance = self.call(['provenance', '--json'])
        return {'binary': str(self.binary), 'sha256': self.sha256, 'mechanisms': self.mechanisms,
                'provenance': json.loads(provenance.stdout) if provenance.returncode == 0 else None,
                'version': self.call(['--version']).stdout.strip()}

    def info(self, key):
        if key not in self.keys:
            raise ValueError(f'unknown mechanism: {key}')
        return {'text': self.call(['info', key]).stdout}

    def run(self, request):
        key = request.get('mechanism')
        if key not in self.keys:
            raise ValueError(f'unknown mechanism: {key}')
        args = ['run', key]
        mode = request.get('mode', 'offline')
        if mode not in ('offline', 'online'):
            raise ValueError('mode must be offline or online')
        args += ['--mode', mode]
        if request.get('name'):
            args += ['--name', str(request['name'])[:200]]
        for option, value in (request.get('options') or {}).items():
            if option not in VALUE_OPTIONS:
                raise ValueError(f'unknown option: {option}')
            value = str(value).strip()
            if value:
                args += [f'--{option}', value[:5000]]
        for flag in request.get('flags') or []:
            if flag not in FLAG_OPTIONS:
                raise ValueError(f'unknown flag: {flag}')
            args.append(f'--{flag}')
        with tempfile.TemporaryDirectory() as tmp:
            text = (request.get('input_json') or '').strip()
            if text:
                try:
                    json.loads(text)
                except json.JSONDecodeError as e:
                    return {'status': 2, 'error': f'the JSON input is not valid JSON: {e}', 'command': args}
                path = Path(tmp) / 'input.json'
                path.write_text(text)
                args += ['--input', str(path)]
            machine = self.call(args + ['--json'])
            human = self.call(args)
        shown = ['dovetail-auctions'] + [a if not a.endswith('input.json') else 'input.json' for a in args]
        result = {'status': machine.returncode, 'command': shown, 'text': human.stdout,
                  'stderr': machine.stderr.strip()}
        if machine.returncode in (0, 1) and machine.stdout.strip():
            result['json'] = json.loads(machine.stdout)
        return result

class Handler(BaseHTTPRequestHandler):
    program = None

    def log_message(self, fmt, *args):
        sys.stderr.write('webapp: ' + fmt % args + '\n')

    def own_hosts(self):
        port = self.server.server_port
        hosts = {f'127.0.0.1:{port}', f'localhost:{port}'}
        return hosts | ({'127.0.0.1', 'localhost'} if port == 80 else set())

    def foreign_host(self):
        """Refuses requests addressed to another host name (DNS rebinding)."""
        if self.headers.get('Host', '') in self.own_hosts():
            return False
        self.send_json(403, {'error': 'request refused: unexpected Host header'})
        return True

    def body_length(self, maximum):
        """The Content-Length of a request body, or None after sending a refusal."""
        try:
            length = int(self.headers.get('Content-Length', 0))
        except ValueError:
            length = -1
        if length < 0:
            self.send_json(400, {'error': 'request refused: bad Content-Length'})
            return None
        if length > maximum:
            self.send_json(413, {'error': 'request too large'})
            return None
        return length

    def send(self, code, body, content_type):
        data = body if isinstance(body, bytes) else body.encode()
        self.send_response(code)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.end_headers()
        self.wfile.write(data)

    def send_json(self, code, obj):
        self.send(code, json.dumps(obj), 'application/json')

    def do_GET(self):
        if self.foreign_host():
            return
        url = urlparse(self.path)
        try:
            if url.path in STATIC:
                name, content_type = STATIC[url.path]
                self.send(200, (HERE / 'static' / name).read_bytes(), content_type)
            elif url.path == '/api/meta':
                self.send_json(200, self.program.meta())
            elif url.path == '/api/info':
                key = parse_qs(url.query).get('m', [''])[0]
                self.send_json(200, self.program.info(key))
            else:
                self.send(404, 'not found', 'text/plain')
        except ValueError as e:
            self.send_json(400, {'error': str(e)})

    def do_POST(self):
        if self.foreign_host():
            return
        if urlparse(self.path).path != '/api/run':
            return self.send(404, 'not found', 'text/plain')
        origin = self.headers.get('Origin')
        if origin is not None and origin not in {f'http://{h}' for h in self.own_hosts()}:
            return self.send_json(403, {'error': 'request refused: run requested by another web page'})
        if self.headers.get('Content-Type', '').split(';')[0].strip().lower() != 'application/json':
            return self.send_json(415, {'error': 'request refused: the body must be application/json'})
        length = self.body_length(MAX_BODY)
        if length is None:
            return
        try:
            request = json.loads(self.rfile.read(length) or b'{}')
            self.send_json(200, self.program.run(request))
        except (ValueError, json.JSONDecodeError) as e:
            self.send_json(400, {'error': str(e)})
        except subprocess.TimeoutExpired:
            self.send_json(504, {'error': f'the program did not finish within {TIMEOUT} s'})

def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--port', type=int, default=8765)
    parser.add_argument('--binary', default=str(DEFAULT_BINARY))
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()
    Handler.program = Program(args.binary)
    server = ThreadingHTTPServer(('127.0.0.1', args.port), Handler)
    url = f'http://127.0.0.1:{server.server_port}/'
    print(f'dovetail-auctions web interface (UNVERIFIED plumbing) at {url}')
    print(f'executable: {Handler.program.binary}\nsha256:     {Handler.program.sha256}')
    print('Press Ctrl+C to stop.')
    if not args.no_browser:
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass

if __name__ == '__main__':
    main()
