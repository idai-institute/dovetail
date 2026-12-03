#!/usr/bin/env python3
"""Local web demo of the compiled Rust auction; no Lean build or web dependencies.

The HTTP layer accepts only four bids and four private values. Protocol execution
stays in run_rust_machine: five native processes communicating over loopback TCP.
This development server binds only to localhost and is not a deployment service.
"""
import argparse
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from run_rust_machine import run
from rust_machine import ROOT, compile_source

ASSETS = ROOT / 'rust/web'
EXAMPLES = ROOT / 'rust/examples'
ROUTES = {
    '/': (ASSETS / 'index.html', 'text/html; charset=utf-8'),
    '/auction.js': (ASSETS / 'auction.js', 'text/javascript; charset=utf-8'),
    '/execution.js': (ASSETS / 'execution.js', 'text/javascript; charset=utf-8'),
    '/style.css': (ASSETS / 'style.css', 'text/css; charset=utf-8'),
    '/auction.rs': (EXAMPLES / 'auction.rs', 'text/plain; charset=utf-8'),
    '/claims.json': (EXAMPLES / 'auction-claims.json', 'application/json'),
}


def execute_auction(binary, payload):
    """Validate the UI request and decode the result returned by all Rust nodes."""
    if not isinstance(payload, dict) or set(payload) != {'bids', 'values'}:
        raise ValueError('Supply exactly bids and values.')
    for key, maximum in [('bids', 4), ('values', 3)]:
        items = payload[key]
        if (not isinstance(items, list) or len(items) != 4 or
                any(type(x) is not int or not 0 <= x <= maximum for x in items)):
            raise ValueError(f'{key} must contain four integers from 0 to {maximum}.')
    spec = json.loads((EXAMPLES / 'auction.json').read_text())
    for node, bid in zip(spec['nodes'][1:], payload['bids']):
        node['args'][1] = bid
    trace = run(binary, spec, tcp=True, timeout=5)
    completions = [e for e in trace['events'] if e['kind'] == 'complete']
    if (trace['faults'] or len(completions) != 5 or
            {e['node'] for e in completions} != set(range(5)) or
            any(e['status']['kind'] != 'returned' for e in completions)):
        raise RuntimeError('A Rust node failed to return a settlement.')
    outcomes = {e['status']['value'] for e in completions}
    if len(outcomes) != 1:
        raise RuntimeError('The Rust nodes returned different settlements.')
    encoded = outcomes.pop()
    emitted = [e['value'] for e in trace['events'] if e['kind'] == 'emitted']
    if encoded == 16:
        if emitted:
            raise RuntimeError('An aborted auction unexpectedly emitted a settlement.')
        settlement = {'status': 'aborted', 'winner': None, 'price': None, 'utilities': [0] * 4}
    elif 0 <= encoded < 16 and emitted == [encoded]:
        winner, price = divmod(encoded, 4)
        settlement = {'status': 'settled', 'winner': winner, 'price': price,
                      'utilities': [value - price if i == winner else 0
                                    for i, value in enumerate(payload['values'])]}
    else:
        raise RuntimeError('Unexpected settlement from the Rust auction.')
    return {**payload, 'settlement': settlement, 'trace': trace}


def make_server(binary, port=8765):
    class Handler(BaseHTTPRequestHandler):
        def setup(self):
            super().setup()
            self.connection.settimeout(10)

        def respond(self, status, body, content_type='application/json'):
            data = body if isinstance(body, bytes) else json.dumps(body).encode()
            self.send_response(status)
            self.send_header('Content-Type', content_type)
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'no-store')
            self.send_header('X-Content-Type-Options', 'nosniff')
            self.send_header('Content-Security-Policy', "default-src 'self'; object-src 'none'; frame-ancestors 'none'")
            self.end_headers()
            self.wfile.write(data)

        def local_request(self):
            authority = f'127.0.0.1:{self.server.server_port}'
            if (self.headers.get('Host') != authority or
                    self.headers.get('Origin') not in (None, 'http://' + authority)):
                self.respond(403, {'error': 'Open this demo through its printed localhost URL.'})
                return False
            return True

        def do_GET(self):
            if not self.local_request():
                return
            asset = ROUTES.get(self.path)
            if asset is None:
                self.respond(404, {'error': 'Not found.'})
            else:
                path, content_type = asset
                self.respond(200, path.read_bytes(), content_type)

        def do_POST(self):
            if not self.local_request():
                return
            if self.path != '/api/auction':
                self.respond(404, {'error': 'Not found.'})
                return
            try:
                if self.headers.get_content_type() != 'application/json':
                    raise ValueError('Use application/json.')
                length = int(self.headers.get('Content-Length', '0'))
                if self.headers.get('Transfer-Encoding') or not 0 < length <= 1024:
                    raise ValueError('A JSON body of at most 1024 bytes is required.')
                payload = json.loads(self.rfile.read(length))
                result = execute_auction(binary, payload)
            except (ValueError, UnicodeError) as error:
                self.respond(400, {'error': str(error)})
            except TimeoutError:
                self.respond(504, {'error': 'The native protocol run timed out. Try again.'})
            except (RuntimeError, OSError) as error:
                print(f'Native run failed: {error}', file=sys.stderr)
                self.respond(500, {'error': 'Native execution failed; see the server log.'})
            else:
                self.respond(200, result)

    # keep: Serial runs avoid overlapping process groups and keep the demo predictable.
    return HTTPServer(('127.0.0.1', port), Handler)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=8765, help='Local HTTP port; 0 selects a free port')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='dovetail-auction-web-') as directory:
        output = Path(directory) / 'build'
        print('Compiling rust/examples/auction.rs with the pinned Rust compiler…', flush=True)
        try:
            report = compile_source(argparse.Namespace(command='build', source=EXAMPLES / 'auction.rs',
                out=output, claims=None, timeout=300))
            if report['status'] != 'compiled':
                raise RuntimeError(report.get('reason', report['status']))
            with make_server(output / 'node', args.port) as server:
                print(f'Auction demo: http://127.0.0.1:{server.server_port}', flush=True)
                print('Each run starts five native Rust nodes over loopback TCP. Ctrl+C stops the demo.', flush=True)
                server.serve_forever()
        except KeyboardInterrupt:
            pass
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
            parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
