#!/usr/bin/env python3
"""Serve the local proof explorer and read-only, allowlisted source evidence."""
import argparse
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
SOURCE_DIRS = {'Dovetail', 'audits', 'docs', 'scripts', 'tests'}
SOURCE_SUFFIXES = {'.lean', '.md', '.py', '.json', '.log'}


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(SITE), **kwargs)

    def do_GET(self):
        self.send_content(False)

    def do_HEAD(self):
        self.send_content(True)

    def send_content(self, head):
        path = unquote(urlsplit(self.path).path)
        if path.startswith('/source/'):
            relative = Path(path.removeprefix('/source/'))
            target = (ROOT / relative).resolve()
            if (not relative.parts or relative.parts[0] not in SOURCE_DIRS
                    or '..' in relative.parts or not target.is_relative_to(ROOT)
                    or target.suffix not in SOURCE_SUFFIXES):
                self.send_error(404)
                return
            content_type = 'text/plain; charset=utf-8'
        else:
            relative = path.lstrip('/') or 'index.html'
            if relative not in {'index.html', 'app.js', 'data.js', 'models.mjs', 'styles.css'}:
                self.send_error(404)
                return
            target = SITE / relative
            content_type = ('text/javascript' if target.suffix in {'.js', '.mjs'}
                            else self.guess_type(str(target))) + '; charset=utf-8'
        if not target.is_file():
            self.send_error(404)
            return
        content = target.read_bytes()
        self.send_response(200)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(content)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Content-Security-Policy', "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; frame-ancestors 'none'; base-uri 'none'")
        self.end_headers()
        if not head:
            self.wfile.write(content)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=8765)
    parser.add_argument('--bind', default='127.0.0.1')
    args = parser.parse_args()
    server = ThreadingHTTPServer((args.bind, args.port), Handler)
    print(f'Dovetail proof explorer: http://{args.bind}:{args.port}', flush=True)
    server.serve_forever()
