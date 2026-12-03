"""A localhost observer owned by the terminal services process."""
from __future__ import annotations

import contextlib
import threading
from http.server import ThreadingHTTPServer

from pxc.dovetail.encoding import canonical
from pxc.dovetail.store import atomic_write

from .server import DIST, Viewer, make_handler


@contextlib.contextmanager
def observer(root, port):
    server = ThreadingHTTPServer(("127.0.0.1", port), make_handler(Viewer(root, audience=True)))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    value = {"url": f"http://127.0.0.1:{server.server_port}", "frontend_ready": (DIST / "index.html").is_file()}
    atomic_write(root / "observer.json", canonical(value))
    thread.start()
    try:
        yield value
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)
