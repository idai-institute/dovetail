"""Read-only presentation of a demo snapshot; never opens participant stores or keys."""
from __future__ import annotations

from pathlib import Path

from fastapi import FastAPI, HTTPException
from fastapi.responses import HTMLResponse, JSONResponse

from .encoding import decode


def create_app(snapshot: Path) -> FastAPI:
    app = FastAPI(docs_url=None, redoc_url=None, openapi_url=None)

    @app.middleware("http")
    async def headers(request, call_next):
        response = await call_next(request)
        response.headers.update({"Cache-Control": "no-store", "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "no-referrer", "Content-Security-Policy": "default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'"})
        return response

    @app.get("/")
    def index():
        return HTMLResponse(Path(__file__).with_name("demo.html").read_text())

    @app.get("/demo.js")
    def script():
        from fastapi.responses import Response
        return Response(Path(__file__).with_name("demo.js").read_text(), media_type="text/javascript")

    @app.get("/demo.css")
    def style():
        from fastapi.responses import Response
        return Response(Path(__file__).with_name("demo.css").read_text(), media_type="text/css")

    @app.get("/status")
    def status():
        if snapshot.is_symlink() or not snapshot.is_file():
            raise HTTPException(503, "The demo has no recorded snapshot yet.")
        return JSONResponse(decode(snapshot.read_bytes()))

    return app
