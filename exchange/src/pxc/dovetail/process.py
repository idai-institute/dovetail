"""Bounded subprocess capture and cancellation without unbounded pipe buffers."""
from __future__ import annotations

import os
import selectors
import signal
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Callable

from .errors import DovetailError


def run(command: list[str], *, cwd: Path | None = None, environment: dict[str, str] | None = None,
        timeout: float = 600, output_limit: int = 1_048_576, input_data: bytes = b"",
        cancelled: Callable[[], bool] = lambda: False,
        on_output: Callable[[str, bytes], None] | None = None) -> dict:
    started = time.monotonic()
    streams = {"stdout": bytearray(), "stderr": bytearray()}
    with tempfile.TemporaryFile() as source, selectors.DefaultSelector() as selector:
        source.write(input_data)
        source.seek(0)
        process = subprocess.Popen(command, cwd=cwd, env=environment, stdin=source,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        try:
            for name, stream in (("stdout", process.stdout), ("stderr", process.stderr)):
                os.set_blocking(stream.fileno(), False)
                selector.register(stream, selectors.EVENT_READ, name)
            while selector.get_map() or process.poll() is None:
                if cancelled():
                    raise DovetailError("job_cancelled", "The operation was cancelled before producing complete evidence.")
                if time.monotonic() - started > timeout:
                    raise DovetailError("time_limit", "The operation exceeded its approved time budget.")
                for key, _event in selector.select(0.1):
                    chunk = os.read(key.fileobj.fileno(), 65536)
                    if not chunk:
                        selector.unregister(key.fileobj)
                        continue
                    streams[key.data].extend(chunk)
                    if sum(map(len, streams.values())) > output_limit:
                        raise DovetailError("output_limit", "The operation exceeded its output budget.",
                                            details={"maximum_bytes": output_limit, "observed_bytes": sum(map(len, streams.values()))})
                    if on_output is not None:
                        on_output(key.data, chunk)
            return {"returncode": process.wait(), "elapsed_seconds": time.monotonic() - started,
                    **{name: bytes(content).decode("utf-8", errors="replace") for name, content in streams.items()}}
        finally:
            # keep: descendants can retain pipes after the group leader exits.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            process.stdout.close()
            process.stderr.close()
