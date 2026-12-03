"""The provider's MCP tools in the A2A arms (stdio server).

    read_dataset()                 the provider's own rows (it is the data owner)
    propose_program(source, ...)   program arm: register a program with the trusted executor; the
                                   proposal (source + sha256) is attached to the next A2A reply

Env: PXB_DATASET (path), PXB_EXECUTOR_URL, PXB_OUT, PXB_ARM.
"""
from __future__ import annotations

import json
import os
import time
from pathlib import Path

import httpx
from mcp.server.mcpserver import MCPServer

OUT = Path(os.environ["PXB_OUT"])
ARM = os.environ.get("PXB_ARM", "nl")
mcp = MCPServer("data")


def _log(record: dict) -> None:
    with (OUT / "provider_tools.jsonl").open("a") as handle:
        handle.write(json.dumps({"t": time.time(), **record}) + "\n")


@mcp.tool()
def read_dataset() -> str:
    """Return your HR dataset (JSON list of rows with string fields name, dept, level, salary)."""
    _log({"tool": "read_dataset"})
    return Path(os.environ["PXB_DATASET"]).read_text()


if ARM == "program":
    @mcp.tool()
    async def propose_program(source: str, summary: str = "") -> str:
        """Propose a Python program to alice. It must define `answer(rows: list[dict], query: str)` returning
        JSON-serializable data. The trusted executor runs exactly the program alice accepts (by sha256) on your
        dataset and returns its output to her only. Returns the program's sha256."""
        async with httpx.AsyncClient(timeout=30) as http:
            response = await http.post(os.environ["PXB_EXECUTOR_URL"] + "/register",
                                       json={"source": source, "summary": summary})
        _log({"tool": "propose_program", "summary": summary, "result": response.text})
        return response.text


if __name__ == "__main__":
    mcp.run("stdio")
