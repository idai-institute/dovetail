import argparse
import asyncio
import json
from pathlib import Path

import pytest
import uvicorn

from pxc.core.hosting import Mounted, build_app
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.library.catalog import load_catalog
from pxc.library.cli import register
from pxc.library.render import instantiate
from pxc.library.server import build_server, trusted_package_sha256

CATALOG = Path(__file__).resolve().parents[2] / "library" / "catalog"
NEG = "ng_0123456789ab"
TOOLS = {"library_info", "library_search", "library_get", "library_properties", "library_instantiate",
         "library_submit", "library_submission"}


def main(argv: list[str]) -> int:
    """Only the library's subcommands, so other areas' CLIs cannot break these tests."""
    parser = argparse.ArgumentParser(prog="pxc")
    register(parser.add_subparsers(dest="command", required=True))
    args = parser.parse_args(argv)
    return int(args.func(args) or 0)


@pytest.fixture
def toy_catalog(tmp_path: Path, toy_entry) -> Path:
    (tmp_path / "toy-projection.json").write_text(json.dumps(toy_entry()))
    return tmp_path


async def test_mcp_tools_on_real_catalog():
    catalog = load_catalog(CATALOG)
    async with McpClient(build_server(CATALOG, "lib-x")) as client:
        assert set(await client.tool_names()) == TOOLS
        info = await client.call("library_info")
        assert info["library_id"] == "lib-x" and info["entries"] == len(catalog)
        assert info["entry_ids"] == sorted(catalog)

        found = (await client.call("library_search", family="auction"))["entries"]
        assert [e["entry_id"] for e in found] == ["auction/sealed"]
        assert set(found[0]) >= {"entry_id", "title", "family", "english", "properties", "has_reference",
                                 "cost"}
        assert found[0]["has_reference"] is True and found[0]["kind"] == "template"
        assert found[0]["template_kind"] == "certified" and "Not machine-checked" in found[0]["status_label"]
        hits = (await client.call("library_search", query="Byzantine AGREEMENT"))["entries"]
        assert {"broadcast/reliable", "consensus/quorum-commit"} <= {e["entry_id"] for e in hits}
        assert (await client.call("library_search", query="no-such-word-zzz"))["entries"] == []
        assert len((await client.call("library_search"))["entries"]) == len(catalog)

        got = await client.call("library_get", entry_id="survey/randomized-response")
        assert got == catalog["survey/randomized-response"].model_dump(mode="json")
        with pytest.raises(ToolCallError, match="unknown entry"):
            await client.call("library_get", entry_id="nope/none")

        props = (await client.call("library_properties"))["properties"]
        assert len(props) >= 40 and set(props[0]) >= {"name", "lean", "module", "meaning", "scope"}
        privacy = (await client.call("library_properties", family="privacy"))["properties"]
        assert privacy and len(privacy) < len(props)

        got = await client.call("library_instantiate", entry_id="survey/randomized-response", params={},
                                client="alice", neg_id=NEG, spec_version=1, provider="bob", round=1)
        local = instantiate(catalog["survey/randomized-response"], {}, "alice", NEG, 1, "bob", 1, "lib-x")
        assert got == local.model_dump(mode="json")
        assert got["package_sha256"] == trusted_package_sha256(
            catalog["survey/randomized-response"], {}, "alice", NEG, 1, "bob", 1, library_id="lib-x")
        spec_only = await client.call("library_instantiate", entry_id="bitcoin/consensus", params={},
                                      client="alice", neg_id=NEG)
        assert spec_only["package"] is None and spec_only["package_sha256"] is None


async def test_mcp_instantiate_errors(toy_catalog: Path):
    async with McpClient(build_server(toy_catalog)) as client:
        ok = await client.call("library_instantiate", entry_id="toy/projection",
                               params={"label": "x", "fields": ["age"]}, client="alice", neg_id=NEG,
                               provider="bob", round=2)
        assert ok["spec_source"]["library"]["library_id"] == "pxc-library"
        assert ok["package"]["entrypoint"].endswith("R2Exec.lean")
        for bad in [dict(params={"fields": ["age"]}), dict(params={"label": "x", "fields": ["ssn"]}),
                    dict(params={"label": "x", "fields": ["age"]}, neg_id="ng_bad"),
                    dict(params={"label": "x", "fields": ["age"]}, client="Alice"),
                    dict(params={"label": "x", "fields": ["age"]}, provider="bob")]:
            args = dict(entry_id="toy/projection", client="alice", neg_id=NEG) | bad
            with pytest.raises(ToolCallError):
                await client.call("library_instantiate", **args)


async def test_hosted_library_endpoint(unused_tcp_port: int):
    app = build_app([Mounted("/library", build_server(CATALOG))])
    server = uvicorn.Server(uvicorn.Config(app, host="127.0.0.1", port=unused_tcp_port, log_level="warning"))
    task = asyncio.create_task(server.serve())
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        async with McpClient(f"http://127.0.0.1:{unused_tcp_port}/library/mcp") as client:
            assert (await client.call("library_info"))["library_id"] == "pxc-library"
    finally:
        server.should_exit = True
        await task


def test_cli_list_show_instantiate(tmp_path: Path, capsys):
    assert main(["library", "list", "--catalog", str(CATALOG)]) == 0
    assert "survey/randomized-response" in capsys.readouterr().out
    assert main(["library", "show", "auction/sealed", "--catalog", str(CATALOG)]) == 0
    assert json.loads(capsys.readouterr().out)["entry_id"] == "auction/sealed"
    assert main(["library", "show", "nope/none", "--catalog", str(CATALOG)]) == 2
    assert main(["library", "properties", "--family", "privacy"]) == 0
    assert "Dovetail.Properties.DifferentialPrivacy" in capsys.readouterr().out

    out = tmp_path / "out"
    assert main(["library", "instantiate", "survey/randomized-response", "--catalog", str(CATALOG),
                 "--client", "alice", "--neg", NEG, "--provider", "bob", "--round", "1",
                 "--out", str(out)]) == 0
    summary = json.loads(capsys.readouterr().out)
    written = json.loads((out / "instantiation.json").read_text())
    assert summary["package_sha256"] == written["package_sha256"]
    for rel in summary["files"]:
        assert (out / rel).is_file()
    assert json.loads((out / "manifest.json").read_text())["schema"] == "dovetail-verification-v1"
    assert main(["library", "instantiate", "survey/randomized-response", "--catalog", str(CATALOG),
                 "--client", "alice", "--neg", "bad", "--params", "{}"]) == 2
    assert main(["library", "list", "--catalog", str(tmp_path / "missing")]) == 2
