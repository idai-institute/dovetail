"""Private payload separation, signed query scope and approved field ceilings."""
from __future__ import annotations

from types import SimpleNamespace

import pytest
import httpx2

from pxc.dovetail import data_access
from pxc.dovetail.encoding import decode, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.service import Service


def call(service, tool, **arguments):
    value = service.invoke(tool, arguments)
    assert value["ok"], value
    return value["result"]


@pytest.fixture
def parties(tmp_path, monkeypatch):
    provider, client = Service(tmp_path / "provider", "alice"), Service(tmp_path / "client", "bob")
    roster = [{**call(provider, "identity.create", identity="alice"), "role": "provider"},
              {**call(client, "identity.create", identity="bob"), "role": "client"}]
    profile = call(provider, "profiles.show", profile="data-access-v1")
    project = call(provider, "project.create", project="dataset", goal="Read only names.", profile="data-access-v1",
                   participants=roster, parameters={"allowed_fields": ["name"], "max_rows": 1},
                   limits={"max_output_bytes": 1024}, accepted_assumptions=list(profile["assumptions"]))
    call(client, "project.import", **call(provider, "project.export", project="dataset"))
    release = SimpleNamespace(spec_digest=project["spec_digest"], candidate_digest="a" * 64)

    def oracle(operation, **arguments):
        assert operation == "project"
        return [[pair for pair in row if pair[0] in arguments["query"] and pair[0] in arguments["allowed"]]
                for row in arguments["data"]]

    monkeypatch.setattr(data_access, "active_runtime", lambda service, identity: (release, service._project(identity)[1], oracle))
    yield provider, client, release
    provider.close()
    client.close()


def request(client, release, dataset, fields):
    value = data_access.Request(project="dataset", spec_digest=release.spec_digest, candidate_digest=release.candidate_digest,
                               dataset=dataset, fields=fields, request_id="b" * 32, client="bob")
    signature = client.keys.sign("bob", "data-request", digest(value), release.spec_digest)
    return data_access.SignedRequest(request=value, signature=signature).model_dump(mode="json")


def test_private_rows_never_enter_exported_artifacts_and_retries_preserve_answers(parties):
    provider, client, release = parties
    hidden = "private-sentinel-never-exported"
    loaded = call(provider, "data.load", project="dataset", rows=[[["name", "Ada"], ["secret", hidden]]])
    payload = request(client, release, loaded["dataset"], ["name", "secret"])
    reply = call(provider, "data.respond", **payload)
    assert reply["response"]["rows"] == [[["name", "Ada"]]]
    assert call(provider, "data.respond", **payload) == reply
    assert hidden not in str(call(provider, "project.export", project="dataset"))
    assert hidden not in str(call(provider, "events.list", project="dataset"))
    assert all(hidden.encode() not in path.read_bytes() for path in provider.store.blobs.iterdir())
    path = provider.store.home / "private-data" / (loaded["dataset"] + ".json")
    assert path.stat().st_mode & 0o777 == 0o600
    call(provider, "data.forget", project="dataset", dataset=loaded["dataset"])
    assert not path.exists()
    assert provider.invoke("data.respond", payload)["error"]["code"] == "dataset_missing"


def test_only_the_approved_client_can_query_the_exact_deployment(parties):
    provider, client, release = parties
    loaded = call(provider, "data.load", project="dataset", rows=[[["name", "Ada"], ["secret", "hidden"]]])
    payload = request(client, release, loaded["dataset"], ["secret"])
    assert call(provider, "data.respond", **payload)["response"]["rows"] == [[]]
    payload["signature"]["signature"] = "00" * 64
    assert provider.invoke("data.respond", payload)["error"]["code"] == "invalid_signature"
    payload = request(client, release, loaded["dataset"], ["name"])
    payload["request"]["candidate_digest"] = "f" * 64
    assert provider.invoke("data.respond", payload)["error"]["code"] == "request_stale"
    assert client.invoke("data.load", {"project": "dataset", "rows": []})["error"]["code"] == "forbidden"


def test_private_queries_require_encrypted_remote_transport():
    assert data_access.secure_origin("http://127.0.0.1:1234")
    assert data_access.secure_origin("https://provider.example")
    with pytest.raises(DovetailError, match="HTTPS"):
        data_access.secure_origin("http://provider.example")


@pytest.mark.parametrize("rows,code", [([[], []], "row_limit"), ([[["name", "x" * 1200]]], "output_limit")])
def test_even_signed_provider_replies_must_respect_the_clients_budget(parties, monkeypatch, rows, code):
    provider, client, release = parties
    original_client = httpx2.Client

    def answer(incoming):
        request = data_access.SignedRequest.model_validate(decode(incoming.content)).request
        response = data_access.Response(request_digest=digest(request), spec_digest=release.spec_digest,
            candidate_digest=release.candidate_digest, dataset=request.dataset, provider="alice", rows=rows)
        signature = provider.keys.sign("alice", "data-response", digest(response), release.spec_digest)
        return httpx2.Response(200, json=data_access.SignedResponse(response=response, signature=signature).model_dump(mode="json"))

    monkeypatch.setattr(httpx2, "Client", lambda **kwargs: original_client(transport=httpx2.MockTransport(answer), **kwargs))
    result = client.invoke("data.query", {"project": "dataset", "dataset": "data_" + "a" * 32,
                                        "fields": ["name"], "provider_url": "https://provider.example"})
    assert result["error"]["code"] == code
