"""`/try`: the hosted no-Lean client's curl API answers with what happened and the requests that fit next."""
from typing import Any

from gateway_world import SURVEY, World, call
from starlette.applications import Starlette
from starlette.testclient import TestClient

from pxc.host.trial import Trial, build_routes, origin


def client_for(world: World) -> tuple[TestClient, Any]:
    bob = world.party("bob", "provider", library=True, trusted_libraries=["pxc-library"])
    gw = world.party("client", "client", library=True, catalog=True, trusted_libraries=["pxc-library"], lean="none")
    trial = Trial(gw.config, "bob", base_url="https://demo.example", gateway=gw)
    return TestClient(Starlette(routes=build_routes(trial))), bob


def urls(answer: dict[str, Any]) -> list[str]:
    return [f"{step['method']} {step['url']}" for step in answer["next"]]


async def test_curl_flow_says_what_comes_next(world: World):
    http, bob = client_for(world)
    await call(bob, "publish_card", display_name="Bob")

    started = http.post("/negotiations", json={"protocol": SURVEY, "params": {}, "request": "a survey"})
    assert started.status_code == 200, started.text
    neg_id = started.json()["neg_id"]
    assert started.json()["state"] == "posed"
    assert urls(started.json()) == [f"GET https://demo.example/try/negotiations/{neg_id}?wait=30"]

    early = http.post(f"/negotiations/{neg_id}/accept")
    assert early.status_code == 400 and "no proposal" in early.json()["error"]
    assert urls(early.json()) == [f"GET https://demo.example/try/negotiations/{neg_id}"]

    await call(bob, "propose_library", neg_id=neg_id)
    proposed = http.get(f"/negotiations/{neg_id}").json()
    assert proposed["state"] == "proposed" and proposed["protocol"]["entry_id"] == SURVEY
    assert f"POST https://demo.example/try/negotiations/{neg_id}/accept" in urls(proposed)

    accepted = http.post(f"/negotiations/{neg_id}/accept").json()
    assert accepted["state"] == "accepted" and accepted["check"]["receipt"]["kind"] == "library-trust"
    assert not any(s["url"].endswith("/runs") for s in accepted["next"])
    assert "nothing to run" in accepted["next"][0]["does"]
    assert accepted["next"][0]["curl"].startswith("curl -s -X POST https://demo.example/try/negotiations/")


def test_bad_body_is_explained(world: World):
    http, _ = client_for(world)
    answer = http.post("/negotiations", content=b"[1, 2]", headers={"content-type": "application/json"})
    assert answer.status_code == 400 and "JSON object" in answer.json()["error"]
    assert urls(answer.json()) == ["GET https://demo.example/try"]


def test_origin():
    assert origin("https://idai.tail73d307.ts.net/exchange/mcp") == "https://idai.tail73d307.ts.net"
