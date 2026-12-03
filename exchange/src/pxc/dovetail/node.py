"""Local node process management and exchange of signed public messages."""
from __future__ import annotations

import fcntl
import ipaddress
import os
import secrets
import select
import signal
import socket
import subprocess
import sys
import time
from pathlib import Path
from urllib.parse import urlsplit

import httpx2
from pydantic import Field

from .encoding import canonical, decode
from .errors import DovetailError, require
from .models import Contract, Digest, Name
from .store import atomic_write


class Empty(Contract):
    pass


class StartArgs(Contract):
    host: str = "127.0.0.1"
    port: int = Field(default=0, ge=0, le=65535)


class Peer(Contract):
    identity: Name
    url: str = Field(max_length=2048)


class SyncArgs(Contract):
    context: Digest
    peers: list[Peer] = Field(min_length=1, max_length=3)


class ExchangeArgs(Contract):
    context: Digest
    messages: list[dict] = Field(default_factory=list, max_length=16)


def process_identity(pid: int) -> dict:
    try:
        stat = Path(f"/proc/{pid}/stat").read_text()
        if stat[stat.rindex(")") + 2:].split()[0] == "Z":
            return {}
        return {"pid": pid, "start_ticks": stat[stat.rindex(")") + 2:].split()[19],
                "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip()}
    except (FileNotFoundError, ProcessLookupError):
        return {}


def node_status(home: Path) -> dict:
    path = home / "node.json"
    require(not path.is_symlink(), "unsafe_home", "Node state cannot be a symbolic link.")
    if not path.exists():
        return {"state": "stopped"}
    state = decode(path.read_bytes())
    actual = process_identity(state["pid"])
    running = bool(actual) and actual == state["process"]
    return {**state, "state": "running" if running else "stopped"}


def write_node_state(home: Path, actor: str, instance: str, host: str, port: int, repository: Path) -> None:
    from .verification import fingerprint

    pid = os.getpid()
    address = {"0.0.0.0": "127.0.0.1", "::": "::1"}.get(host, host)
    authority = f"[{address}]" if ":" in address else address
    atomic_write(home / "node.json", canonical({"pid": pid, "process": process_identity(pid), "instance": instance,
                 "identity": actor, "host": host, "port": port, "url": f"http://{authority}:{port}",
                 "repository": str(repository), "source_digest": fingerprint(repository)}))


def peer_url(url: str) -> str:
    parsed = urlsplit(url)
    require(parsed.scheme in {"http", "https"} and parsed.hostname and parsed.username is None
            and parsed.password is None and not parsed.query and not parsed.fragment and parsed.path in {"", "/"},
            "peer_url_invalid", "Peer URLs must be HTTP(S) origins without credentials, query parameters or paths.")
    return url.rstrip("/")


def get_json(client, method: str, url: str, payload: dict | None = None) -> dict:
    with client.stream(method, url, content=canonical(payload) if payload is not None else None,
                       headers={"Content-Type": "application/json"}) as response:
        require(response.status_code == 200, "peer_unavailable", "Peer rejected the request.", status=response.status_code)
        content = bytearray()
        for chunk in response.iter_bytes():
            content.extend(chunk)
            require(len(content) <= 262144, "peer_output_limit", "Peer response exceeds 256 KiB.")
        result = decode(bytes(content))
        require(isinstance(result, dict), "peer_response_invalid", "Peer returned a non-object response.")
        return result


def install(service) -> None:
    def status(_args):
        state = node_status(service.store.home)
        if state["state"] == "running":
            require(state["identity"] == service._actor(), "forbidden", "This Dovetail home already serves another identity.")
        return state

    def start(args: StartArgs):
        from .verification import fingerprint

        require(service.local_control, "local_control_required", "Start the node through the local Dovetail CLI or a local agent session.")
        actor = service._actor()
        try:
            host = ipaddress.IPv4Address(args.host)
        except ValueError:
            raise DovetailError("bind_address_invalid", "Choose an explicit IPv4 bind address.") from None
        require(host.is_loopback or str(host) == "0.0.0.0", "bind_address_invalid", "Bind to loopback or explicitly expose public peer transport on 0.0.0.0.")
        path = service.store.home / "node.lock"
        descriptor = os.open(path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        with os.fdopen(descriptor, "a+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            state = status(None)
            if state["state"] == "running":
                require(args.port in {0, state["port"]} and args.host == state["host"], "node_conflict",
                        "An existing node uses different bind settings; stop it explicitly before changing them.")
                require(state.get("repository") == str(service.repository)
                        and state.get("source_digest") == fingerprint(service.repository), "node_conflict",
                        "The running node uses a different checkout or source revision; stop and restart it explicitly.")
                return state
            instance = "node_" + secrets.token_hex(12)
            with socket.socket() as listener:
                listener.bind((args.host, args.port))
                listener.listen(128)
                port = listener.getsockname()[1]
                command = [sys.executable, "-m", "pxc.dovetail.cli", "--home", str(service.store.home), "--identity", actor,
                           "serve", "--host", args.host, "--port", str(port), "--fd", str(listener.fileno()), "--instance", instance]
                process = subprocess.Popen(command, pass_fds=(listener.fileno(),), stdin=subprocess.DEVNULL,
                                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True,
                                           env={**os.environ, "PXC_DOVETAIL_SOURCE": str(service.repository)})
                try:
                    deadline = time.monotonic() + 5
                    while time.monotonic() < deadline:
                        state = node_status(service.store.home)
                        if state.get("instance") == instance and state["state"] == "running":
                            try:
                                with httpx2.Client(timeout=0.2, trust_env=False) as client:
                                    health = get_json(client, "GET", state["url"] + "/health")
                                if health.get("instance") == instance and health.get("public_key") == service.keys.public(actor)["public_key"]:
                                    return state
                            except (httpx2.HTTPError, DovetailError):
                                pass
                        require(process.poll() is None, "node_start_failed", "The node exited during startup; inspect its local bounded log.")
                        time.sleep(0.05)
                    raise DovetailError("node_start_timeout", "Node startup exceeded five seconds.")
                except BaseException:
                    process.terminate()
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()
                    raise

    def stop(_args):
        require(service.local_control, "local_control_required", "Stop the node through the local Dovetail CLI.")
        state = status(None)
        if state["state"] == "running":
            require(state["pid"] != os.getpid(), "node_self_stop", "Use the local CLI to stop this server process.")
            require(process_identity(state["pid"]) == state["process"], "node_changed", "Node process identity changed before shutdown.")
            descriptor = os.pidfd_open(state["pid"])
            try:
                require(process_identity(state["pid"]) == state["process"], "node_changed", "Node process identity changed before shutdown.")
                signal.pidfd_send_signal(descriptor, signal.SIGTERM)
                stopped = bool(select.select([descriptor], [], [], 5)[0])
            finally:
                os.close(descriptor)
        else:
            stopped = True
        return {"state": "stopped" if stopped else "stopping", "signing_locks_retained": True}

    def sync(args: SyncArgs):
        from .voting_tools import session_node

        node = session_node(service, args.context)
        initial = node.status()
        outgoing = initial["ballots"] + initial["attestations"]
        if initial["certificate"]:
            outgoing.append(initial["certificate"])
        results = []
        with httpx2.Client(timeout=10, follow_redirects=False, trust_env=False) as client:
            for peer in args.peers:
                require(peer.identity in node.roster and peer.identity != service._actor(), "peer_unknown", "Peer must be another participant in the approved roster.")
                url = peer_url(peer.url) + "/v1/peer/" + args.context
                try:
                    received = get_json(client, "GET", url)
                    require(received.get("context") == args.context and received.get("identity") == peer.identity
                            and received.get("public_key") == node.roster[peer.identity],
                            "peer_identity_mismatch", "Peer does not match the authenticated roster and instance.")
                    require(isinstance(received.get("messages"), list) and len(received["messages"]) <= 16,
                            "peer_response_invalid", "Peer returned too many messages.")
                    accepted = [service.invoke("voting.receive", {"context": args.context, "message": message})
                                for message in received["messages"]]
                    posted = get_json(client, "POST", url, {"messages": outgoing})
                    results.append({"identity": peer.identity, "received": accepted, "sent": posted})
                except DovetailError as error:
                    results.append({"identity": peer.identity, "error": error.payload()})
                except httpx2.HTTPError:
                    results.append({"identity": peer.identity, "error": {"code": "peer_unavailable", "retryable": True}})
        return {"context": args.context, "peers": results, "status": node.status()}

    def exchange(args: ExchangeArgs):
        require(service.local_control, "local_control_required", "Relay public peer messages through the local operator session.")
        state = status(None)
        require(state["state"] == "running", "node_not_running", "Start this participant's node before relaying messages.")
        require(len(canonical(args.messages)) <= 262144, "message_limit", "A relay batch cannot exceed 256 KiB.")
        url = peer_url(state["url"]) + "/v1/peer/" + args.context
        try:
            with httpx2.Client(timeout=10, trust_env=False, follow_redirects=False) as client:
                public = get_json(client, "GET", url)
                require(public.get("identity") == service._actor() and public.get("context") == args.context
                        and public.get("public_key") == service.keys.public(service._actor())["public_key"],
                        "peer_identity_mismatch", "The local endpoint does not match this participant and session.")
                if args.messages:
                    public["delivery"] = get_json(client, "POST", url, {"messages": args.messages})
                return public
        except httpx2.HTTPError:
            raise DovetailError("peer_unavailable", "The local node endpoint could not complete the exchange.", retryable=True) from None

    for name, arguments, handler, summary, read_only in [
        ("node.start", StartArgs, start, "Run this participant's local Dovetail node; public peer messages remain signature-checked.", False),
        ("node.stop", Empty, stop, "Stop this node process while preserving deployment state and signing locks.", False),
        ("node.status", Empty, status, "Read this node's process identity, transport URL and lifecycle state.", True),
        ("node.sync", SyncArgs, sync, "Exchange and verify public signed messages with roster peers; transport errors do not imply agreement.", False),
        ("node.exchange", ExchangeArgs, exchange, "Read or deliver bounded public messages through this running node's HTTP endpoint; receivers independently verify signatures.", False),
    ]:
        service.register(name, arguments, handler, summary, read_only)
