"""Private local datasets and authenticated projection requests to a trusted provider."""
from __future__ import annotations

import ipaddress
import os
import secrets
from typing import Annotated, Literal
from urllib.parse import urlsplit

import httpx2
from pydantic import Field

from .deployment import active_runtime
from .encoding import canonical, decode, digest
from .errors import DovetailError, require
from .identity import verify
from .models import Contract, Digest, Name, SignedRecord
from .node import peer_url
from .store import atomic_write

FieldName = Annotated[str, Field(min_length=1, max_length=128)]
Pair = Annotated[list[str], Field(min_length=2, max_length=2)]
DatasetId = Annotated[str, Field(pattern=r"^data_[a-f0-9]{32}$")]


class ProjectArgs(Contract):
    project: Name


class LoadArgs(ProjectArgs):
    rows: list[list[Pair]] = Field(max_length=100000)


class DatasetArgs(ProjectArgs):
    dataset: DatasetId


class QueryArgs(DatasetArgs):
    fields: list[FieldName] = Field(min_length=1, max_length=64)
    provider_url: str = Field(max_length=2048)
    request_id: str = Field(default_factory=lambda: secrets.token_hex(16), pattern=r"^[a-f0-9]{32}$")


class Request(Contract):
    schema_version: Literal["dovetail-data-request-v1"] = "dovetail-data-request-v1"
    project: Name
    spec_digest: Digest
    candidate_digest: Digest
    dataset: DatasetId
    fields: list[FieldName] = Field(min_length=1, max_length=64)
    request_id: str = Field(pattern=r"^[a-f0-9]{32}$")
    client: Name


class SignedRequest(Contract):
    request: Request
    signature: SignedRecord


class Response(Contract):
    request_digest: Digest
    spec_digest: Digest
    candidate_digest: Digest
    dataset: DatasetId
    provider: Name
    rows: list[list[Pair]]


class SignedResponse(Contract):
    response: Response
    signature: SignedRecord


def private_root(store):
    root = store.home / "private-data"
    require(not root.is_symlink(), "unsafe_home", "Private data storage cannot be a symbolic link.")
    root.mkdir(mode=0o700, exist_ok=True)
    return root


def participant(spec, role):
    return next(member.identity for member in spec.participants if member.role == role)


def secure_origin(url):
    origin = peer_url(url)
    parsed = urlsplit(origin)
    try:
        local = parsed.hostname == "localhost" or ipaddress.ip_address(parsed.hostname or "").is_loopback
    except ValueError:
        local = False
    require(parsed.scheme == "https" or local, "transport_insecure", "Private dataset queries require HTTPS or a loopback connection.")
    return origin


def install(service):
    def deployed(project, role):
        release, spec, core = active_runtime(service, project)
        require(spec.profile == "data-access-v1", "profile_mismatch", "This operation requires the private projection profile.")
        require(participant(spec, role) == service._actor(), "forbidden", "This identity does not have the required data-access role.")
        return release, spec, core

    def load(args):
        release, spec, _core = deployed(args.project, "provider")
        require(len(args.rows) <= spec.parameters["max_rows"], "row_limit", "Dataset exceeds the approved row budget.")
        content = canonical({"project": args.project, "spec_digest": release.spec_digest,
                             "candidate_digest": release.candidate_digest, "rows": args.rows})
        require(len(content) <= min(1_000_000, spec.limits.max_input_bytes), "input_limit", "Private dataset exceeds its input budget.")
        root = private_root(service.store)
        identity = "data_" + secrets.token_hex(16)
        with service.store.transaction():
            require(len(list(root.glob("data_*.json"))) < 32, "dataset_limit", "This node retains at most 32 private datasets; explicitly forget one before adding another.")
            atomic_write(root / (identity + ".json"), content)
            service.store.event(args.project, "data.loaded", identity, {"provider": service._actor()})
        return {"dataset": identity, "spec_digest": release.spec_digest, "candidate_digest": release.candidate_digest,
                "provider": service._actor(), "stored_in_public_artifacts": False,
                "boundary": "The provider is the trusted executor and can read the complete local dataset."}

    def dataset_file(args):
        path = private_root(service.store) / (args.dataset + ".json")
        require(path.is_file() and not path.is_symlink(), "dataset_missing", "This private dataset is not available on the provider.")
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as handle:
            raw = handle.read(1_000_001)
        require(len(raw) <= 1_000_000, "input_limit", "Stored private dataset exceeds its limit.")
        value = decode(raw)
        require(value["project"] == args.project, "dataset_scope_mismatch", "Dataset belongs to another project.")
        return path, value

    def forget(args):
        _row, spec = service._project(args.project)
        require(spec.profile == "data-access-v1" and participant(spec, "provider") == service._actor(),
                "forbidden", "Only the provider can forget its private dataset.")
        path, _value = dataset_file(args)
        path.unlink()
        directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        service.store.event(args.project, "data.forgotten", args.dataset, {})
        return {"dataset": args.dataset, "state": "forgotten", "boundary": "This removes Dovetail's local file; it does not erase external backups or prior approved replies."}

    def respond(args: SignedRequest):
        request = args.request
        release, spec, core = deployed(request.project, "provider")
        require(request.spec_digest == release.spec_digest and request.candidate_digest == release.candidate_digest,
                "request_stale", "Request belongs to a different approved specification or candidate.")
        require(request.client == participant(spec, "client") and args.signature.signer == request.client,
                "forbidden", "Only the approved client can request a projection.")
        verify(args.signature, purpose="data-request", subject=digest(request), context=release.spec_digest,
               trusted_keys=service._roster(spec))
        _path, data = dataset_file(DatasetArgs(project=request.project, dataset=request.dataset))
        require(data["spec_digest"] == release.spec_digest and data["candidate_digest"] == release.candidate_digest,
                "dataset_stale", "Dataset was loaded for an earlier approval; explicitly load it under the new requirements.")
        rows = core("project", allowed=spec.parameters["allowed_fields"], query=request.fields, data=data["rows"])
        value = Response(request_digest=digest(request), spec_digest=release.spec_digest,
                         candidate_digest=release.candidate_digest, dataset=request.dataset, provider=service._actor(), rows=rows)
        require(len(canonical(value)) <= min(1_048_576, spec.limits.max_output_bytes), "output_limit", "Projection response exceeds the approved output limit.")
        signature = service.keys.sign(service._actor(), "data-response", digest(value), release.spec_digest)
        return SignedResponse(response=value, signature=signature).model_dump(mode="json")

    def query(args):
        release, spec, _core = deployed(args.project, "client")
        origin = secure_origin(args.provider_url)
        request = Request(project=args.project, spec_digest=release.spec_digest, candidate_digest=release.candidate_digest,
                          dataset=args.dataset, fields=args.fields, request_id=args.request_id, client=service._actor())
        signature = service.keys.sign(service._actor(), "data-request", digest(request), release.spec_digest)
        payload = SignedRequest(request=request, signature=signature)
        try:
            with httpx2.Client(timeout=15, follow_redirects=False, trust_env=False) as client:
                with client.stream("POST", origin + "/v1/data", content=canonical(payload), headers={"Content-Type": "application/json"}) as response:
                    require(response.status_code == 200, "provider_unavailable", "Provider rejected the request.", status=response.status_code)
                    content = bytearray()
                    for chunk in response.iter_bytes():
                        content.extend(chunk)
                        require(len(content) <= min(1_100_000, spec.limits.max_output_bytes + 4096),
                                "output_limit", "Provider response exceeds its transport or approved output limit.")
        except httpx2.HTTPError as error:
            raise DovetailError("provider_unavailable", "Provider connection failed or timed out.", retryable=True) from error
        reply = SignedResponse.model_validate(decode(bytes(content)))
        require(len(canonical(reply.response)) <= spec.limits.max_output_bytes,
                "output_limit", "Provider response exceeds the approved output budget.")
        require(len(reply.response.rows) <= spec.parameters["max_rows"], "row_limit", "Provider response exceeds the approved row budget.")
        require(reply.response.request_digest == digest(request) and reply.response.spec_digest == release.spec_digest
                and reply.response.candidate_digest == release.candidate_digest and reply.response.dataset == args.dataset
                and reply.response.provider == participant(spec, "provider") and reply.signature.signer == reply.response.provider,
                "reply_scope_mismatch", "Response does not match this exact request and trusted provider.")
        verify(reply.signature, purpose="data-response", subject=digest(reply.response), context=release.spec_digest,
               trusted_keys=service._roster(spec))
        require(all(pair[0] in args.fields and pair[0] in spec.parameters["allowed_fields"] for row in reply.response.rows for pair in row),
                "field_ceiling_violated", "Provider returned a field outside the approved query.")
        return {"request": request.model_dump(mode="json"), **reply.model_dump(mode="json"),
                "boundary": "The signed response authenticates the approved provider. It is not a zero-knowledge proof or remote software attestation."}

    for name, arguments, handler, summary in (
        ("data.load", LoadArgs, load, "Keep a private dataset on the trusted provider; never put its rows or content hash in public artifacts."),
        ("data.query", QueryArgs, query, "Request an approved field projection over HTTPS or loopback and verify the provider's scoped signature."),
        ("data.respond", SignedRequest, respond, "Verify a client's exact signed request and execute the locally verified projection core."),
        ("data.forget", DatasetArgs, forget, "Delete a private local dataset; earlier approved replies and external backups remain outside this action."),
    ):
        service.register(name, arguments, handler, summary)
