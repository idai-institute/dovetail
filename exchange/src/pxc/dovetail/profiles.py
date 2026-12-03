"""Reviewed runtime families, explicit assumptions and typed parameter boundaries."""
from __future__ import annotations

from typing import Any, Literal

from pydantic import Field, model_validator

from .errors import DovetailError, require
from .encoding import digest
from .models import Contract, Profile, ProjectSpec


class VotingParameters(Contract):
    choices: list[str] = Field(default_factory=lambda: ["no", "yes"], min_length=2, max_length=16)
    round: int = Field(default=0, ge=0, le=2**32 - 1)
    tie_break: Literal["first-choice"] = "first-choice"

    @model_validator(mode="after")
    def unique_choices(self) -> VotingParameters:
        if len(set(self.choices)) != len(self.choices) or any(not v or len(v) > 128 for v in self.choices):
            raise ValueError("choices must be unique nonempty strings of at most 128 characters")
        return self


class ConsensusParameters(Contract):
    nodes: int = Field(default=4, ge=2, le=7)
    faulty: int = Field(default=1, ge=0, le=3)
    quorum: int = Field(default=3, ge=1, le=7)
    values: int = Field(default=2, ge=2, le=3)
    max_states: int = Field(default=100000, ge=10, le=1000000)

    @model_validator(mode="after")
    def possible_population(self) -> ConsensusParameters:
        if self.faulty >= self.nodes or self.quorum > self.nodes:
            raise ValueError("faulty < nodes and quorum <= nodes are required")
        return self


class EthereumParameters(VotingParameters):
    chain_id: Literal[31337, 11155111] = 31337
    confirmations: int = Field(default=2, ge=1, le=128)
    max_gas: int = Field(default=2_000_000, ge=21_000, le=5_000_000)
    max_fee_gwei: int = Field(default=10, ge=1, le=100)
    accounts: dict[str, str] = Field(default_factory=dict)
    rpc_url: str | None = Field(default=None, max_length=2048)

    @model_validator(mode="after")
    def chain_configuration(self):
        from eth_utils import is_address, to_checksum_address
        from .ethereum_rpc import SEPOLIA_RPC, endpoint

        if any(not is_address(address) for address in self.accounts.values()):
            raise ValueError("each Ethereum participant needs a valid address")
        object.__setattr__(self, "accounts", {name: to_checksum_address(address) for name, address in self.accounts.items()})
        if len(set(self.accounts.values())) != len(self.accounts):
            raise ValueError("Ethereum accounts must be distinct")
        object.__setattr__(self, "rpc_url", endpoint(self.rpc_url or (SEPOLIA_RPC if self.chain_id == 11155111 else "http://127.0.0.1:8545")))
        return self


class EthereumVerifiedParameters(EthereumParameters):
    chain_id: Literal[31337, 11155111] = 31337
    fork: Literal["prague", "osaka", "bpo1", "bpo2", "amsterdam"] = "amsterdam"
    max_gas: int = Field(default=5_000_000, ge=1_022_088, le=5_000_000)

    @model_validator(mode="before")
    @classmethod
    def strict_rpc_default(cls, value):
        if isinstance(value, dict) and value.get("chain_id") == 11155111 and not value.get("rpc_url"):
            return {**value, "rpc_url": "https://sepolia.gateway.tenderly.co"}
        return value

    @model_validator(mode="after")
    def nonzero_accounts(self):
        if self.chain_id == 11155111 and self.fork != "amsterdam":
            raise ValueError("Current Sepolia requires the Amsterdam proof profile")
        if any(int(address, 16) == 0 for address in self.accounts.values()):
            raise ValueError("The proved contract requires nonzero participant addresses")
        return self


PROVED_ETHEREUM_PROFILES = {"ethereum-ballot-v2", "ethereum-ballot-cached-v1"}
ETHEREUM_PROFILES = {"ethereum-ballot-v1", *PROVED_ETHEREUM_PROFILES}


class EthereumCachedParameters(EthereumVerifiedParameters):
    chain_id: Literal[31337] = 31337


class DataAccessParameters(Contract):
    allowed_fields: list[str] = Field(min_length=1, max_length=64)
    max_rows: int = Field(default=1000, ge=1, le=100000)

    @model_validator(mode="after")
    def distinct_fields(self) -> DataAccessParameters:
        if len(set(self.allowed_fields)) != len(self.allowed_fields) or any(
                not name or len(name) > 128 for name in self.allowed_fields):
            raise ValueError("allowed_fields must be unique nonempty names of at most 128 characters")
        return self


PARAMETERS: dict[str, type[Contract]] = {
    "voting-unanimous-v1": VotingParameters,
    "consensus-research-v1": ConsensusParameters,
    "ethereum-ballot-v1": EthereumParameters,
    "ethereum-ballot-v2": EthereumVerifiedParameters,
    "ethereum-ballot-cached-v1": EthereumCachedParameters,
    "data-access-v1": DataAccessParameters,
}

COMMON = {
    "local-verifier-trusted": "Each participant trusts its own Dovetail verifier, runtime, OS and compiler toolchain.",
    "roster-authenticated": "Participants agree on the roster and authenticate its public keys independently.",
    "hash-collision-resistance": "The cryptographic hashes identifying artifacts, messages and chain objects resist collisions.",
    "signing-keys-private": "Each private signing key is accessible only to its authorized operator and trusted local software.",
}
VOTING = {
    **COMMON,
    "signature-unforgeability": "Ed25519 signatures cannot be forged without the participant's private key.",
    "one-honest-lock": "At least one participant preserves its durable lock and never attests two tallies in one instance.",
    "delivery-for-progress": "Completion requires every participant's cooperation and eventual delivery; withholding can stop progress.",
}


def catalog() -> dict[str, Profile]:
    definitions = [
        Profile(id="voting-unanimous-v1", title="Three-party certified public ballot",
                description="Each participant casts a public ballot, independently checks the tally and signs the same "
                            "ballot-set digest. A result needs all three attestations.",
                assumptions=VOTING,
                guarantees={"complete-roster": "A certificate contains one signed ballot from each participant.",
                            "correct-tally": "The declared result equals the executable plurality tally with fixed tie breaking.",
                            "agreement": "Two certified results cannot disagree if one attesting participant preserves its lock."},
                boundaries=["Ballots are public.", "A withholding participant can prevent completion.",
                            "Peer software is allowed to deviate; a claimed software version is not remote attestation."],
                parameters_schema=VotingParameters.model_json_schema(), minimum_participants=3, maximum_participants=3,
                deployment_target="local-node", required_axes=["kernel", "implementation", "protocol-tests"],
                implementation_version="1"),
        Profile(id="consensus-research-v1", title="Consensus design and counterexample workbench",
                description="Compare quorum-based agreement candidates, explore Byzantine equivocation and check new Lean claims.",
                assumptions={**COMMON, "fixed-membership": "The committee and faulty-set bound are fixed for one experiment.",
                             "honest-single-vote": "Honest participants endorse at most one value in an experiment."},
                guarantees={"quorum-intersection": "The certificate safety condition is 2*quorum > nodes + faulty.",
                            "counterexamples": "Failed configurations return two concrete conflicting signer sets."},
                boundaries=["Finite exploration is not a universal consensus proof.",
                            "Quorum intersection alone does not prove a complete consensus protocol or liveness.",
                            "Experimental candidates cannot be deployed by this research profile."],
                parameters_schema=ConsensusParameters.model_json_schema(), minimum_participants=1, maximum_participants=32,
                deployment_target="research-only", required_axes=["kernel", "experiments"], implementation_version="1"),
        Profile(id="ethereum-ballot-v1", title="Certified ballot anchored on an Ethereum testnet",
                description="Three local nodes certify a public ballot. Each registered Ethereum account attests the "
                            "same ballot root and result; a fixed-membership Solidity contract finalizes their agreement.",
                assumptions={**VOTING, "ethereum-finality": "The selected Ethereum chain's consensus and finality hold.",
                             "rpc-integrity": "The configured RPC supplies authentic chain data; no light-client proof is claimed.",
                             "ethereum-keys": "The registered Ethereum accounts are controlled by their declared participants.",
                             "solidity-toolchain": "The pinned Solidity compiler, SMT encoding, solver, EVM implementation and runtime are trusted."},
                guarantees={"fixed-membership": "Only the three configured Ethereum accounts can attest.",
                            "unanimous-finalization": "The contract finalizes only after all three accounts agree on one result root.",
                            "immutable-result": "A finalized result cannot be replaced.",
                            "local-verification": "Every local node checks the ballot certificate and deployed contract identity."},
                boundaries=["Testnets only; no mainnet or asset transfer.", "On-chain attestations and results are public.",
                            "Contract verification and Lean model verification are reported separately.",
                            "A participant can block finalization by withholding an attestation."],
                parameters_schema=EthereumParameters.model_json_schema(), minimum_participants=3, maximum_participants=3,
                deployment_target="ethereum-testnet", required_axes=["kernel", "implementation", "protocol-tests",
                                                                        "solidity", "evm-tests"],
                implementation_version="1"),
        Profile(id="data-access-v1", title="Private field projection on a trusted executor",
                description="A provider releases only named fields through the existing Dovetail data-access model.",
                assumptions={**COMMON, "trusted-executor": "The executor operator can read all submitted input data.",
                             "provider-origin-authenticated": "The client independently authenticates the provider's HTTPS origin before sending signed requests.",
                             "payload-observation": "The privacy statement covers the declared result/transcript, not OS or network timing."},
                guarantees={"field-ceiling": "Results expose only the approved fields.",
                            "delivery": "Requests for approved fields return exactly their declared projection."},
                boundaries=["Row counts and approved field values are disclosed.", "Differential privacy is not supplied.",
                            "Comparisons across changing datasets may reveal information inherent in their approved projections."],
                parameters_schema=DataAccessParameters.model_json_schema(), minimum_participants=2, maximum_participants=2,
                deployment_target="trusted-executor", required_axes=["kernel", "implementation", "protocol-tests"],
                implementation_version="1"),
    ]
    original = next(profile for profile in definitions if profile.id == "ethereum-ballot-v1")
    definitions.append(original.model_copy(update={
        "id": "ethereum-ballot-v2", "title": "Proof-checked Ethereum ballot",
        "description": "Three agents independently replay the exact contract bytecode proofs, approve a covered EVM fork and deploy a certified ballot.",
        "assumptions": {**{key: value for key, value in original.assumptions.items() if key != "solidity-toolchain"},
                        "local-verifier-trusted": "Each participant trusts its own Dovetail verifier, off-chain runtime, OS and native compiler toolchain.",
                        "evm-semantics": "The pinned Lean EVM semantics correctly describe the selected fork and the chain executes those rules.",
                        "fork-identification": "Local chains retain their reported rules and trust their administrator. Sepolia fork checks trust the official Geth schedule, HTTPS, the local clock and the accepted RPC-integrity assumption.",
                        "kernel-foundations": "Lean's kernel, standard axioms and the explicitly recorded foundational dependencies are trusted."},
        "guarantees": {**original.guarantees,
                       "bytecode-refinement": "The exact creation and runtime bytecode refine the approved Lean ballot model on the selected covered fork.",
                       "event-correspondence": "Successful attestations emit the model's exact events; failed transactions emit none.",
                       "attestation-progress": "An accepted attestation with the proved frame gas budget completes successfully."},
        "boundaries": ["Local Ethereum and current Sepolia only; unknown active forks are rejected.",
                       "Contract execution, constructor settlement and event correspondence are proved for the exact pinned bytecode.",
                       "Constructor success, transaction inclusion and peer cooperation are not guaranteed.",
                       "RPC data, signatures, durable locks and off-chain runtime adapters retain their explicit trust assumptions.",
                       "Ballots and attestations are public; no mainnet or asset transfer."],
        "parameters_schema": EthereumVerifiedParameters.model_json_schema(),
        "required_axes": ["kernel", "implementation", "protocol-tests", "evm-refinement", "evm-tests"],
        "implementation_version": "2"}))
    proved = definitions[-1]
    definitions.append(proved.model_copy(update={
        "id": "ethereum-ballot-cached-v1", "title": "Ethereum ballot with trusted host proof reuse",
        "description": "Reuse this host's authenticated generic proof checks, then independently check runtime behavior, contract identity and the ballot certificate.",
        "assumptions": {**proved.assumptions, "trusted-host-proof-cache":
                        "Participants trust this host's verifier, private cache authentication key and cached successful generic proof results; they do not independently replay those proofs."},
        "boundaries": ["Local Ethereum only. Proof reuse is an explicit host trust assumption, not independent participant replay.", *proved.boundaries[1:]],
        "parameters_schema": EthereumCachedParameters.model_json_schema(),
        "required_axes": [*proved.required_axes, "host-cache"], "implementation_version": "1"}))
    return {profile.id: profile for profile in definitions}


def profile_named(identity: str) -> Profile:
    value = catalog().get(identity)
    if value is None:
        raise DovetailError("profile_unknown", "Runtime profile is not installed.",
                            details={"profile": identity, "available": list(catalog())})
    return value


def validate_spec(spec: ProjectSpec) -> ProjectSpec:
    profile = profile_named(spec.profile)
    identity = digest(profile)
    require(spec.profile_digest in {None, identity}, "profile_mismatch",
            "The profile's guarantees or assumptions differ from the version bound to these requirements.")
    require(profile.minimum_participants <= len(spec.participants) <= profile.maximum_participants,
            "participant_count", "Participant count is outside this profile's supported range.",
            minimum=profile.minimum_participants, maximum=profile.maximum_participants)
    parameters = PARAMETERS[spec.profile].model_validate(spec.parameters)
    if spec.profile == "data-access-v1":
        require(sorted(participant.role for participant in spec.participants) == ["client", "provider"],
                "data_roles_invalid", "Private projection requires one provider acting as the trusted executor and one client.")
    if spec.profile in ETHEREUM_PROFILES:
        require(set(parameters.accounts) == {participant.identity for participant in spec.participants},
                "ethereum_roster_mismatch", "Assign exactly one distinct Ethereum address to each participant before approving requirements.")
    accepted = set(spec.accepted_assumptions)
    require(accepted <= set(profile.assumptions), "assumption_unknown", "The specification names an unknown assumption.",
            unknown=sorted(accepted - set(profile.assumptions)))
    validated = spec.model_copy(update={"parameters": parameters.model_dump(mode="json"), "profile_digest": identity})
    if spec.profile in PROVED_ETHEREUM_PROFILES:
        require(int(digest(validated), 16) != 0, "ethereum_configuration_invalid", "The proved constructor requires a nonzero specification digest.")
    return validated


def missing_assumptions(spec: ProjectSpec) -> list[dict[str, Any]]:
    profile = profile_named(spec.profile)
    return [{"id": key, "meaning": meaning} for key, meaning in profile.assumptions.items()
            if key not in spec.accepted_assumptions]
