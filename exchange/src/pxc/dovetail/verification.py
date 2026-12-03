"""Trusted verification orchestration over immutable inputs and isolated Lean workers."""
from __future__ import annotations

import itertools
import base64
import binascii
import platform
import re
import shutil
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable

from .encoding import blob_digest, decode, digest
from .errors import require
from .models import Candidate, EvidenceAxis, ProjectSpec, Release, SourceFile, VerificationReceipt
from .process import run
from .profiles import ETHEREUM_PROFILES, PROVED_ETHEREUM_PROFILES, profile_named
from .research import explore
from .runtime import NativeCore
from .sandbox import LeanSandbox
from .store import Store


def source_inventory(repository: Path) -> dict[str, str]:
    paths = [*repository.glob("Dovetail/**/*.lean"), *repository.glob("exchange/src/pxc/**/*.py"),
             *repository.glob("exchange/src/pxc/dovetail/contracts/*.sol")]
    paths += [path for pattern in ("*.py", "*.lean", "DovetailEthereum/**/*.lean", "artifacts/*", "lean-toolchain", "lake-manifest.json")
              for path in (repository / "ethereum").glob(pattern)]
    paths += [repository / p for p in ("Dovetail.lean", "DovetailNodeCore.lean", "DovetailAudit.lean", "lakefile.lean",
                                       "lake-manifest.json", "lean-toolchain", "scripts/resource_limited_run.py", "exchange/uv.lock", "exchange/pyproject.toml")]
    inventory = {str(path.relative_to(repository)): blob_digest(path.read_bytes()) for path in sorted(paths) if path.is_file()}
    installed = Path(__file__).resolve().parents[1]
    package_paths = [*installed.rglob("*.py"), *installed.glob("dovetail/contracts/*.sol")]
    inventory.update({"installed/pxc/" + str(path.relative_to(installed)): blob_digest(path.read_bytes())
                      for path in sorted(package_paths) if path.is_file()})
    return inventory


def fingerprint(repository: Path) -> str:
    return digest(source_inventory(repository))


def native_checks(core: NativeCore, choices: int) -> dict[str, Any]:
    vectors = sorted(set(itertools.product([0, choices - 1], repeat=3)))
    if choices > 2:
        vectors += [(0, 1, 2), (2, 1, 0)]
    for votes in vectors:
        expected = max(range(choices), key=votes.count)
        require(core("tally", choices=choices, ballots=list(votes)) == expected,
                "runtime_test_failed", "Native tally disagrees with the independent plurality oracle.")
    for votes in [[], [0], [0, 0], [choices, 0, 0]]:
        require(core("tally", choices=choices, ballots=votes) is None,
                "runtime_test_failed", "Native tally accepted malformed ballots.")
    require(core("lock", previous=None, proposed="a") is True
            and core("lock", previous="a", proposed="a") is True
            and core("lock", previous="a", proposed="b") is False,
            "runtime_test_failed", "Native signing lock disagrees with the persisted-lock policy.")
    for signers in [[0, 1, 2], [2, 0, 1], [0, 0, 1], [0, 1], [0, 1, 2, 3]]:
        require(core("complete", signers=signers) == (sorted(signers) == [0, 1, 2]),
                "runtime_test_failed", "Native certificate roster check disagrees with unanimity.")
    return {"tally_vectors": len(vectors) + 4, "lock_cases": 3, "certificate_cases": 5,
            "boundary": "Adapter regression checks supplement the kernel proofs; cryptography and durable I/O remain explicit assumptions."}


def projection_checks(core: NativeCore) -> dict[str, Any]:
    first = [[["name", "alice"], ["secret", "hidden-first"]], [["name", "bob"], ["secret", "hidden-second"]]]
    other = [[["name", "alice"], ["secret", "different-first"]], [["name", "bob"], ["secret", "different-second"]]]
    for query in [[], ["name"], ["secret"], ["name", "secret"], ["name", "name"]]:
        expected = [[pair for pair in row if pair[0] == "name" and pair[0] in query] for row in first]
        for data in [first, other]:
            require(core("project", allowed=["name"], query=query, data=data) == expected,
                    "runtime_test_failed", "Native projection violated its field ceiling, delivery or hidden-field independence.")
    return {"projection_vectors": 10, "boundary": "These regressions supplement the universal projection proofs; executor and transport remain explicit assumptions."}


class Verifier:
    def __init__(self, store: Store, repository: Path, workspace: Path,
                 cancelled: Callable[[], bool] = lambda: False):
        self.store, self.repository, self.workspace, self.cancelled = store, repository, workspace, cancelled
        self.logs: list[str] = []
        self.deadline = float("inf")
        self.output_limit = 1_048_576

    def remaining(self, maximum: float = 600) -> float:
        remaining = self.deadline - time.monotonic()
        require(remaining > 0, "time_limit", "Verification exhausted the approved total wall-clock budget.")
        return min(maximum, remaining)

    def command(self, command: list[str], *, cwd: Path | None = None, timeout: int = 600,
                on_output: Callable[[str, bytes], None] | None = None) -> dict:
        result = run(command, cwd=cwd, timeout=self.remaining(timeout), cancelled=self.cancelled,
                     output_limit=self.output_limit, on_output=on_output)
        self.logs.append(self.store.put(result))
        require(result["returncode"] == 0, "verification_failed", "A verification step failed. Inspect its bounded log artifact.",
                log=self.logs[-1], returncode=result["returncode"])
        return result

    def compile(self, sandbox: LeanSandbox, workspace: Path, source: str, *, sealed: Path | None = None) -> Path:
        from .store import atomic_write

        output = str(Path(source).with_suffix(".olean"))
        result = run(sandbox.command(workspace, [source, "-o", output], sealed=sealed),
                     timeout=self.remaining(), output_limit=48 * 1024 * 1024, cancelled=self.cancelled)
        encoded = result.pop("stdout")
        require(len(result["stderr"].encode()) <= self.output_limit, "output_limit", "Compiler diagnostics exceeded the approved output budget.")
        self.logs.append(self.store.put(result))
        require(result["returncode"] == 0, "verification_failed", "Isolated compilation failed; inspect its bounded diagnostics.", log=self.logs[-1])
        try:
            content = base64.b64decode(encoded, validate=True)
        except (ValueError, binascii.Error) as error:
            from .errors import DovetailError
            raise DovetailError("compiler_output_invalid", "Compiler did not export a valid module envelope.") from error
        require(0 < len(content) <= 32 * 1024 * 1024, "artifact_limit", "Compiled module exceeds the 32 MiB export boundary.")
        destination = workspace / output
        atomic_write(destination, content)
        return destination

    def _authored(self, spec: ProjectSpec, candidate: Candidate, sandbox: LeanSandbox) -> dict[str, Any]:
        require(spec.profile == "consensus-research-v1", "authored_runtime_unsupported",
                "Authored runtime code needs a supported refinement contract before it can be deployed. Use the research profile to check new claims.")
        require([entry.path for entry in candidate.files] == ["Candidate.lean"], "source_layout_unsupported",
                "The isolated research worker expects one Candidate.lean module importing the installed library.")
        source = self.store.get_bytes(candidate.files[0].sha256)
        sealed = self.workspace / "sealed"
        claims = [(index, claim) for index, claim in enumerate(spec.requirements) if claim.formal_statement is not None]
        if claims:
            for _index, claim in claims:
                require(claim.declaration is not None and re.fullmatch(r"Dovetail\.Generated\.Candidate\.[A-Za-z_][A-Za-z0-9_']*", claim.declaration),
                        "claim_name_invalid", "Each sealed requirement must name its theorem under Dovetail.Generated.Candidate.")
            imports = sorted({"Mathlib.Data.Nat.Basic", *(module for _i, claim in claims for module in claim.imports)})
            self.command(["lake", "build", *imports], cwd=self.repository, timeout=spec.limits.timeout_seconds)
            requirement_source = "\n".join("import " + module for module in imports)
            requirement_source += "\nnamespace Dovetail.Generated.Requirements\n"
            for index, claim in claims:
                requirement_source += f"/-- Sealed requirement {index}. -/\nabbrev r{index} : Prop :=\n{claim.formal_statement}\n\n"
            requirement_source += "end Dovetail.Generated.Requirements\n"
            trusted_compile = self.workspace / "requirements"
            requirement_path = trusted_compile / "Dovetail/Generated/Requirements.lean"
            requirement_path.parent.mkdir(parents=True, exist_ok=True)
            requirement_path.write_text(requirement_source)
            output = self.compile(sandbox, trusted_compile, "Dovetail/Generated/Requirements.lean")
            require(output.is_file() and not output.is_symlink() and output.stat().st_size <= 32 * 1024 * 1024,
                    "artifact_limit", "Sealed requirements must compile to a bounded regular module.")
            destination = sealed / "Dovetail/Generated/Requirements.olean"
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(output, destination)
            self.command(sandbox.command(sealed, ["--module-strict", "Dovetail.Generated.Requirements"], checker=True),
                         timeout=spec.limits.timeout_seconds)
        compile_root = self.workspace / "compile"
        path = compile_root / "Dovetail/Generated/Candidate.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source)
        output = self.compile(sandbox, compile_root, "Dovetail/Generated/Candidate.lean", sealed=sealed if claims else None)
        require(output.is_file() and not output.is_symlink(), "compiler_output_invalid", "Compiler did not produce a regular candidate module.")
        require(output.stat().st_size <= 32 * 1024 * 1024 and output.stat().st_nlink == 1,
                "artifact_limit", "Compiled candidate exceeds 32 MiB or is not an independent regular file.")
        audit_root = self.workspace / "audit"
        audited = audit_root / "Dovetail/Generated/Candidate.olean"
        audited.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(output, audited)
        report = self.command(sandbox.command(audit_root, ["--module-strict", "Dovetail.Generated.Candidate"], checker=True,
                                             sealed=sealed if claims else None),
                              timeout=spec.limits.timeout_seconds)
        data = decode(report["stdout"])
        require(data.get("status") == "verified" and data.get("module_roots", 0) > 0,
                "kernel_report_invalid", "Trusted checker did not replay any candidate declarations.")
        data["requirements"] = []
        for index, claim in claims:
            checked = self.command(sandbox.command(audit_root, ["--claim", "Dovetail.Generated.Candidate", claim.declaration,
                f"Dovetail.Generated.Requirements.r{index}"], checker=True, sealed=sealed), timeout=spec.limits.timeout_seconds)
            data["requirements"].append({"id": claim.id, "statement": claim.formal_statement, "declaration": claim.declaration,
                                         "report": decode(checked["stdout"])})
        return data

    def verify(self, spec: ProjectSpec, candidate: Candidate) -> dict[str, Any]:
        from .progress import write as progress

        self.deadline = time.monotonic() + spec.limits.timeout_seconds
        self.output_limit = spec.limits.max_output_bytes
        started = datetime.now(timezone.utc).isoformat()
        initial = fingerprint(self.repository)
        profile = profile_named(spec.profile)
        require(candidate.spec_digest == digest(spec) and candidate.profile_digest == digest(profile),
                "candidate_mismatch", "Candidate does not match this exact specification and profile.")
        require(candidate.implementation.get("source_digest") == initial, "implementation_changed",
                "The installed implementation changed since candidate creation. Review and create a new candidate revision.")
        self.workspace.mkdir(mode=0o700, parents=True, exist_ok=True)
        cached = None
        if spec.profile == "ethereum-ballot-cached-v1":
            from . import host_cache
            require(host_cache.ASSUMPTION in spec.accepted_assumptions and not candidate.files,
                    "host_cache_policy", "Cached verification requires explicit host trust and the unchanged installed reference implementation.")
            progress(self.workspace, "host-cache-check")
            cached = host_cache.load(self.repository)
        require(spec.profile in {"voting-unanimous-v1", "consensus-research-v1", *ETHEREUM_PROFILES, "data-access-v1"}, "verification_profile_pending",
                "This installed profile does not yet have its complete verifier configured.")
        proof_module = {"data-access-v1": "Dovetail.Runtime.ProjectionProof",
                        "ethereum-ballot-v1": "Dovetail.Ethereum.BallotComposition",
                        "ethereum-ballot-v2": "Dovetail.Ethereum.BallotComposition"}.get(
                            spec.profile, "Dovetail.Consensus.UnanimousBallot")
        if cached is None:
            progress(self.workspace, "trusted-tools")
            self.command(["lake", "build", "dovetail-audit", "dovetail-node-core", proof_module],
                         cwd=self.repository, timeout=spec.limits.timeout_seconds)
            sandbox = LeanSandbox(self.repository)
        progress(self.workspace, "host-cache-hit" if cached else "kernel-replay")
        if cached:
            kernel = cached["kernel"]
        elif spec.profile == "consensus-research-v1" and not candidate.files:
            p = spec.parameters
            source = ("import Mathlib.Data.Nat.Basic\nnamespace Dovetail.Generated\n"
                      "/-- The chosen quorum has strictly more overlap than the faulty-set bound. -/\n"
                      f"theorem quorum_bound : 2 * {p['quorum']} > {p['nodes']} + {p['faulty']} := by decide\n"
                      "end Dovetail.Generated\n")
            artifact = SourceFile(path="Candidate.lean", sha256=self.store.put_bytes(source.encode()))
            kernel = self._authored(spec, candidate.model_copy(update={"files": [artifact]}), sandbox)
        elif candidate.files:
            kernel = self._authored(spec, candidate, sandbox)
        else:
            kernel = decode(self.command(sandbox.command(self.workspace, ["--module-strict", proof_module], checker=True),
                                         timeout=spec.limits.timeout_seconds)["stdout"])
        require(kernel.get("status") == "verified", "kernel_report_invalid", "Kernel checker did not report verified declarations.")
        axes = {"kernel": EvidenceAxis(status="passed", summary="Trusted host cache: previously completed kernel replay and axiom audit." if cached else "Independent kernel replay and standard-axiom audit completed.",
                                       artifact=self.store.put(kernel))}
        if cached:
            axes["host-cache"] = EvidenceAxis(status="passed", summary=host_cache.BOUNDARY,
                                              artifact=self.store.put(cached["provenance"]))
        runtime_digest = None
        if spec.profile == "consensus-research-v1":
            experiment = explore(spec.parameters, self.cancelled)
            axes["experiments"] = EvidenceAxis(status="passed" if experiment["status"] == "exhausted" else "failed",
                                               summary="Finite certificate-pair exploration: " + experiment["status"],
                                               artifact=self.store.put(experiment))
            checked_requirements = kernel.get("requirements", [])
            required = [claim for claim in spec.requirements if claim.kind == "guarantee"]
            matched = {claim["id"] for claim in checked_requirements}
            axes["requirements"] = EvidenceAxis(status="passed" if required and all(claim.id in matched for claim in required) else "not_run",
                summary="Only explicitly sealed propositions are linked to candidate theorem types; no complete consensus refinement or liveness claim is inferred.",
                artifact=self.store.put(checked_requirements))
        else:
            expected = [{"id": key, "description": value, "declaration": None, "kind": "guarantee", "formal_statement": None, "imports": []}
                        for key, value in profile.guarantees.items()]
            require([requirement.model_dump() for requirement in spec.requirements] == expected,
                    "requirements_unmapped", "This reference verifier checks the profile's exact requirements. Custom requirements need an explicit refinement contract.")
            executable = self.repository / ".lake/build/bin/dovetail-node-core"
            if cached:
                host_cache.check_runtime(self.repository, cached)
            runtime_digest = self.store.put_file(executable)
            core = NativeCore(executable, runtime_digest)
            compiled = cached["compiled_code_audit"] if cached else decode(self.command(sandbox.command(self.workspace, ["--code", "DovetailNodeCore", "main", "dispatch",
                "Dovetail.Consensus.UnanimousBallot.tally", "Dovetail.Consensus.UnanimousBallot.lockAllowed",
                "Dovetail.Consensus.UnanimousBallot.complete", "Dovetail.Exchange.DataAccess.answer"], checker=True), timeout=spec.limits.timeout_seconds)["stdout"])
            checked = projection_checks(core) if spec.profile == "data-access-v1" else native_checks(core, len(spec.parameters["choices"]))
            axes["implementation"] = EvidenceAxis(status="passed", summary=("Trusted host cache supplies the compiled-call audit; exact native binary identity and adapter tests are checked locally." if cached else "The native executable calls the proved protocol definitions and passes its compiled-call audit; signatures, JSON and durable I/O are trusted adapters."),
                                                  artifact=self.store.put({"sources": source_inventory(self.repository), "compiled_code_audit": compiled,
                                                      "native_inputs": {str(path.relative_to(self.repository)): self.store.put_file(path) for path in [
                                                          self.repository / ".lake/build/ir/DovetailNodeCore.c",
                                                          self.repository / ".lake/build/ir/Dovetail/Runtime/Ballot.c",
                                                          self.repository / ".lake/build/ir/Dovetail/Runtime/Projection.c",
                                                          self.repository / ".lake/build/bin/dovetail-node-core.rsp"]}, "runtime_digest": runtime_digest}))
            axes["protocol-tests"] = EvidenceAxis(status="passed", summary="Native core passed the selected runtime profile's adapter regressions.",
                                                  artifact=self.store.put(checked))
            if spec.profile in ETHEREUM_PROFILES:
                from .evm import regression_tests
                if spec.profile in PROVED_ETHEREUM_PROFILES:
                    from . import ethereum_proof, ethereum_strict
                    if cached:
                        report = cached["evm_report"]
                    else:
                        report, _ = ethereum_proof.run_check(self, spec, candidate)
                    self.store.put(report)
                    contract = ethereum_strict.artifact(self.repository, report)
                    axes["evm-refinement"] = EvidenceAxis(status="passed",
                        summary=("Trusted host cache supplies exact-bytecode refinement, event and gas proofs; no independent EVM replay was performed by this participant." if cached else "Independent kernel replay binds exact creation/runtime bytecode, model refinement, event correspondence and accepted-call gas progress to the covered EVM forks."),
                        artifact=self.store.put(contract))
                else:
                    from .solidity import verify_contract
                    progress(self.workspace, "solidity-checks")
                    axes["evm-refinement"] = EvidenceAxis(status="not_run",
                        summary="This profile does not run the separate bytecode refinement checker. Use ethereum.check-proofs for covered-fork evidence; the profile retains its Solidity toolchain assumptions.")
                    contract = verify_contract(self.store, cancelled=self.cancelled,
                                               timeout=self.remaining(180), output_limit=self.output_limit)
                    axes["solidity"] = EvidenceAxis(status="passed", summary="All contract assertions passed the pinned Solidity SMTChecker and independent solver query round trip.",
                                                    artifact=self.store.put(contract))
                progress(self.workspace, "evm-tests")
                exercised = regression_tests(self.store, self.workspace / "evm", contract, fork=spec.parameters.get("fork"))
                axes["evm-tests"] = EvidenceAxis(status="passed", summary="Exact bytecode passed deployment, authorization, state and event regressions on the pinned local EVM.",
                                                 artifact=self.store.put(exercised))
        self.remaining()
        if cached:
            # keep: Cached proof data is authenticated and is never loaded from mutable
            # keep: compiled imports after lookup; only the native runtime still executes.
            host_cache.check_runtime(self.repository, cached)
        require(initial == fingerprint(self.repository), "source_changed", "Trusted verifier source changed during this job. No evidence is issued.")
        progress(self.workspace, "receipt")
        receipt = VerificationReceipt(spec_digest=digest(spec), candidate_digest=digest(candidate), profile_digest=digest(profile),
                                      verifier_digest=initial, axes=axes, assumptions=spec.accepted_assumptions,
                                      started_at=started, finished_at=datetime.now(timezone.utc).isoformat(), logs=self.logs)
        return {"receipt": receipt.model_dump(mode="json"), "receipt_digest": self.store.put(receipt),
                "runtime_digest": runtime_digest,
                "deployable": profile.deployment_target != "research-only"
                and all(axes.get(axis) is not None and axes[axis].status == "passed" for axis in profile.required_axes)}

    def release(self, spec: ProjectSpec, candidate: Candidate, result: dict[str, Any]) -> dict[str, Any]:
        require(result["deployable"] and result["runtime_digest"], "release_blocked",
                "A release requires all verification axes and a supported deployment runtime.")
        runtime = result["runtime_digest"]
        release = Release(spec_digest=digest(spec), candidate_digest=digest(candidate),
                          profile_digest=digest(profile_named(spec.profile)), receipt_digest=result["receipt_digest"],
                          runtime_digest=runtime, architecture=platform.machine(), entrypoint="dovetail-node-core",
                          files=[SourceFile(path="dovetail-node-core", sha256=runtime)], builder_digest=fingerprint(self.repository))
        return {"release_digest": self.store.put(release), "release": release.model_dump(mode="json")}
