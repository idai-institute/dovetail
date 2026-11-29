# Task: Implement a verified Lean-to-C build pipeline

## Objective

I have an existing Lean 4 codebase containing implementations and formal correctness proofs.

I want to distribute a fast native executable derived from this Lean code, with a reproducible and tamper-evident build pipeline.

The central idea is:

1. The Lean implementation is formally verified using Lean's kernel.
2. Lean compiles the implementation into C.
3. The generated C is hashed using SHA-256.
4. The hash is compared against an independently published, authenticated reference hash.
5. If verification succeeds, the C is compiled into a native executable.
6. If verification fails, the build stops without producing an accepted executable.
7. Users can independently verify the entire repository and build artifacts using standard external tools.

**Verification must be a required dependency of the official executable build, not merely an optional script.**

Implement this in the existing codebase.

## Phase 1 — Inspect the repository

Before making changes:

- Identify the Lean version, Lake configuration, dependencies, and executable entry points.
- Identify which Lean functions constitute the executable implementation.
- Identify the relevant correctness theorems.
- Determine which Lean modules are compiled into C.
- Identify the current compiler flags, native compilation process, and build artifacts.
- Check whether the project uses external implementations, FFI, custom runtime components, or unsafe assumptions.
- Determine whether the existing code supports reproducible C generation.

Preserve the existing mathematical definitions, proofs, and behaviour.

Do not rewrite the algorithms unless strictly necessary.

## Phase 2 — Create a reproducible build environment

Ensure the repository pins:

- The exact Lean toolchain version (`lean-toolchain`).
- Lake dependency revisions (`lake-manifest.json`).
- Relevant compiler settings and build flags.
- Any external tools required by the verification pipeline.

Create a documented reference build environment.

Prefer a reproducible container or equivalent mechanism if environment-dependent differences affect C generation.

The same authenticated source, compiler, and configuration should produce byte-identical C artifacts.

Do not silently normalize or modify generated C to make hashes match.

## Phase 3 — Compile Lean into C

Use Lean 4's native C generation pipeline.

Prefer existing Lake build facilities and module C artifact targets where appropriate, rather than introducing a completely separate compilation process.

Discover and include every generated C module relevant to the executable.

Generate a deterministic manifest containing:

- Paths of the generated C files.
- SHA-256 digests of each generated C file.
- An aggregate digest covering all generated C artifacts.
- The Lean toolchain version.
- Relevant dependency revisions.
- The build configuration.

Use stable relative paths and deterministic ordering.

The aggregate digest must include both filenames and file contents, with unambiguous encoding.

Avoid filesystem timestamps, absolute machine-specific paths, or other nondeterministic values.

If artifacts cannot be reproduced deterministically, diagnose and document the cause rather than bypassing verification.

## Phase 4 — Authenticate the reference hashes

Introduce a release manifest containing the expected hashes.

Use a format similar to:

```json
{
  "schema_version": 1,
  "release": "v1.0.0",
  "lean_source_sha256": "...",
  "generated_c_sha256": "...",
  "toolchain": "...",
  "dependency_lock_sha256": "...",
  "build_configuration_sha256": "..."
}
```

Extend this schema as necessary for the real project.

The manifest must authenticate all security-relevant inputs, including the executable entry point, source files, proofs, build scripts, and verification configuration.

The reference manifest must be independently authenticated.

Support two modes:

**Online verification**

Retrieve the expected release manifest from a configurable HTTPS endpoint.

The endpoint must identify a specific, immutable release, not simply return the latest available hashes.

Verify a digital signature on the manifest against a trusted public key.

Do not treat HTTPS alone as sufficient to protect against a compromised release server.

**Offline verification**

Allow the user to supply a previously downloaded, signed release manifest.

Verify the same signature without network access.

Never accept unsigned or invalid manifests for an official verified build.

Keep trusted verification keys independent of the untrusted repository, or require the user to authenticate their fingerprints through an independent channel.

A public key stored only in the repository must not be treated as an independent trust anchor.

Do not implement a release-signing API or invent a signing key if none exists. Provide a configurable interface and a documented maintainer-side signing workflow.

## Phase 5 — Integrate verification into Lake

Create an official build command, preferably:

```bash
lake build verified
```

Or an equivalent idiomatic command appropriate for the existing Lake configuration.

This command must enforce the following sequence:

1. Authenticate the expected release manifest.
2. Verify the authenticated source and build inputs.
3. Check the Lean implementation and correctness proofs.
4. Generate the relevant C artifacts.
5. Compute their SHA-256 digests.
6. Compare them against the authenticated expected hashes.
7. Stop immediately if any check fails.
8. Compile the approved C artifacts into a native executable.
9. Report success and the location of the executable.

The C artifacts that are compiled must be exactly the artifacts that passed verification.

Avoid time-of-check/time-of-use vulnerabilities: use a controlled build directory and prevent files from being silently replaced between checking and compilation.

Make the dependency graph explicit.

Ensure incremental builds and cached artifacts cannot cause verification to be skipped accidentally.

If the official verified build fails, do not leave a previous executable in a location where users might mistake it for the newly verified output.

Do not represent the verification step as a Lean theorem unless it genuinely constructs a kernel-checked proof of the stated proposition.

Build-time runtime checks are acceptable, but their guarantees must be described accurately.

## Phase 6 — Implement the verifier

Prefer implementing the verification logic in Lean 4 if practical, using a small and auditable module.

It should:

- Read the authenticated reference manifest.
- Compute hashes of the actual build artifacts.
- Compare expected and actual values.
- Reject missing or unexpected files.
- Reject version or configuration mismatches.
- Exit with a nonzero status on failure.
- Print a clear explanation of the failure.

Where useful, prove correctness properties of the pure comparison or manifest-validation logic in Lean.

However, distinguish between:

- Theorem-proved logic.
- Runtime hash and signature verification.
- The authenticity of externally supplied data.
- The correctness of generated C.

Do not make circular claims, such as assuming that a generated digest accurately represents a file merely because the digest is stored in a Lean declaration.

If a small independent verifier is required to establish the initial trust boundary, implement or document it separately.

## Phase 7 — Independent external verification

Provide a separate verification workflow that does not need to trust the repository's own verifier.

A security-conscious user should be able to:

1. Obtain the trusted release signing key or its fingerprint independently.
2. Download the repository.
3. Obtain the signed reference manifest.
4. Authenticate the manifest using an external tool.
5. Check the repository source, proofs, build scripts, and pinned configuration against it.
6. Regenerate the C.
7. Verify the generated C hashes independently.
8. Compile the checked C.

Provide straightforward commands for this workflow.

Use established tools where possible, such as SHA-256 utilities and an established signature verification tool.

Do not invent custom cryptography.

## Phase 8 — Protect the official build process

Threat model:

An attacker may modify repository files, including:

- Lean implementations.
- Lean proofs.
- The hash verifier.
- Lake configuration.
- Build scripts.
- Generated C.
- The locally stored manifest.

An attacker may also control the manifest server, but must not be assumed to possess the trusted signing key.

The pipeline should detect unauthorised modifications when verification is performed through an independently authenticated verifier and trust anchor.

The following should all cause verification failure:

- Modifying the algorithm.
- Modifying a proof file.
- Replacing generated C.
- Changing a relevant compiler configuration.
- Using an unexpected toolchain version.
- Using a different dependency revision.
- Replacing the release manifest with an unsigned or incorrectly signed one.
- Omitting a required artifact.
- Adding an unexpected artifact within the authenticated artifact set.

Do not claim that a repository-local build script can prevent a malicious user from bypassing it entirely.

The goal is to make tampering independently detectable, not to prevent users from running arbitrary modified software on their own machines.

## Phase 9 — Add tests

Create automated tests covering at least:

1. Clean checkout with correct signed manifest: passes.
2. Modified Lean implementation: fails.
3. Modified theorem or proof source: fails.
4. Modified generated C: fails.
5. Modified verification script: fails independent authentication.
6. Wrong Lean compiler version: fails.
7. Modified dependency lockfile: fails.
8. Wrong reference hash: fails.
9. Invalid manifest signature: fails.
10. Missing or unexpected C artifact: fails.
11. Network unavailable: fails in online mode, succeeds in offline mode with a valid signed manifest.
12. Incremental rebuild after tampering: fails.
13. Valid clean build: produces an executable that passes existing functional tests.

Include tests for cached artifacts and stale executable outputs.

Tests must not depend on an unavailable production signing key. Use test-only keys and fixtures.

## Phase 10 — Documentation

Create a `VERIFICATION.md` explaining:

- The architecture.
- How Lean proofs relate to the executable.
- How C generation works.
- What exactly is hashed.
- How reference hashes are authenticated.
- How to perform an official verified build.
- How to independently verify a release.
- How maintainers publish a new signed release.
- What happens when verification fails.
- How to verify an offline release.
- The trusted computing base and remaining limitations.

Explicitly explain that the pipeline proves artifact identity and checks the Lean proofs, but does not formally verify the Lean-to-C compiler or the native C compiler.

Explain that different source files can sometimes generate identical C; therefore, source authentication and generated-C authentication are separate requirements.

## Required deliverables

Implement:

- A reproducible Lean-to-C build.
- A deterministic artifact manifest generator.
- Release manifest parsing and signature verification.
- A hash verification component.
- Mandatory verification integrated into the official build path.
- An independent external verification workflow.
- Automated tampering tests.
- Clear user and maintainer documentation.

Prefer existing dependencies and idiomatic Lean/Lake mechanisms.

Do not introduce unnecessary infrastructure.

If an API endpoint, production signing key, or other external dependency has not been supplied, make it configurable and provide a working local test fixture.

Do not fabricate production credentials or publish unauthenticated placeholder hashes as though they were trusted.

## Acceptance criteria

The resulting repository must support a workflow conceptually equivalent to:

```bash
git clone <repository>
cd <repository>

lake build verified
```

The build should succeed only if the release inputs are authenticated, Lean proofs check, generated C matches the authenticated reference manifest, and native compilation succeeds.

There must also be an independent verification workflow that detects modifications to the repository's own verification mechanism.

Run the tests and demonstrate successful verification and at least one intentional tampering failure.

## Implementation instructions

First inspect the repository and briefly summarize your intended changes.

Then implement the pipeline directly.

Do not stop at a design document or pseudocode.

Adapt the actual code and commands to the Lean and Lake versions used by this repository.

After implementation, report:

1. Which files were created or modified.
2. How to build the verified executable.
3. How to independently verify it.
4. How a new authenticated release is published.
5. Which tests passed.
6. Any remaining limitations or incomplete external integrations.

Avoid modifying the mathematical definitions or theorems except where required for integration, and explain any such changes explicitly.
