# Glossary

Adversary
:   Any behaviour permitted by the model's raw interface, including arbitrary
    private memory and, where stated, coordinated coalitions or a malicious scheduler.

Arena
:   The executable game: substrate state, actions, private types, transition law
    and observations.

Assumption package
:   A named group of typed premises. Checker flags allow or ban packages for
    conditional claims.

Assurance
:   A typed record separating established contracts, external obligations and
    conditional arguments with their premise names. Manifest schema v2 and later.

Boundary result
:   A certified requirement proving a failure or counterexample, typically named
    `boundary/…` or `mutation/…`.

Bundle
:   `Verification.Bundle n`: a model together with a nonempty list of uniquely
    named requirements.

Certificate
:   A theorem of type `Verification.Certificate bundle`, proving every listed
    requirement.

Coalition
:   A set of participants coordinating their deviations, possibly with shared memory
    and correlated randomness.

Fingerprint
:   `source_sha256`: a hash of all Lean inputs, the dependency lock, the checker and
    every manifest. It makes recorded reports detectably stale.

Kernel replay
:   Re-checking declarations and proof bodies in a fresh Lean kernel environment,
    independently of the build.

Manifest
:   A JSON file naming the module, bundle, certificate and optional assurance for
    the checker. See [Manifest format](manifest.md).

Observation, view
:   The explicit projection of the execution history available to a participant
    or the environment.

Requirement
:   A name and an exact Lean proposition. The name is for reporting only.

Specification
:   `Verification.Specification n`: a requester's requirement family, sealed before
    a proposer supplies a model. Checked with `check-request`.

Substrate
:   The platform a protocol runs on: state, transitions, rejection and fault
    behaviour.
