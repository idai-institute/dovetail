---
name: dovetail-lean-author
description: How to write Dovetail Lean in the Cooperation Machine. Covers requester specifications (client) and verified packages with a bundle and certificate (provider) that must pass Dovetail `check-request`. Use whenever you write, fix or review Lean under `mine/`.
---

# Writing Dovetail Lean for the Cooperation Machine

The two parties agree on ONE program, and Lean decides whether that program meets the requirements.
- The **client** writes a *requirement*: a requester-owned `Verification.Specification`. The gateway
  seals it (records its digest) before posing. The client only ever checks proposals against that seal.
- The **provider** writes a *package*: a model of the service, a `bundle` built from the client's
  specification, a `certificate` proving every requirement, and optional executable code. The
  client's gateway runs Dovetail `check-request` on it against the client's own seal.

Lean is the only language here. Nothing is decided by prose, theorem names or requirement labels.

All paths below are relative to your workspace. `dovetail/` is the shared Dovetail tree (read-only)
and `mine/` is your writable area in it.

## 1. Where files go

| What | File (in `mine/`) | Lean module |
|---|---|---|
| Client spec, negotiation `ng_<hex>`, version v | `N<hex>V<v>.lean` (+ helpers `N<hex>V<v>*.lean`) | `Dovetail.Exchange.Requests.<client>.N<hex>V<v>`, declaration `<module>.specification` |
| Provider package, round r | `N<hex>R<r>.lean` (+ helpers `N<hex>R<r>*.lean`) | `Dovetail.Exchange.Candidates.<provider>.N<hex>R<r>`, with `bundle` and `certificate` |
| Executable entrypoint (optional) | `N<hex>R<r>Exec.lean` | defines `def main : IO UInt32` |

- `ng_0123456789ab` becomes `N0123456789ab`. `draft_spec` and `build_package` tell you the exact names.
  The helpers in `pxc.core.lean_api` (`spec_module`, `candidate_module`) compute them.
- The gateway collects the files whose names start with your `N<hex>V<v>` or `N<hex>R<r>` prefix:
  sealing collects them for the client, `build_package` for the provider. Files of the same round
  may import each other.
- A posted spec version and a proposed round are frozen. To change one, write the next version or round.
- Never edit outside `mine/`. In particular, never touch `lakefile.lean`, `lake-manifest.json`
  or `lean-toolchain`: the seal pins them, and any change invalidates every check.
- Every module is `Dovetail.*` and builds in the shared tree. Import other parties' modules (the
  sealed spec) by name and never copy them: `check-request` requires *the sealed module itself*.

## 2. What `check-request` demands

Details: `dovetail/docs/VERIFICATION.md` (section "Requester-owned specifications") and
`dovetail/docs/PROTOCOL_PIPELINE.md`. In short:
1. **Import the sealed spec module.** The candidate must import it. Another declaration with the
   same name does not count.
2. **`certificate : Verification.Certificate bundle`**, with exactly that type
   (`∀ r ∈ bundle.requirements, r.statement`).
3. **Matching requirements.** The bundle's requirement list must equal the specification applied to
   the bundle's model. Always build it as `specification.bundle M`.
4. **Axiom audit and kernel replay.** Only `propext`, `Classical.choice` and `Quot.sound` are
   allowed. The audit rejects `sorry`/`admit`, `native_decide` (`Lean.ofReduceBool`), any new
   `axiom` and anything relying on `debug.skipKernelTC`. Every dependency is replayed in a fresh
   kernel.
5. **Report flags.** Success means `status: verified`, `specification_status: matched` and
   `request_satisfied: true`. Anything else fails, and the gateway will not let anyone accept or
   propose the package.

Replay cost grows with the import closure. Large developments can take minutes; Bitcoin took over
two minutes. Import the narrowest modules that contain what you use, not `Dovetail`.

## 3. Client: writing a requirement

Start from the English and pin down four things before writing any Lean:
- who participates;
- who observes what;
- what must never happen;
- what must be delivered, and against which adversary or environment.

Then fix everything the provider must not choose.

**Pattern A: `FixedInterfaceRequest`** (`dovetail/Dovetail/Protocol/Verification.lean`). You fix the
arena, the operational context and the substrate description. The candidate supplies only the
honest profile, and `required : arena.Profile → Prop` constrains it. Worked example:
`dovetail/Dovetail/Requests/BinarySurvey.lean`.
- It reuses an existing arena, environment and collector.
- It requires the actual output law of `arena.run` to equal the reviewed randomized response.
- It proves `candidate_privacy` and `candidate_accuracy`, the guarantees *any* satisfying candidate
  inherits. These lemmas are for the human reviewer. Include such lemmas when they are cheap.

```lean
def request : FixedInterfaceRequest 1 where
  arena := arena; context := context; substrate := model.substrate
  required candidate := ∀ input : Bool,
    (arena.run (fun _ => input) candidate environment 1).map History.current = (response input).map some
def specification : Specification 1 := request.specification
```

**Pattern B: a custom `Specification n`**. The first requirement pins the model's shape with an
existential (`∃ code, M = model code`). The others state properties of the candidate's *actual*
service. Worked example: `dovetail/Dovetail/Exchange/DataAccess.lean`.
- `OnlyLearns f`: every client program's result and transcript law depends on the data only
  through `f`.
- `Delivers f`: some client obtains `f D` exactly.
- A one-file wrapper instantiates it per request: `specification := DataAccess.specification params`.

**Avoid specifications that a useless candidate could satisfy:**
- A property relative to an observer, utility or transition the candidate chooses can be met
  trivially. Fix them in the spec (see `dovetail/docs/VERIFICATION.md`, last paragraph of the
  requester section).
- Add a delivery or non-vacuity requirement, so a refusing or constant service fails.
- Quantify over all inputs, programs and environments the English promises, not over one example run.
- Keep the spec small and readable. A human reviews it, and its whole closure is sealed and replayed.

**Property vocabulary.** Precise definitions and quantifier scopes are in
`dovetail/docs/PROPERTY_REFERENCE.md`. `library_properties` lists the reviewed names.
- Model adapters: `Model.StateInvariant`, `HonestTrace`, `Byzantine`, `Confidentiality`, `ConfidentialUntil`,
  `Incentive`, `FiniteProbability`, `ResourceBound`.
- Trace properties: `Properties.Agreement`, `Finality`, `LeadsTo`, `Within`.
- Privacy: `Properties.PerfectPrivacy`, and `Privacy.Adjacency` with `DifferentialPrivacy`.
- Threat contexts: `dovetail/Dovetail/ThreatContext.lean`.

**Library entries.** If a trusted library entry states your requirement exactly, use it
(`draft_spec(..., library_entry=..., params=...)`). It is reviewed and can be accepted through the
library-trust rule.

## 4. Provider: writing a package

1. Read the sealed spec: use `fetch_spec`, or open it under
   `dovetail/Dovetail/Exchange/Requests/<client>/`. Note the exact `specification` and what it fixes.
2. Look for an existing proof first:
   - a library reference (`propose_library`);
   - a Dovetail theorem that already proves the property (§7);
   - for data access, `dovetail/Dovetail/Exchange/Reference/Projection.lean`.
3. Write the candidate:

```lean
import Dovetail.Exchange.Requests.alice.N0123456789abV1   -- the sealed spec, by name
set_option autoImplicit false
noncomputable section
namespace Dovetail.Exchange.Candidates.bob.N0123456789abR1
open Dovetail.Verification
open Dovetail.Exchange.Requests.alice.N0123456789abV1 (specification request)

def honest : request.arena.Profile := ...                 -- or the code the spec leaves open
theorem meets : request.required honest := by ...         -- the real work
def bundle : Bundle 1 := specification.bundle (request.model honest)
theorem certificate : Certificate bundle := request.certificate honest meets
end Dovetail.Exchange.Candidates.bob.N0123456789abR1
```

   - With several requirements, prove each statement as its own lemma, then assemble them with
     `certify_cons`, ending with `certify_nil` (`dovetail/Dovetail/Protocol/CertificateBuilders.lean`).
   - Pattern B specs usually come with a `certificate_of`-style lemma. Use it.
4. Executable part (optional): if the package runs, add `N<hex>R<r>Exec.lean`. Its `main` reads ONE
   JSON object `{slot: payload}` on stdin and prints ONE JSON object `{slot: value}`. Declare the
   slots in `build_package(io={"inputs": {...: "client"|"provider"}, "outputs": {...: "client"|"provider"|"both"}})`.
   Reuse trusted glue when it exists (`Dovetail.Exchange.DataAccess.Exec.serve`). The executable
   must be the same code your proof is about (for example, the same `answer` function), not a
   look-alike.
5. Manifest: `build_package` fills in `schema`, `module`, `bundle` and `certificate`. In
   `assumptions`, list honest, specific English for every modeling choice and premise, for example
   "the RNG is ideal" or "the network is outside the model".
6. Run `build_package`, then `self_check`, and only then `propose`.

**Release ceiling (provider).** If `my_policy().policy.release_ceiling` is set, the package must also
prove that its code reveals at most the owner's ceiling `g`
(`Dovetail.Exchange.DataAccess.Policy`, `Policies/GroupMean.lean` for an example ceiling):

```lean
import Dovetail.Exchange.DataAccess.Policy
import <ceiling module>
-- in the candidate's namespace, next to `code`:
theorem respectsCeiling : Dovetail.Exchange.DataAccess.RespectsCeiling (<ceiling declaration>) code :=
  Dovetail.Exchange.DataAccess.onlyLearns_of_within only_learns h   -- h : Within entitlement ceiling
```

- `within_refl` when the client asked for exactly the ceiling (then `only_learns` itself is the
  proof), `within_of_factor φ (fun _ => rfl)` when the entitlement is computed from the ceiling,
  `within_trans` to chain.
- For a library reference (fixed files), put the theorem in the side module `<candidate>Ceiling.lean`
  (`namespace <candidate module>`), then `self_check`.
- If the entitlement reveals more, `not_within_of_witness D D' same differ` proves it (two datasets
  with equal ceiling, different entitlement). Do not try to prove the ceiling then: decline with
  `exceeds_ceiling`.

**Client side.** If the provider's card has a `release_ceiling`, write `specification :=
Dovetail.Exchange.DataAccess.entitles (<ceiling declaration>)` (or an entitlement within it).

## 5. Workflow and tools

1. Write the files under `mine/`, with your editor or with `lean_write`.
2. `lean_compile(module)`: read the diagnostics and fix them. Repeat.
3. Finish the step:
   - client: `seal_requirements(neg_id)`;
   - provider: `build_package(neg_id, ...)`, then `self_check(neg_id)`, then `propose`.

Never run `lake`, `lean` or Dovetail scripts yourself. The host runs one Lean job at a time under a
memory limit, and the gateway serializes them and keeps the receipts. Each compile is costly:
batch your edits, and compile the smallest module that shows the error.

If your configuration delegates authoring, `delegate_authoring(neg_id, brief)` hands a precise
brief to the `lean_author` coding backend. Then compile and check its output yourself.

## 6. Style rules (shared by every author)

- Header: imports, then `set_option autoImplicit false` (the lakefile sets it, but plain
  `lake env lean` does not), then `noncomputable section` for PMF or measure code, and a
  `namespace` equal to the module name.
- Give every requirement statement a name: a `def ... : Prop`. Prove it in small lemmas, and
  assemble the certificate with `certify_cons`/`certify_nil`. Named Props also keep elaboration
  from normalizing long execution terms.
- Use `simp only [...]` with explicit lemmas, plus `rw`/`exact`, over bare `simp` or `aesop` on
  big goals. For finite facts use `decide` or `decide +kernel`, never `native_decide`.
- Never use `sorry`, `admit`, `axiom`, `opaque` stand-ins, `implemented_by` in proved code or
  `set_option debug.skipKernelTC`. Each one fails the audit.
- Keep definitions computable where an entrypoint must run them. Keep PMF semantics noncomputable
  only where they are mathematical.
- If a property cannot be proved, say so. Do not weaken the statement under the same name. A
  counterexample is valuable, so send it in a message.

## 7. Scope is large: reuse existing developments

Requests can be as big as consensus or Bitcoin. Do not rebuild them. Import the existing
development and prove the requested statements from its theorems, adapting with refinement or
threat-context lemmas where the shapes differ.

| Domain | Start at |
|---|---|
| Quorum / consensus | `dovetail/Dovetail/Consensus/Quorum.lean`, `GeneralQuorum.lean`, `QuorumCoalitions.lean` |
| Reliable broadcast | `dovetail/Dovetail/Consensus/ReliableBroadcast/`, `dovetail/docs/RELIABLE_BROADCAST.md` |
| Bitcoin | `dovetail/Dovetail/Consensus/Bitcoin/`, `dovetail/docs/BITCOIN.md`, `BITCOIN_GUIDE.md` |
| Auctions / mechanisms | `dovetail/Dovetail/Examples/Auction*.lean`, `dovetail/Dovetail/Mechanisms/`, `docs/AUCTION_PIPELINE.md` |
| Private queries / DP | `dovetail/Dovetail/Protocol/PrivateService.lean`, `docs/PRIVATE_SELECTION.md` |
| Data access | `dovetail/Dovetail/Exchange/DataAccess.lean`, `Exchange/Reference/Projection.lean` |
| Small services | `dovetail/docs/examples/Quota.lean`, `RetryPayment.lean`, `ExecutableFragment.lean` |

Further indexes:
- `dovetail/protocols/*.json` names every certified bundle and certificate.
- `dovetail/docs/PROTOCOL_CATALOG.md` lists every certified requirement.
- `dovetail/docs/MODULE_INDEX.md` links every module.

A certificate proves its exact propositions only. Check that the theorem you reuse states what the
request needs, including its quantifiers (all programs? all environments? all coalitions?).

### Proposing a library entry

Reusable results go to the Dovetail library with `library_submit(entry, lean_text)`. The entry
follows `dovetail/docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md`: `id` (slug), `kind`
(`property` | `proof` | `primitive`), `title`, `meaning` (markdown, TeX `\[...\]` allowed), `lean`
(`[{name, module, kind}]`, with `module` a file such as `Dovetail/Properties/Trace.lean`), `boundary`
(required for proofs: what the theorem does not cover), `tags` and `related` entry ids.

- **New Lean** (`lean_text`): the file becomes `Dovetail/Library/<PascalId>.lean` (`monotone-counter`
  -> `MonotoneCounter`), and every declaration must be inside `namespace Dovetail.Library.<PascalId>`.
  Import only `Dovetail.*` (not `Dovetail.Exchange.*`) or `Mathlib.*`. `sorry`, `axiom`, `#eval`,
  `set_option`, `macro`/`syntax`/`elab` and `unsafe` are refused.
- **Existing Lean** (no `lean_text`): list declarations that already exist in the Dovetail tree.

The library checks in Lean that every listed name exists and that its axioms are within `propext`,
`Classical.choice` and `Quot.sound`. A rejection returns the Lean diagnostics in `error`. An accepted
entry is machine-checked only, not human reviewed.

## 8. Reading list (in this order, as needed)

1. `dovetail/docs/GETTING_STARTED.md`: Interface, Service, Program, a complete small proof.
2. `dovetail/docs/FORMALIZATION.md`: Arena, strategies, executions, Model/Bundle/Certificate.
3. `dovetail/docs/DSL_REFERENCE.md`: which level to use (Program, Process, Concurrent, Async).
4. `dovetail/docs/PROPERTY_REFERENCE.md`: what each property means exactly.
5. `dovetail/docs/PROTOCOL_PIPELINE.md`: the authoring path and the reusable components.
6. `dovetail/docs/VERIFICATION.md`: the audit, kernel replay, requester-owned specs, threat contexts.
7. Examples: `dovetail/Dovetail/Requests/BinarySurvey.lean`, `dovetail/docs/examples/Quota.lean`,
   `dovetail/Dovetail/Protocol/CertificateBuilders.lean`.

More templates and pitfalls: `references/patterns.md` (next to this file).
