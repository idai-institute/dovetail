import Lake
open Lake DSL

/-! `dovetail-auctions`: a terminal executable that runs Dovetail's proved
auction and market mechanisms. See `PLAN.md` and `docs/USER_GUIDE.md`.

This is a separate Lake package so that nothing in the root package changes.
It shares the root package's dependency checkout (`packagesDir`), so Mathlib is
neither cloned nor rebuilt again. -/
package dovetailAuctions where
  version := v!"0.1.0"
  packagesDir := "../.lake/packages"
  leanOptions := #[⟨`autoImplicit, false⟩]

require dovetail from ".."

/-- The verified core facade, the guarantee table, the interface and the artifact
verifier. The executables' roots (`Main`, `VerifyMain`) are modules of this library
so that Lake builds and traces them like any other module. -/
lean_lib DovetailAuctions where
  roots := #[`DovetailAuctions, `Main, `VerifyMain]

/-- The executables' root files, which the audit pins verbatim. Listing them here
makes Lake rerun the audit when either changes. -/
input_file mainSource where
  path := "Main.lean"
  text := true

input_file verifyMainSource where
  path := "VerifyMain.lean"
  text := true

/-- Building this library runs the guarantee and compiled-code audit; it fails the
build if a cited theorem uses a non-standard axiom or if the executed code reaches
an external implementation outside the Lean core (see `AuditGuarantees.lean`).
Both executables need it, so `lake build dovetail-auctions` cannot skip it. -/
@[default_target]
lean_lib AuditGuarantees where
  roots := #[`AuditGuarantees]
  needs := #[mainSource, verifyMainSource]

@[default_target]
lean_exe «dovetail-auctions» where
  root := `Main
  needs := #[AuditGuarantees]

/-- Compares a release manifest with `sha256sum` output; the comparison is proved
(`DovetailAuctions.Verify.Manifest`). Lean core only. -/
@[default_target]
lean_exe «verify-artifacts» where
  root := `VerifyMain
  needs := #[AuditGuarantees]

/-- `lake build verified`: the official verified build (`scripts/build_verified.py`).
It authenticates a signed release manifest (configured by the `DOVETAIL_*`
environment variables), rebuilds from a fresh copy of the signed commit, checks
every input and output against the manifest, and only then publishes
`dist/dovetail-auctions`. It is never cached: each invocation runs every check. Not
a default target. -/
target verified pkg : Unit := Job.async do
  let program := pkg.dir / "scripts" / "build_verified.py"
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", program.toString],
    stdin := .null, stdout := .inherit, stderr := .inherit }
  let code ← child.wait
  if code != 0 then
    error s!"the verified build failed (exit {code}); lean2exec/dist/ holds no executable"
