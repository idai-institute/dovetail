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
so that Lake builds and traces them like any other module: `AuditGuarantees`
imports `Main`, and without this Lake could not order that import or rebuild the
audit when the interface changes. -/
lean_lib DovetailAuctions where
  roots := #[`DovetailAuctions, `Main, `VerifyMain]

/-- Building this library runs the guarantee and compiled-code audit; it fails the
build if a cited theorem uses a non-standard axiom or if the executed code reaches
an external implementation outside the Lean core. -/
@[default_target]
lean_lib AuditGuarantees where
  roots := #[`AuditGuarantees]

@[default_target]
lean_exe «dovetail-auctions» where
  root := `Main

/-- Compares a release manifest with `sha256sum` output; the comparison is proved
(`DovetailAuctions.Verify.Manifest`). Lean core only. -/
@[default_target]
lean_exe «verify-artifacts» where
  root := `VerifyMain
