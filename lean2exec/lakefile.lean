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

/-- The verified core facade, the guarantee table and the interface. `Main` (the
executable's root) is a module of this library so that Lake builds and traces it
like any other module: `AuditGuarantees` imports it, and without this Lake could
not order that import or rebuild the audit when the interface changes. -/
lean_lib DovetailAuctions where
  roots := #[`DovetailAuctions, `Main]

/-- Building this library runs the guarantee and compiled-code audit; it fails the
build if a cited theorem uses a non-standard axiom or if the executed code reaches
an external implementation outside the Lean core. -/
@[default_target]
lean_lib AuditGuarantees where
  roots := #[`AuditGuarantees]

@[default_target]
lean_exe «dovetail-auctions» where
  root := `Main
