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

@[default_target]
lean_exe «dovetail-auctions» where
  root := `Main
