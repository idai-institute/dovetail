import DovetailAuctions.Verify.Cli

/-! Root of the `verify-artifacts` executable. It uses only Lean core: no Mathlib
and no Dovetail code. `AuditGuarantees` requires this file to be exactly this
wrapper. -/

def main (args : List String) : IO UInt32 := DovetailAuctions.Verify.cliMain args
