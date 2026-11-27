import DovetailAuctions.Cli.App

/-! Entry point of `dovetail-auctions`. The interface (`DovetailAuctions.Cli`) is
not proved; every mechanism result it prints is computed by `DovetailAuctions.Core`.
`AuditGuarantees` requires this file to be exactly this wrapper. -/

def main (args : List String) : IO UInt32 := DovetailAuctions.Cli.main args
