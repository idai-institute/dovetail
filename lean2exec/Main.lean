import DovetailAuctions.Cli.App

/-! Entry point of `dovetail-auctions`. The interface (`DovetailAuctions.Cli`) is
not proved; every result it prints is computed by `DovetailAuctions.Core`. -/

def main (args : List String) : IO UInt32 := DovetailAuctions.Cli.main args
