import Lake
open Lake DSL

package dovetail where
  version := v!"0.4.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "d13f23b723b8a846827a245b89c10fc7d3f11612" -- keep: v4.34.1

require Duper from git
  "https://github.com/leanprover-community/duper.git" @
  "9e09cd05fd541d6cef4c485882b7978d32c7e0a3" -- keep: v4.34.1

@[default_target]
lean_lib Dovetail

lean_exe «auction-demo» where
  root := `AuctionDemo
  srcDir := "demos"

lean_exe «use-cases-demo» where
  root := `UseCasesDemo
  srcDir := "demos"

lean_exe «reliable-broadcast-demo» where
  root := `ReliableBroadcastDemo
  srcDir := "demos"

lean_exe «frontier-demo» where
  root := `FrontierDemo
  srcDir := "demos"

lean_exe «cost-sharing-demo» where
  root := `CostSharingDemo
  srcDir := "demos"

lean_exe «fragment-funding-demo» where
  root := `FragmentFundingDemo
  srcDir := "demos"

lean_exe «bitcoin-demo» where
  root := `BitcoinDemo
  srcDir := "demos"

lean_exe «bitcoin-wire-demo» where
  root := `BitcoinWireDemo
  srcDir := "demos"

lean_exe «dovetail-audit» where
  root := `DovetailAudit

lean_exe «participatory-budgeting-demo» where
  root := `ParticipatoryBudgetingDemo
  srcDir := "demos"

lean_exe «dining-cryptographers-demo» where
  root := `DiningCryptographersDemo
  srcDir := "demos"

lean_exe «market-maker-demo» where
  root := `MarketMakerDemo
  srcDir := "demos"

lean_exe «commit-reveal-beacon-demo» where
  root := `CommitRevealDemo
  srcDir := "demos"

lean_exe «transaction-fee-demo» where
  root := `TransactionFeeDemo
  srcDir := "demos"

lean_exe «selfish-mining-demo» where
  root := `SelfishMiningDemo
  srcDir := "demos"

lean_exe «timelock-swap-demo» where
  root := `TimelockSwapDemo
  srcDir := "demos"

lean_exe «schelling-oracle-demo» where
  root := `SchellingOracleDemo
  srcDir := "demos"

lean_exe «threshold-sharing-demo» where
  root := `ThresholdSharingDemo
  srcDir := "demos"

lean_exe «accountable-consensus-demo» where
  root := `AccountableConsensusDemo
  srcDir := "demos"

lean_exe «randomised-agreement-demo» where
  root := `RandomisedAgreementDemo
  srcDir := "demos"


lean_exe «rust-machine-audit» where
  root := `RustMachineAudit

lean_exe «dovetail-node-core» where
  root := `DovetailNodeCore
  moreLinkArgs := #["-Wl,--strip-all"]
