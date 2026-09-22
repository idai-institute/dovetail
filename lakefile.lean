import Lake
open Lake DSL

package dovetail where
  version := v!"0.4.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

require Duper from git
  "https://github.com/leanprover-community/duper.git" @
  "0f56e6f6463c4d8d406de52cc69b29036e4bed7b"

@[default_target]
lean_lib Dovetail

lean_exe «auction-demo» where
  root := `AuctionDemo

lean_exe «use-cases-demo» where
  root := `UseCasesDemo

lean_exe «reliable-broadcast-demo» where
  root := `ReliableBroadcastDemo

lean_exe «frontier-demo» where
  root := `FrontierDemo

lean_exe «cost-sharing-demo» where
  root := `CostSharingDemo

lean_exe «fragment-funding-demo» where
  root := `FragmentFundingDemo

lean_exe «bitcoin-demo» where
  root := `BitcoinDemo

lean_exe «bitcoin-wire-demo» where
  root := `BitcoinWireDemo

lean_exe «dovetail-audit» where
  root := `DovetailAudit

lean_exe «participatory-budgeting-demo» where
  root := `ParticipatoryBudgetingDemo

lean_exe «rust-machine-audit» where
  root := `RustMachineAudit
