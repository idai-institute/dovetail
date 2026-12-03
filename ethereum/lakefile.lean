import Lake
open Lake DSL

package dovetailEthereum where
  leanOptions := #[⟨`autoImplicit, false⟩]

require blanc from git
  "https://github.com/skbaek/blanc.git" @ "251128de090c5b14c655d9be5dfbc7dd35076a92"

lean_lib BallotModel where
  srcDir := ".."
  roots := #[`Dovetail.Ethereum.Ballot, `Dovetail.Ethereum.BallotComposition,
    `Dovetail.Ethereum.BallotStorage,
    `Dovetail.Consensus.UnanimousBallot, `Dovetail.Runtime.Ballot,
    `Dovetail.Protocol.KernelReplay]

@[default_target]
lean_lib DovetailEthereum

@[default_target]
lean_exe «dovetail-evm-audit» where
  root := `DovetailEthereum.Replay
