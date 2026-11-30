import AxiomAudit
import Dovetail.Ethereum.BallotComposition
import DovetailEthereum.Ballot.Specification
import DovetailEthereum.Ballot.Entry
import DovetailEthereum.Ballot.Dispatch
import DovetailEthereum.Ballot.Authorization
import DovetailEthereum.Ballot.ResultGuard
import DovetailEthereum.Ballot.Views
import DovetailEthereum.Ballot.Words
import DovetailEthereum.Ballot.Packed
import DovetailEthereum.Ballot.Decoder
import DovetailEthereum.Ballot.Marks
import DovetailEthereum.Ballot.StorageBridge

/-! Audit every imported first-party declaration and its actual dependency bodies.
The upstream walker rejects missing constants and avoids Lean's cached axiom
summaries. Native-evaluation axioms and sorryAx are not permitted. -/

#union_axioms_of_modules DovetailEthereum [propext, Classical.choice, Quot.sound]
#union_axioms_of_modules Dovetail [propext, Classical.choice, Quot.sound]
