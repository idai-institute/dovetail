import Blanc.HistoricalFork

/-! Explicit fork coverage for the ballot proofs, including Amsterdam's state-gas rules. -/

namespace DovetailEthereum

open Jaune Blanc

/-- The ballot supports the four previously covered forks and Amsterdam. -/
def SupportedFork (fork : Fork) : Prop := CoveredFork fork ∨ fork = .amsterdam

instance : DecidablePred SupportedFork := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- All supported ballot forks select EIP-2929 storage access. -/
theorem SupportedFork.rules_access {s : BenvStat} (fork : SupportedFork s.fork) :
    s.rules.access = .eip2929 := by
  rcases fork with old | current
  · exact old.rules_access
  · exact amsterdam_access current

/-- All supported ballot forks enable the word-shift instructions. -/
theorem SupportedFork.rules_shifts {s : BenvStat} (fork : SupportedFork s.fork) :
    s.rules.op.shifts = true := by
  rcases fork with old | current
  · exact old.rules_shifts
  · exact amsterdam_shifts current

end DovetailEthereum
