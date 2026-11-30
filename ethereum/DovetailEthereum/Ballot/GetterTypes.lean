import DovetailEthereum.Ballot.GetterWords

/-! Public getter selectors, recovered entries and required model return values. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc.Lift

/-- The complete public read-only interface of the pinned runtime. -/
inductive Getter where
  | participant (index : Dovetail.Ethereum.Ballot.Participant)
  | specification
  | choices
  | root
  | winningChoice
  | signed (index : Dovetail.Ethereum.Ballot.Participant)
  | finalized
  deriving DecidableEq

/-- All eleven getters form a finite public interface. -/
instance : Fintype Getter where
  elems := {.participant 0, .participant 1, .participant 2, .specification, .choices,
    .root, .winningChoice, .signed 0, .signed 1, .signed 2, .finalized}
  complete getter := by
    cases getter with
    | participant index => fin_cases index <;> simp
    | signed index => fin_cases index <;> simp
    | _ => simp

/-- Exact four-byte selectors of the public storage getters. -/
def Getter.selector : Getter → B256
  | .participant index => if index = 0 then 0x0e7d799c else if index = 1 then 0xe702701f else 0xdc45111c
  | .specification => 0x53100933
  | .choices => 0x240815b7
  | .root => 0xb3eb88e2
  | .winningChoice => 0xa3fcfd43
  | .signed index => if index = 0 then 0xf1cecc5e else if index = 1 then 0x48bf9df1 else 0x84bbf4d0
  | .finalized => 0xb3f05b97

/-- The exact recovered instruction tree entered by each getter selector. -/
def Getter.entry : Getter → SFunc
  | .participant index => if index = 0 then t_00b9_c44 else if index = 1 then t_01a3_c42 else t_0190_c41
  | .specification => t_0132_c47
  | .choices => t_00e9_c45
  | .root => t_016a_c38
  | .winningChoice => t_015d_c49
  | .signed index => if index = 0 then t_01b6_c43 else if index = 1 then t_010f_c46 else t_0149_c48
  | .finalized => t_0173_c39

/-- The model word that each getter must return in its ABI response. -/
def Getter.value (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State) :
    Getter → B256
  | .participant index => (config.participants index).val.toB256
  | .specification => config.specification.val.toB256
  | .choices => config.choices.toB256
  | .root => state.root.val.toB256
  | .winningChoice => state.choice.val.toB256
  | .signed index => abiBool (state.signed index)
  | .finalized => abiBool (decide state.Finalized)

/-- Distinct getters have distinct public selectors. -/
theorem Getter.selector_injective : Function.Injective Getter.selector := by decide +kernel

/-- Every getter selector differs from the state-changing attest selector. -/
theorem Getter.selector_ne_attest (getter : Getter) : getter.selector ≠ (0xd1143450 : B256) := by
  cases getter with
  | participant index => fin_cases index <;> decide +kernel
  | signed index => fin_cases index <;> decide +kernel
  | _ => decide +kernel

end DovetailEthereum.Ballot
