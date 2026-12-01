import DovetailEthereum.Ballot.StorageBridge

/-! Storage updates lifted to model states. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- A root-slot write changes the root field and preserves every other slot. -/
theorem represents_root {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (represented : RepresentsWorld config state environment world)
    (root : Dovetail.Ethereum.Ballot.Word) :
    RepresentsWorld config {state with root := root} environment
      (world.setStorVal environment.currentTarget 4 root.val.toB256) := by
  apply represents_write represented rfl
  intro slot other
  have different : slot.toNat ≠ 4 := by
    intro equal
    apply other
    apply B256.toNat_inj
    exact equal.symm
  unfold Dovetail.Ethereum.Ballot.storage
  split <;> simp_all [Dovetail.Ethereum.Ballot.packedResult]

/-- Inserting a canonical choice word changes only the packed choice field. -/
theorem represents_choice {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (represented : RepresentsWorld config state environment world)
    (choice : Dovetail.Ethereum.Ballot.Choice) :
    RepresentsWorld config {state with choice := choice} environment
      (world.setStorVal environment.currentTarget 5
        (choice.val.toB256 ||| (~~~(255 : B256) &&&
          (world.get environment.currentTarget).stor.get 5))) := by
  have stored := represented 5
  change (world.get environment.currentTarget).stor.get 5 =
    (Dovetail.Ethereum.Ballot.packedResult state).toB256 at stored
  rw [stored, Blanc.B256.and_comm, Blanc.B256.or_comm, packed_model, clear_choice, insert_choice]
  apply represents_write represented rfl
  intro slot other
  have different : slot.toNat ≠ 5 := by
    intro equal
    apply other
    apply B256.toNat_inj
    exact equal.symm
  unfold Dovetail.Ethereum.Ballot.storage
  split <;> simp_all [Dovetail.Ethereum.Ballot.packedResult]

/-- A conditional signer update on the abstract registry state. -/
def markState (config : Dovetail.Ethereum.Ballot.Config) (sender : Dovetail.Ethereum.Ballot.Address)
    (state : Dovetail.Ethereum.Ballot.State) (participant : Dovetail.Ethereum.Ballot.Participant) :
    Dovetail.Ethereum.Ballot.State :=
  if sender = config.participants participant then
    {state with signed := Function.update state.signed participant true} else state

private theorem state_ext {a b : Dovetail.Ethereum.Ballot.State}
    (root : a.root = b.root) (choice : a.choice = b.choice) (signed : a.signed = b.signed) : a = b := by
  cases a
  cases b
  cases root
  cases choice
  cases signed
  rfl

private theorem mark_root (config : Dovetail.Ethereum.Ballot.Config)
    (sender : Dovetail.Ethereum.Ballot.Address) (state : Dovetail.Ethereum.Ballot.State)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    (markState config sender state participant).root = state.root := by
  unfold markState
  split <;> rfl

private theorem mark_choice (config : Dovetail.Ethereum.Ballot.Config)
    (sender : Dovetail.Ethereum.Ballot.Address) (state : Dovetail.Ethereum.Ballot.State)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    (markState config sender state participant).choice = state.choice := by
  unfold markState
  split <;> rfl

private theorem mark_signed (config : Dovetail.Ethereum.Ballot.Config)
    (sender : Dovetail.Ethereum.Ballot.Address) (state : Dovetail.Ethereum.Ballot.State)
    (participant i : Dovetail.Ethereum.Ballot.Participant) :
    (markState config sender state participant).signed i =
      (state.signed i || decide (i = participant ∧ config.participants participant = sender)) := by
  by_cases matched : sender = config.participants participant <;>
    by_cases same : i = participant <;>
    simp [markState, Function.update, matched, same, eq_comm]

/-- Updating the three signer flags marks exactly the matching sender. -/
theorem mark_state_all (config : Dovetail.Ethereum.Ballot.Config)
    (sender : Dovetail.Ethereum.Ballot.Address) (state : Dovetail.Ethereum.Ballot.State) :
    markState config sender (markState config sender (markState config sender state 0) 1) 2 =
      {state with signed := fun i => state.signed i || decide (config.participants i = sender)} := by
  apply state_ext
  · simp only [mark_root]
  · simp only [mark_choice]
  · funext i
    rw [mark_signed, mark_signed, mark_signed]
    fin_cases i <;> simp

/-- The complete signer sequence preserves the model representation with the
sender's flag set and every other flag unchanged. -/
theorem marks_represents {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (chain : Nat) (valid : config.Valid chain)
    (sender : Dovetail.Ethereum.Ballot.Address)
    (caller : environment.caller.toB256 = sender.val.toB256)
    (represented : RepresentsWorld config state environment world) :
    RepresentsWorld config
      {state with signed := fun i => state.signed i || decide (config.participants i = sender)}
      environment (markWorld environment (markWorld environment (markWorld environment world
        1 65280 256) 2 16711680 65536) 3 4278190080 16777216) := by
  have first := mark_represents chain valid sender caller represented 0
  have second := mark_represents chain valid sender caller first 1
  have third := mark_represents chain valid sender caller second 2
  change RepresentsWorld config
    (markState config sender (markState config sender (markState config sender state 0) 1) 2)
    environment _ at third
  rw [mark_state_all] at third
  exact third

end DovetailEthereum.Ballot
