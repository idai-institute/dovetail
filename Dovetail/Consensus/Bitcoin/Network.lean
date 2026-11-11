import Dovetail.Consensus.Bitcoin.ForkChoice
import Dovetail.Protocol.Verification

/-! A population of validating full nodes receiving adversarially scheduled
candidate branches. No fair-delivery or mining-rate assumption is built in.
The environment may suppress, duplicate, reorder, or fabricate submissions.
This is an asynchronous delivery model, not a network security proof. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.Network

def deliver {nodes : ℕ} (p : Primitives) (now : ℕ)
    (message : Option (Fin nodes × List Block)) (s : Fin nodes → Node) : Fin nodes → Node :=
  match message with
  | none => s
  | some (i, chain) => Function.update s i (submit p now chain (s i)).1

abbrev arena (nodes : ℕ) (p : Primitives) (now : ℕ) : Arena nodes where
  State := Fin nodes → Node
  Event := Fin nodes × Admission
  Action := fun _ => Unit
  EnvAction := Option (Fin nodes × List Block)
  PrivateType := fun _ => Unit
  View := fun _ => Node
  EnvView := Fin nodes → Node
  initial _ := PMF.pure (fun _ => initialNode)
  step s message _ := PMF.pure (deliver p now message s,
    match message with | none => [] | some (i, chain) => [(i, (submit p now chain (s i)).2)])
  observe i h := History.current h i
  envObserve := History.current

theorem deliver_validated {nodes : ℕ} (p : Primitives) (now : ℕ)
    (message : Option (Fin nodes × List Block)) (s : Fin nodes → Node)
    (hs : ∀ i, Validated p now (s i)) : ∀ i, Validated p now (deliver p now message s i) := by
  cases message with
  | none => exact hs
  | some m =>
    intro i
    by_cases hi : i = m.1
    · subst i; simpa [deliver] using submit_validated p now m.2 (s m.1) (hs m.1)
    · simpa [deliver, hi] using hs i

theorem validation_invariant (nodes : ℕ) (p : Primitives) (now : ℕ)
    (θ : (arena nodes p now).Types) :
    (arena nodes p now).Invariant θ (fun s => ∀ i, Validated p now (s i)) where
  initial := by
    intro s h
    have eq : s = fun _ => initialNode := by simpa [arena] using h
    subst s; intro i; rfl
  preserved := by
    intro s next hs ⟨message, actions, events, h⟩
    have hn : next = deliver p now message s := by
      have hh := h
      simp only [arena, PMF.mem_support_pure_iff, Prod.mk.injEq] at hh
      exact hh.1
    rw [hn]
    exact deliver_validated p now message s hs

theorem all_nodes_supply_cap (nodes : ℕ) (p : Primitives) (now : ℕ)
    (θ : (arena nodes p now).Types) (σ : (arena nodes p now).Profile)
    (η : (arena nodes p now).Environment) (t : ℕ) :
    ∀ h ∈ ((arena nodes p now).run θ σ η t).support, ∀ i,
      balance (History.current h i).state.utxo + initialSubsidy ≤ scheduledSupply := by
  intro h hh i
  have hv := (arena nodes p now).run_invariant (validation_invariant nodes p now θ) σ η t h hh i
  exact replay_supply_cap p now _ _ hv

abbrev model (nodes : ℕ) (p : Primitives) (now : ℕ) : Verification.Model nodes where
  arena := arena nodes p now
  context := {
    prior := PMF.pure (fun _ => ())
    environments := Set.univ
    environments_nonempty := ⟨fun _ => PMF.pure none, Set.mem_univ _⟩
    horizon := 0
    utility := fun _ _ _ => 0
    outside := fun _ _ => 0
    integrable := by intros; simpa using summable_zero }
  honest := fun _ _ _ => PMF.pure ()
  substrate := "Full nodes execute the specified verifier; arbitrary candidate delivery, fixed admission clock, explicit unproved cryptographic/resource primitives. No economic or network liveness claim."

end Dovetail.Consensus.Bitcoin.Network
