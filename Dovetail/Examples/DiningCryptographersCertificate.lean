import Dovetail.Examples.DiningCryptographersBias
import Dovetail.Privacy.DiningCryptographersBoundaries
import Dovetail.Privacy.SecureAggregation
import Dovetail.Protocol.Verification

/-! Certificate for the dining cryptographers. The arena executes the classic
three-party instance: three coins are drawn uniformly at the start, each cryptographer
observes its two coins and its own payer bit, and all three announce in one
round. `actual_arena` identifies the law of that execution with the transcript
used by the instance-level results. The remaining requirements are the general
theorems, each quantified over its own sizes, groups and coalitions, the
boundaries that limit them, and the two results that make the protocol a secure
aggregation scheme. No incentive claim is made: utilities are zero. -/
noncomputable section
namespace Dovetail.Examples.DiningCryptographers
open scoped ENNReal

instance : Nonempty Payer := ⟨Payer.nobody⟩

/-- The table: the three coins and, once made, the three announcements. -/
abbrev Table := Coins × Option (Fin 3 → Bool)

/-- What a cryptographer announces, given whether it paid and the two coins it sees. -/
def speak (paid : Bool) (seen : Bool × Bool) : Bool := Bool.xor (Bool.xor seen.1 seen.2) paid

abbrev arena : Arena 3 where
  State := Table
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => Bool
  View := fun _ => Bool × Bool
  EnvView := Unit
  initial _ := (PMF.uniformOfFintype Coins).map (fun coins => (coins, none))
  step table _ actions := PMF.pure ((table.1, table.2.or (some actions)), [])
  observe i h := ((History.current h).1 i, (History.current h).1 (i + 2))
  envObserve _ := ()

def honest : arena.Profile := fun _ paid seen => PMF.pure (speak paid seen)
def environment : arena.Environment := fun _ => PMF.pure ()

/-- The announcements the honest cryptographers make after history `h`. -/
def spoken (θ : arena.Types) (h : arena.Hist) : Fin 3 → Bool :=
  fun i => speak (θ i) (arena.observe i h)

/-- The history after one honest round. -/
def after (θ : arena.Types) (h : arena.Hist) : arena.Hist :=
  History.advance h () (spoken θ h)
    (((History.current h).1, (History.current h).2.or (some (spoken θ h))), [])

/-- When every cryptographer follows the protocol, the arena's next state from any history is
certain: the history after one honest round. -/
theorem next_honest (θ : arena.Types) (h : arena.Hist) :
    arena.next θ honest environment h = PMF.pure (after θ h) := by
  have together : independent (fun i : Fin 3 => PMF.pure (spoken θ h i)) =
      PMF.pure (spoken θ h) := independent_pure (spoken θ h)
  show ((PMF.pure ()).bind fun e =>
      (independent (fun i : Fin 3 => PMF.pure (spoken θ h i))).bind fun actions =>
        (PMF.pure (((History.current h).1, (History.current h).2.or (some actions)),
          ([] : List Unit))).map (History.advance h e actions)) =
    PMF.pure (History.advance h () (spoken θ h)
      (((History.current h).1, (History.current h).2.or (some (spoken θ h))), []))
  rw [together]
  simp only [PMF.pure_bind, PMF.pure_map]

/-- The executed arena: after one round the table holds uniformly drawn coins and
exactly the announcements of the protocol. -/
theorem actual_arena (θ : arena.Types) :
    (arena.run θ honest environment 1).map History.current =
      (PMF.uniformOfFintype Coins).map
        (fun coins => ((coins, some (fun i => speak (θ i) (coins i, coins (i + 2)))) : Table)) := by
  have step : arena.next θ honest environment = fun h => PMF.pure (after θ h) :=
    funext (next_honest θ)
  show ((((PMF.uniformOfFintype Coins).map (fun coins => ((coins, none) : Table))).map
      History.start).bind (arena.next θ honest environment)).map History.current = _
  rw [step]
  show ((((PMF.uniformOfFintype Coins).map (fun coins => ((coins, none) : Table))).map
      History.start).map (after θ)).map History.current = _
  simp only [PMF.map_comp]
  rfl

/-- For the instance's payer encodings, the executed announcements are `declares`. -/
theorem arena_declares (p : Payer) :
    (arena.run (paid p) honest environment 1).map History.current =
      (PMF.uniformOfFintype Coins).map (fun coins => ((coins, some (declares p coins)) : Table)) :=
  actual_arena (paid p)

def context : OperationalContext arena where
  prior := (PMF.uniformOfFintype Payer).map paid
  environments := {environment}
  environments_nonempty := ⟨environment, rfl⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Verification.Model 3 := ⟨arena, context, honest,
  "Three cryptographers and three coins in a ring: coins drawn uniformly and independently before the round, each coin visible to exactly its two holders, one simultaneous round of announcements on an authenticated broadcast seen identically by all. The arena executes the honest protocol. General requirements quantify over their own party counts, groups and coalitions. Key generation, key secrecy, simultaneity and the absence of side channels are premises, not results. No incentive property is claimed."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/actual-arena-transcript", ∀ θ : arena.Types,
    (arena.run θ honest environment 1).map History.current =
      (PMF.uniformOfFintype Coins).map
        (fun coins => ((coins, some (fun i => speak (θ i) (coins i, coins (i + 2)))) : Table))⟩,
  ⟨"correctness/result-is-sum-of-messages-all-sizes",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] (m : Fin n → G)
      (k : Privacy.DiningCryptographers.Keys (Fin n) G),
      Privacy.DiningCryptographers.result (Privacy.DiningCryptographers.announce m k) =
        ∑ i, m i⟩,
  ⟨"anonymity/complete-graph-all-sizes-and-coalitions",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (C : Finset (Fin n)) (m m' : Fin n → G),
      (∀ i ∈ C, m i = m' i) → ∑ i, m i = ∑ i, m' i →
        Privacy.DiningCryptographers.viewLaw C m = Privacy.DiningCryptographers.viewLaw C m'⟩,
  ⟨"tightness/observation-determines-coalition-messages-and-total",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] (C : Finset (Fin n)) (m m' : Fin n → G)
      (k k' : Privacy.DiningCryptographers.Keys (Fin n) G),
      Privacy.DiningCryptographers.view C m k = Privacy.DiningCryptographers.view C m' k' →
        Privacy.DiningCryptographers.Indistinguishable C m m'⟩,
  ⟨"non-vacuity/two-honest-parties-have-indistinguishable-inputs",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] (C : Finset (Fin n)) (r s : Fin n),
      r ∉ C → s ∉ C → r ≠ s → ∀ g : G, g ≠ 0 →
        ∃ m m' : Fin n → G, m ≠ m' ∧ Privacy.DiningCryptographers.Indistinguishable C m m'⟩,
  ⟨"anonymity/ring-arc-all-lengths",
    ∀ (n : ℕ) (G Ω : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (m m' : Fin (n + 1) → G),
      ∑ t, m t = ∑ t, m' t →
        Privacy.DiningCryptographers.Arc.viewLaw Ω m =
          Privacy.DiningCryptographers.Arc.viewLaw Ω m'⟩,
  ⟨"epistemic/odd-parity-nonpayer-cannot-identify-payer",
    ∀ (i : Fin 3) (p : Payer) (coins : Coins), odd p coins = true → p ≠ payerOf i →
      Knows i (fun p' _ => p' ≠ Payer.nobody ∧ p' ≠ payerOf i) p coins ∧
      ∀ j : Fin 3, j ≠ i → ¬ Knows i (fun p' _ => p' = payerOf j) p coins⟩,
  ⟨"epistemic/even-parity-common-knowledge-nobody-paid",
    ∀ (p : Payer) (coins : Coins), odd p coins = false →
      CommonKnowledge (fun p' _ => p' = Payer.nobody) p coins⟩,
  ⟨"instance/fair-coins-equal-laws-for-hearing-observer",
    ∀ (i : Fin 3) (p q : Payer), p ≠ Payer.nobody → q ≠ Payer.nobody →
      p ≠ payerOf i → q ≠ payerOf i →
        Sampling.law (transcriptState i p) = Sampling.law (transcriptState i q)⟩,
  ⟨"boundary/biased-coin-leaks-while-epistemic-properties-hold",
    (∀ coins : Coins, ∃ seed, biasedCoins seed = coins) ∧
      Sampling.law (biasedTranscript 0 Payer.second) ≠
        Sampling.law (biasedTranscript 0 Payer.third)⟩,
  ⟨"boundary/false-announcement-is-undetectable",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] (m : Fin n → G)
      (k : Privacy.DiningCryptographers.Keys (Fin n) G) (i : Fin n) (x : G),
      Function.update (Privacy.DiningCryptographers.announce m k) i x =
        Privacy.DiningCryptographers.announce
          (Function.update m i (m i + (x - Privacy.DiningCryptographers.announce m k i))) k⟩,
  ⟨"boundary/dropout-hides-remaining-messages",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] (m : Fin n → G)
      (k : Privacy.DiningCryptographers.Keys (Fin n) G) (d r : Fin n), r ≠ d → ∀ g : G,
      ∃ (m' : Fin n → G) (k' : Privacy.DiningCryptographers.Keys (Fin n) G),
        (∀ j, j ≠ d → Privacy.DiningCryptographers.announce m' k' j =
          Privacy.DiningCryptographers.announce m k j) ∧
        m' r = m r + g ∧ ∀ j, j ≠ r → m' j = m j⟩,
  ⟨"boundary/ring-neighbours-expose-single-party",
    ∀ (G Ω : Type) [AddCommGroup G] (m m' : Fin 1 → G)
      (s s' : Ω × Privacy.DiningCryptographers.Arc.Coins 0 G),
      Privacy.DiningCryptographers.Arc.view (n := 0) m s =
        Privacy.DiningCryptographers.Arc.view (n := 0) m' s' → m 0 = m' 0⟩,
  ⟨"aggregation/server-observation-simulated-from-sum",
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (r : Fin n) (m : Fin n → G),
      Privacy.DiningCryptographers.viewLaw (∅ : Finset (Fin n)) m =
        Privacy.SecureAggregation.simulate r (∑ i, m i)⟩,
  ⟨"aggregation/private-sum-gives-private-server-observation",
    ∀ (n : ℕ) (G Input : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (adjacent : Input → Input → Prop) (perturb : Input → PMF (Fin n → G))
      (r : Fin n) (ε : ℝ),
      Properties.DifferentialPrivacy ε 0 adjacent
        (fun x => (perturb x).map (fun m => ∑ i, m i)) →
      Properties.DifferentialPrivacy ε 0 adjacent
        (fun x => (perturb x).bind
          (fun m => Privacy.DiningCryptographers.viewLaw (∅ : Finset (Fin n)) m))⟩]

abbrev bundle : Verification.Bundle 3 := ⟨model, requirements, by simp [requirements], by decide⟩

/-- Every named requirement of the dining cryptographers bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact actual_arena
  · exact fun _ _ _ => Privacy.DiningCryptographers.result_announce
  · exact fun _ _ _ _ _ => Privacy.DiningCryptographers.anonymity
  · exact fun _ _ _ => Privacy.DiningCryptographers.view_determines
  · exact fun _ _ _ => Privacy.DiningCryptographers.indistinguishable_witness
  · exact fun _ _ Ω _ _ _ _ _ _ => Privacy.DiningCryptographers.Arc.anonymity Ω
  · exact formula_one
  · exact formula_two
  · exact transcript_anonymity
  · exact ⟨biased_coins_cover, biased_laws_differ⟩
  · exact fun _ _ _ => Privacy.DiningCryptographers.disruption_is_undetectable
  · exact fun _ _ _ => Privacy.DiningCryptographers.dropout_hides_messages
  · exact fun _ _ _ => Privacy.DiningCryptographers.Arc.single_party_exposed
  · exact fun _ _ _ _ _ => Privacy.SecureAggregation.server_view_simulated
  · exact fun _ _ _ _ _ _ => Privacy.SecureAggregation.server_view_private

end Dovetail.Examples.DiningCryptographers
