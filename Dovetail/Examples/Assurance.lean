import Dovetail.Core
import Mathlib.Algebra.BigOperators.Fin
import Dovetail.PerfectInformation
import Dovetail.StrategyUpdate
import Dovetail.Temporal
import Dovetail.Properties.Trace

/-! Four players fund a project costing 40. Each has 10 and values activation at 16.
    A fixed-order, authenticated escrow asks each player once. Decline or timeout
    refunds; the fourth pledge atomically pays and activates. There are no fees.

    The state is a compressed ledger: `open k` means exactly the first k players
    have pledged. Wallets, escrow and payment are derived from that state. This is
    a verified abstract primitive, not a verification of a ledger implementation. -/
namespace Dovetail.Examples.Assurance
open scoped BigOperators
abbrev Player := Fin 4
abbrev Choices := Player → Bool

inductive State where
  | open (nextPlayer : Player)
  | aborted
  | funded
  deriving DecidableEq, Fintype

inductive Event where
  | pledge (player : Player)
  | refund
  | activate
  deriving DecidableEq

def wallets (s : State) (i : Player) : ℕ :=
  match s with
  | .open k => if i.val < k.val then 0 else 10
  | .aborted => 10
  | .funded => 0
def escrow : State → ℕ
  | .open k => 10 * k.val
  | _ => 0
def paid : State → ℕ
  | .funded => 40
  | _ => 0
def activated (s : State) : Prop := s = .funded
def done (s : State) : Prop := s = .funded ∨ s = .aborted

def transition (s : State) (timeout : Bool) (a : Choices) : State :=
  match s with
  | .open k =>
      if timeout then .aborted
      else if a k then
        if h : k.val + 1 < 4 then .open ⟨k.val + 1, h⟩ else .funded
      else .aborted
  | .aborted => .aborted
  | .funded => .funded

def emitted (s : State) (timeout : Bool) (a : Choices) : List Event :=
  match s with
  | .open k =>
      if timeout then [.refund]
      else if a k then
        if k.val + 1 < 4 then [.pledge k] else [.pledge k, .activate]
      else [.refund]
  | _ => []

noncomputable abbrev arena : Arena 4 where
  State := State
  Event := Event
  Action := fun _ => Bool
  EnvAction := Bool
  PrivateType := fun _ => Unit
  View := fun _ => State
  EnvView := State
  initial := fun _ => PMF.pure (.open 0)
  step := fun s e a => PMF.pure (transition s e a, emitted s e a)
  observe := fun _ h => History.current h
  envObserve := History.current

noncomputable def honest : arena.Profile := fun _ _ _ => PMF.pure true
noncomputable def noTimeout : arena.Environment := fun _ => PMF.pure false

def LedgerIdentity (s : State) : Prop :=
  (∑ i : Player, wallets s i) + escrow s + paid s = 40

theorem ledger_identity (s : State) : LedgerIdentity s := by
  cases s with
  | «open» k => fin_cases k <;> norm_num [LedgerIdentity, wallets, escrow, paid, Fin.sum_univ_succ]
  | aborted => norm_num [LedgerIdentity, wallets, escrow, paid, Fin.sum_univ_succ]
  | funded => norm_num [LedgerIdentity, wallets, escrow, paid, Fin.sum_univ_succ]

theorem ledger_identity_invariant (θ : arena.Types) : arena.Invariant θ LedgerIdentity :=
  ⟨fun s _ => ledger_identity s, fun _ s' _ _ => ledger_identity s'⟩

/-- The derived wallet/escrow formulas satisfy the accounting identity on all runs;
this does not verify a materialized payment implementation. -/
theorem arbitrary_strategies_ledger_identity (θ : arena.Types) (σ : arena.Profile)
    (η : arena.Environment) (t : ℕ) (h : arena.Hist) (hh : h ∈ (arena.run θ σ η t).support) :
    LedgerIdentity (History.current h) :=
  arena.run_invariant (ledger_identity_invariant θ) σ η t h hh

theorem atomic_settlement (s : State) :
    activated s ↔ paid s = 40 ∧ ∀ i, wallets s i = 0 := by
  cases s <;> simp [activated, paid, wallets]
theorem abort_refunds : (∀ i, wallets .aborted i = 10) ∧ escrow .aborted = 0 ∧ paid .aborted = 0 :=
  ⟨fun _ => rfl, rfl, rfl⟩
theorem finality (e : Bool) (a : Choices) : transition .funded e a = .funded := rfl
theorem abort_absorbing (e : Bool) (a : Choices) : transition .aborted e a = .aborted := rfl

def rank : State → ℕ
  | .open k => 4 - k.val
  | _ => 0

theorem rank_decreases (s : State) (e : Bool) (a : Choices) (h : ¬ done s) :
    rank (transition s e a) < rank s := by
  cases s with
  | «open» k =>
      have hk := k.isLt
      simp only [transition]
      split
      · simp only [rank]; omega
      · split
        · split
          · simp only [rank]; omega
          · simp only [rank]; omega
        · simp only [rank]; omega
  | aborted => exact False.elim (h (Or.inr rfl))
  | funded => exact False.elim (h (Or.inl rfl))

theorem termination_within_four (ρ : Trace State) (h₀ : ρ 0 = .open 0)
    (steps : ∀ t, ∃ e a, ρ (t + 1) = transition (ρ t) e a) :
    ∃ t ≤ 4, done (ρ t) := by
  have h := Temporal.rank_termination (ρ := ρ) (rank := rank) (done := done) (by
    intro t ht
    obtain ⟨e, a, he⟩ := steps t
    rw [he]
    exact rank_decreases _ _ _ ht)
  simpa [h₀, rank] using h

/-- Pure reduced strategies: each player has exactly one decision node, reached
    after all preceding players pledge. Nonacting players' action components are ignored. -/
def pureRun (σ : Choices) : ℕ → State
  | 0 => .open 0
  | n + 1 => transition (pureRun σ n) false σ

noncomputable def pureProfile (σ : Choices) : arena.Profile :=
  fun i _ _ => PMF.pure (σ i)
def historyRun (σ : Choices) : ℕ → arena.Hist
  | 0 => History.start (.open 0)
  | n + 1 =>
      let h := historyRun σ n
      History.advance h false σ
        (transition (History.current h) false σ, emitted (History.current h) false σ)

theorem run_deterministic (θ : arena.Types) (σ : Choices) (t : ℕ) :
    arena.run θ (pureProfile σ) noTimeout t = PMF.pure (historyRun σ t) := by
  induction t with
  | zero => simp [Arena.run, arena, historyRun, PMF.pure_map]
  | succ t ih =>
      simp only [Arena.run, ih, PMF.pure_bind]
      simp [Arena.next, pureProfile, noTimeout, arena, independent_pure,
        PMF.pure_bind, PMF.pure_map, historyRun]

theorem current_historyRun (σ : Choices) (t : ℕ) :
    History.current (historyRun σ t) = pureRun σ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [historyRun, History.current_advance, pureRun, ih]

def allJoin : Choices := fun _ => true
def allDecline : Choices := fun _ => false
def Success (σ : Choices) : Prop := ∀ i, σ i = true
instance (σ : Choices) : Decidable (Success σ) := inferInstanceAs (Decidable (∀ i, σ i = true))

theorem honest_run_funds : pureRun allJoin 4 = .funded := rfl
theorem honest_funding_law (θ : arena.Types) :
    (arena.run θ honest noTimeout 4).map History.current = PMF.pure State.funded := by
  change (arena.run θ (pureProfile allJoin) noTimeout 4).map History.current = _
  rw [run_deterministic, PMF.pure_map, current_historyRun, honest_run_funds]
theorem pureRun_funds_iff (σ : Choices) : pureRun σ 4 = .funded ↔ Success σ := by
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
    simp [pureRun, transition, Success, Fin.forall_fin_succ, h0, h1, h2, h3]

/-- Terminal utility is value minus the player's net payment. All defined outcomes
    give every player either 6 (activation) or 0 (refund). -/
def terminalUtility (s : State) (i : Player) : ℝ :=
  match s with
  | .funded => 16 - 10
  | .aborted => 0
  | .open _ => (wallets s i : ℝ) - 10

noncomputable abbrev game : StrategicGame Player where
  Strategy := fun _ => Bool
  payoff σ _ := if Success σ then 6 else 0

theorem payoff_matches_execution (σ : Choices) (i : Player) :
    game.payoff σ i = terminalUtility (pureRun σ 4) i := by
  change (if Success σ then (6 : ℝ) else 0) = _
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
    simp [pureRun, transition, Success, terminalUtility, Fin.forall_fin_succ, h0, h1, h2, h3]
  norm_num

theorem payoff_bounded (σ : Choices) (i : Player) : game.payoff σ i ≤ 6 := by
  dsimp [game]
  split_ifs <;> norm_num
theorem honest_payoff (i : Player) : game.payoff allJoin i = 6 := by simp [game, Success, allJoin]
theorem honest_nash : game.Nash allJoin := by
  intro i τ
  rw [honest_payoff]
  exact payoff_bounded _ _
theorem honest_ir : game.IndividuallyRational (fun _ => 0) allJoin := by
  intro i
  rw [honest_payoff]
  norm_num

/-- Stronger than checking only unilateral changes: every alternative pure
    profile gives each player at most its honest utility. -/
theorem no_member_gain (τ : Choices) (i : Player) : game.payoff τ i ≤ game.payoff allJoin i := by
  rw [honest_payoff]
  exact payoff_bounded _ _
theorem transferable_coalition_resistance (k : ℕ) :
    game.TransferableCoalitionResistant k allJoin := by
  intro C _ τ _
  exact Finset.sum_le_sum (fun i _ => no_member_gain τ i)

theorem terminal_utility_bounded (s : State) (i : Player) : terminalUtility s i ≤ 6 := by
  cases s with
  | «open» k =>
      simp only [terminalUtility, wallets]
      split_ifs <;> norm_num
  | aborted => norm_num [terminalUtility]
  | funded => norm_num [terminalUtility]

/-- An upper bound against *any* randomized distribution of ledger outcomes;
    this even includes distributions no feasible coalition can induce. -/
noncomputable def outcomePayoff (p : PMF State) (i : Player) : ℝ :=
  ∑ s, (p s).toReal * terminalUtility s i

theorem probability_weights_sum (p : PMF State) : ∑ s, (p s).toReal = 1 := by
  rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq (fun s => p.apply_ne_top s),
    p.tsum_coe]
  norm_num

theorem randomized_payoff_bounded (p : PMF State) (i : Player) : outcomePayoff p i ≤ 6 := by
  calc
    outcomePayoff p i ≤ ∑ s, (p s).toReal * 6 :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (terminal_utility_bounded s i) ENNReal.toReal_nonneg)
    _ = 6 := by rw [← Finset.sum_mul, probability_weights_sum, one_mul]

noncomputable abbrev outcomeCoalitions : CoalitionModel game where
  Deviation := fun _ => PMF State
  payoff := fun _ _ p i => outcomePayoff p i

theorem randomized_no_member_gain (k : ℕ) : outcomeCoalitions.NoMemberGain k allJoin := by
  intro C _ p i _
  change outcomePayoff p i ≤ game.payoff allJoin i
  rw [honest_payoff]
  exact randomized_payoff_bounded p i

theorem randomized_transferable_resistance (k : ℕ) :
    outcomeCoalitions.Transferable k allJoin :=
  outcomeCoalitions.member_implies_transferable (randomized_no_member_gain k)

/-- The subgame beginning at player k, after prior pledges are escrowed.
    Prior players have dummy actions; their eventual utilities are still 0 or 6. -/
def ContinuationSuccess (k : Player) (σ : Choices) : Prop :=
  ∀ j : Player, k.val ≤ j.val → σ j = true
instance (k : Player) (σ : Choices) : Decidable (ContinuationSuccess k σ) :=
  inferInstanceAs (Decidable (∀ j : Player, k.val ≤ j.val → σ j = true))

noncomputable abbrev continuation (k : Player) : StrategicGame Player where
  Strategy := fun _ => Bool
  payoff σ _ := if ContinuationSuccess k σ then 6 else 0
def ContinuationOptimal (σ : Choices) : Prop := ContinuationNash game continuation (fun _ σ => σ) σ

theorem all_decline_is_nash : game.Nash allDecline := by
  intro i b
  dsimp only [game, StrategicGame.change]
  fin_cases i <;> cases b <;>
    simp [Success, allDecline, Fin.forall_fin_succ]

/-- Backward induction is checked at every one of the four subgames, including
    subgames reached with probability zero under the proposed profile. -/
theorem continuation_forces_join (σ : Choices) (k : Player)
    (hN : (continuation k).Nash σ)
    (later : ∀ j : Player, k.val < j.val → σ j = true) : ContinuationSuccess k σ := by
  classical
  have hchange : ContinuationSuccess k ((continuation k).change σ k true) := by
    intro j hj
    by_cases he : j = k
    · subst j
      simp [StrategicGame.change]
    · have hne : j.val ≠ k.val := fun hv => he (Fin.ext hv)
      simpa [StrategicGame.change, he] using later j (by omega)
  have hdev := hN k true
  change (if ContinuationSuccess k ((continuation k).change σ k true) then (6 : ℝ) else 0) ≤
    (if ContinuationSuccess k σ then 6 else 0) at hdev
  by_contra hn
  rw [if_pos hchange, if_neg hn] at hdev
  norm_num at hdev

theorem continuation_optimal_iff (σ : Choices) : ContinuationOptimal σ ↔ Success σ := by
  constructor
  · intro h
    change ∀ k, (continuation k).Nash σ at h
    have induction_bound : ∀ m : ℕ, ∀ k : Player, 4 - k.val ≤ m → σ k = true := by
      intro m
      induction m with
      | zero =>
          intro k hk
          have := k.isLt
          omega
      | succ m ih =>
          intro k hk
          have hs := continuation_forces_join σ k (h k) (by
            intro j hj
            apply ih j
            have := j.isLt
            have := k.isLt
            omega)
          exact hs k le_rfl
    exact fun k => induction_bound 4 k (by omega)
  · intro hs
    intro k i τ
    change (if ContinuationSuccess k ((continuation k).change σ i τ) then (6 : ℝ) else 0) ≤
      (if ContinuationSuccess k σ then 6 else 0)
    have hk : ContinuationSuccess k σ := fun j _ => hs j
    rw [if_pos hk]
    split_ifs <;> norm_num

/-- The actual escrow transition system, with one public decision node per player.
    Timeout-free play is the strategic context; adversarial timeouts were handled
    separately by the safety/termination theorems above. -/
abbrev extensive : RankedGame Player where
  State := State
  Action := fun _ => Bool
  initial := .open 0
  turn s := match s with | .open k => k | _ => 0
  terminal s := match s with | .open _ => false | _ => true
  step s action := transition s false (fun _ => action)
  rank := rank
  decreases s action ongoing := rank_decreases s false (fun _ => action) (by
    cases s <;> simp_all [done])
  utility := terminalUtility

def contingent (σ : Choices) : extensive.Profile := fun i _ => σ i
def choicesAtNodes (σ : Player → State → Bool) : Choices := fun i => σ i (.open i)

private theorem finish_open (σ : Player → State → Bool) (k : Player) (fuel : ℕ) :
    extensive.finish σ (.open k) (fuel + 1) =
      extensive.finish σ (transition (.open k) false (fun _ => σ k (.open k))) fuel := rfl
private theorem finish_funded (σ : Player → State → Bool) (fuel : ℕ) :
    extensive.finish σ .funded fuel = .funded := by cases fuel <;> rfl
private theorem finish_aborted (σ : Player → State → Bool) (fuel : ℕ) :
    extensive.finish σ .aborted fuel = .aborted := by cases fuel <;> rfl
private theorem finish_zero (σ : Player → State → Bool) (s : State) :
    extensive.finish σ s 0 = s := rfl

/-- This calculation connects the old compact payoff table to real continuation
    executions. The generic equilibrium definition no longer trusts that table. -/
theorem continuation_payoff (σ : Player → State → Bool) (k i : Player) :
    (extensive.gameAt (.open k)).payoff σ i =
      (continuation k).payoff (choicesAtNodes σ) i := by
  change terminalUtility (extensive.finish σ (.open k) (4 - k.val)) i =
    if ContinuationSuccess k (choicesAtNodes σ) then 6 else 0
  fin_cases k <;>
    simp +contextual [finish_open, finish_funded, finish_aborted, finish_zero, transition,
      terminalUtility, ContinuationSuccess, choicesAtNodes, apply_ite, ite_and,
      Fin.forall_fin_succ, Fin.succ, Fin.reduceFinMk, Fin.val_ofNat] <;> norm_num [Fin.val_ofNat]
  all_goals
    repeat intro _
    rfl

theorem choices_update (σ : Player → State → Bool) (i : Player) (d : State → Bool) :
    choicesAtNodes (Function.update σ i d) =
      Function.update (choicesAtNodes σ) i (d (.open i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [choicesAtNodes]
  · simp [choicesAtNodes, Function.update_of_ne h]

@[simp] theorem choicesAtNodes_contingent (σ : Choices) :
    choicesAtNodes (contingent σ) = σ := rfl

/-- Quantifies over every public state and all contingent pure continuation
    policies, including deviations from states never reached by the candidate. -/
def SPE (σ : Choices) : Prop := extensive.SubgamePerfect (contingent σ)

theorem spe_iff_continuation_optimal (σ : Choices) : SPE σ ↔ ContinuationOptimal σ := by
  constructor
  · intro h k i action
    have bound := h (.open k) i (fun _ => action)
    rw [StrategicGame.change_eq_update] at bound
    rw [continuation_payoff, continuation_payoff, choices_update] at bound
    simp only [StrategicGame.change_eq_update, choicesAtNodes_contingent] at bound ⊢
    convert bound using 2 <;> rfl
  · intro h s i deviation
    cases s with
    | «open» k =>
      rw [StrategicGame.change_eq_update]
      rw [continuation_payoff, continuation_payoff, choices_update]
      have hk := h k i (deviation (.open i))
      simp only [StrategicGame.change_eq_update, choicesAtNodes_contingent] at hk ⊢
      convert hk using 2 <;> rfl
    | aborted => exact le_rfl
    | funded => exact le_rfl

theorem spe_iff_all_join (σ : Choices) : SPE σ ↔ Success σ :=
  (spe_iff_continuation_optimal σ).trans (continuation_optimal_iff σ)

theorem honest_spe : SPE allJoin := (spe_iff_all_join _).mpr (fun _ => rfl)
theorem unique_spe_outcome (σ : Choices) (h : SPE σ) : pureRun σ 4 = .funded :=
  (pureRun_funds_iff σ).mpr ((spe_iff_all_join σ).mp h)
theorem all_decline_not_spe : ¬ SPE allDecline := by
  simp [spe_iff_all_join, Success, allDecline]

end Dovetail.Examples.Assurance
