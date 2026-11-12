import Dovetail.Exchange.DataAccess.Policy
import Dovetail.AdaptivePrivacy
import Mathlib.Probability.Distributions.Geometric

/-! # Differential privacy for data-access agreements

`OnlyLearns f` is exact: the client's view depends on the dataset only through `f`. That is the
right statement when the owner is willing to release `f` itself. It says nothing useful about one
person's row: an exact count or mean changes when a row changes, so a history of exact answers can
be differenced. *Differential privacy* bounds that directly: on two datasets that differ in one row,
every client sees almost the same distribution of results and transcripts.

* `LearnsPrivately ε δ adjacent svc`: for every terminating client program (adaptive, randomized),
  the law of its result and complete transcript is `(ε, δ)`-differentially private in the dataset.
* `learnsPrivately_of_onlyLearns`: an exact guarantee is a `(0, 0)` guarantee for every adjacency
  the entitlement cannot see. `not_learnsPrivately_of_reply`: a deterministic service whose reply
  differs on two adjacent datasets has no finite `ε` at all; noise is necessary.
* `RandCode` and `budgeted`: randomized answering code behind a *privacy budget*. Each query has a
  cost; the service answers while the remaining budget covers the cost and refuses afterwards.
* `learnsPrivately_budgeted`: if every single answer is `cost q`-private, the whole interaction is
  `budget`-private, against every client, however many queries it sends and however it adapts.
  A client program has no bound on its number of calls, so without the budget no finite `ε` holds.
* `noisy`, `noisy_private`: an integer statistic plus two-sided geometric noise (the discrete
  Laplace mechanism) is `Δ * ε`-private when adjacent datasets move the statistic by at most `Δ`.
* `noisyCount`, `learnsPrivately_noisyCount`: counting queries over `Neighbours` (one row added or
  removed), behind a budget.

Trust: `RandCode` is a law, not an executable. The guarantee holds for an executor that draws the
noise freshly for every call, from exactly this law, and reveals nothing but the reply.
-/
noncomputable section
namespace Dovetail.Exchange.DataAccess
open Dovetail.Protocol
open scoped ENNReal NNReal

/-! ## Pointwise likelihood ratios -/

/-- Every outcome is at most `c` times as likely under `p` as under `q`. -/
def RatioLE {α : Type} (c : ℝ≥0∞) (p q : PMF α) : Prop := ∀ x, p x ≤ c * q x

namespace RatioLE
variable {α β : Type}

theorem of_one_le {c : ℝ≥0∞} (hc : 1 ≤ c) (p : PMF α) : RatioLE c p p := fun x => by
  calc p x = 1 * p x := (one_mul _).symm
    _ ≤ c * p x := mul_le_mul_right' hc _

theorem refl (p : PMF α) : RatioLE 1 p p := of_one_le le_rfl p

theorem mono {a b : ℝ≥0∞} {p q : PMF α} (h : RatioLE a p q) (hab : a ≤ b) : RatioLE b p q :=
  fun x => (h x).trans (mul_le_mul_right' hab _)

theorem trans {a b : ℝ≥0∞} {p q r : PMF α} (h₁ : RatioLE a p q) (h₂ : RatioLE b q r) :
    RatioLE (a * b) p r := fun x => by
  calc p x ≤ a * q x := h₁ x
    _ ≤ a * (b * r x) := mul_le_mul_left' (h₂ x) _
    _ = a * b * r x := (mul_assoc _ _ _).symm

/-- Ratios multiply through an adaptive step. -/
theorem bind {a b : ℝ≥0∞} {p q : PMF α} {k k' : α → PMF β} (h : RatioLE a p q)
    (hk : ∀ x, RatioLE b (k x) (k' x)) : RatioLE (a * b) (p.bind k) (q.bind k') :=
  Properties.adaptive_likelihood p q k k' a b h hk

theorem bind_left {a : ℝ≥0∞} {p q : PMF α} (h : RatioLE a p q) (k : α → PMF β) :
    RatioLE a (p.bind k) (q.bind k) := by
  simpa only [mul_one] using h.bind (fun x => refl (k x))

theorem bind_right {b : ℝ≥0∞} (p : PMF α) {k k' : α → PMF β} (hk : ∀ x, RatioLE b (k x) (k' x)) :
    RatioLE b (p.bind k) (p.bind k') := by
  simpa only [one_mul] using (refl p).bind hk

/-- Post-processing cannot increase a ratio. -/
theorem map {a : ℝ≥0∞} {p q : PMF α} (h : RatioLE a p q) (f : α → β) :
    RatioLE a (p.map f) (q.map f) :=
  h.bind_left _

/-- A pointwise ratio bounds every event. -/
theorem event {a : ℝ≥0∞} {p q : PMF α} (h : RatioLE a p q) (B : Set α) :
    p.toOuterMeasure B ≤ a * q.toOuterMeasure B := by
  classical
  exact Sampling.event_bound h B

end RatioLE

/-- Pure differential privacy, read off single outcomes. -/
theorem ratioLE_of_differentialPrivacy {Input Output : Type} {ε : ℝ}
    {adjacent : Input → Input → Prop} {law : Input → PMF Output}
    (h : Properties.DifferentialPrivacy ε 0 adjacent law) {x y : Input} (near : adjacent x y) :
    RatioLE (ENNReal.ofReal (Real.exp ε)) (law x) (law y) := by
  intro out
  simpa [PMF.toOuterMeasure_apply_singleton] using h.2 x y near {out}

theorem differentialPrivacy_of_ratioLE {Input Output : Type} {ε : ℝ} (hε : 0 ≤ ε)
    {adjacent : Input → Input → Prop} {law : Input → PMF Output}
    (h : ∀ x y, adjacent x y → RatioLE (ENNReal.ofReal (Real.exp ε)) (law x) (law y)) :
    Properties.DifferentialPrivacy ε 0 adjacent law := by
  refine ⟨hε, fun x y near B => ?_⟩
  simpa only [add_zero] using (h x y near).event B

/-! ## The property -/

/-- Every client's result-and-transcript law is `(ε, δ)`-differentially private in the private
input. `adjacent` says which two inputs must be hard to tell apart (for datasets: `Neighbours`). -/
def LearnsPrivately {I : Interface} {Data : Type} (ε : ℝ) (δ : ℝ≥0∞)
    (adjacent : Data → Data → Prop) (svc : Data → Service I) : Prop :=
  ∀ (X : Type) (client : Program I X), Properties.DifferentialPrivacy ε δ adjacent (view svc client)

/-- A weaker adjacency, a larger `ε` and a larger `δ` are implied. -/
theorem LearnsPrivately.mono {I : Interface} {Data : Type} {ε ε' : ℝ} {δ δ' : ℝ≥0∞}
    {adjacent adjacent' : Data → Data → Prop} {svc : Data → Service I}
    (h : LearnsPrivately ε δ adjacent svc) (hε : ε ≤ ε') (hδ : δ ≤ δ')
    (hadj : ∀ D D', adjacent' D D' → adjacent D D') : LearnsPrivately ε' δ' adjacent' svc := by
  intro X client
  refine ⟨(h X client).1.trans hε, fun D D' near B => ?_⟩
  calc (view svc client D).toOuterMeasure B
      ≤ ENNReal.ofReal (Real.exp ε) * (view svc client D').toOuterMeasure B + δ :=
        (h X client).2 D D' (hadj D D' near) B
    _ ≤ ENNReal.ofReal (Real.exp ε') * (view svc client D').toOuterMeasure B + δ' :=
        add_le_add (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε)) _) hδ

/-- An exact guarantee is a perfect differential guarantee for every adjacency that the entitlement
cannot see. -/
theorem learnsPrivately_of_onlyLearns {I : Interface} {Data K : Type} {f : Data → K}
    {svc : Data → Service I} (only : OnlyLearns f svc) (adjacent : Data → Data → Prop)
    (h : ∀ D D', adjacent D D' → f D = f D') : LearnsPrivately 0 0 adjacent svc := by
  intro X client
  refine ⟨le_rfl, fun D D' near B => ?_⟩
  rw [only X client D D' (h D D' near)]
  simp

/-- Exact answers are never differentially private: if one reply of a deterministic service differs
on two adjacent datasets, no finite `ε` holds. -/
theorem not_learnsPrivately_of_reply (ε : ℝ) (adjacent : Dataset → Dataset → Prop) (code : Code)
    (D D' : Dataset) (q : Query) (near : adjacent D D') (differ : code D q ≠ code D' q) :
    ¬ LearnsPrivately ε 0 adjacent (service code) := by
  intro h
  have dp := Properties.differential_postprocess adjacent _ Prod.fst ε 0 (h Reply (ask q))
  have bound := dp.2 D D' near {code D q}
  simp only [view_result, ask_run, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply,
    add_zero] at bound
  simp [differ] at bound

/-! ## Randomized code behind a privacy budget -/

/-- Randomized answering code: a law over replies for every dataset and query. -/
abbrev RandCode := Dataset → Query → PMF Reply

/-- The service with a privacy budget. A query is answered while the remaining budget covers its
cost, which is then deducted; afterwards the service refuses with the empty reply. The remaining
budget is service state: it never depends on the dataset. -/
def budgeted (budget : ℝ≥0) (cost : Query → ℝ≥0) (code : RandCode) (data : Dataset) :
    Service interface where
  State := ℝ≥0
  initial := PMF.pure budget
  invoke q left :=
    if cost q ≤ left then (code data q).map (fun reply => (left - cost q, reply))
    else PMF.pure (left, [])

theorem one_le_exp_budget (left : ℝ≥0) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp left) :=
  ENNReal.one_le_ofReal.mpr (Real.one_le_exp left.2)

/-- From any remaining budget `left`, the rest of the interaction has likelihood ratio at most
`exp left`, whatever the client does. -/
theorem budgeted_eval {X : Type} (budget : ℝ≥0) (cost : Query → ℝ≥0) (code : RandCode)
    (D D' : Dataset)
    (h : ∀ q, RatioLE (ENNReal.ofReal (Real.exp (cost q))) (code D q) (code D' q))
    (p : Program interface X) (left : ℝ≥0) :
    RatioLE (α := ℝ≥0 × X) (ENNReal.ofReal (Real.exp left))
      (p.eval (budgeted budget cost code D) left) (p.eval (budgeted budget cost code D') left) := by
  induction p generalizing left with
  | pure x => exact RatioLE.of_one_le (one_le_exp_budget left) _
  | sample n law next ih => exact RatioLE.bind_right law (fun x => ih x left)
  | call q next ih =>
    by_cases hc : cost q ≤ left
    · have split : ENNReal.ofReal (Real.exp left) =
          ENNReal.ofReal (Real.exp (cost q)) * ENNReal.ofReal (Real.exp ((left - cost q : ℝ≥0) : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, NNReal.coe_sub hc]
        congr 2
        ring
      have step := (h q).bind (fun reply => ih reply (left - cost q))
      rw [← split] at step
      simpa only [Program.eval, budgeted, if_pos hc, PMF.bind_map, Function.comp_def] using step
    · simpa only [Program.eval, budgeted, if_neg hc, PMF.pure_bind] using ih [] left

/-- **Budget theorem.** If every answer to `q` is `cost q`-private, then the budgeted service is
`budget`-private against every client: any number of queries, chosen adaptively, in any order. -/
theorem learnsPrivately_budgeted (adjacent : Dataset → Dataset → Prop) (budget : ℝ≥0)
    (cost : Query → ℝ≥0) (code : RandCode)
    (h : ∀ q, Properties.DifferentialPrivacy (cost q) 0 adjacent (fun D => code D q)) :
    LearnsPrivately budget 0 adjacent (budgeted budget cost code) := by
  intro X client
  apply differentialPrivacy_of_ratioLE budget.2
  intro D D' near
  have atoms : ∀ q, RatioLE (ENNReal.ofReal (Real.exp (cost q))) (code D q) (code D' q) :=
    fun q => ratioLE_of_differentialPrivacy (h q) near
  have run := (budgeted_eval budget cost code D D' atoms client.traced budget).map Prod.snd
  simpa only [view, Program.run, budgeted, PMF.pure_bind] using run

/-! ## The geometric mechanism (discrete Laplace) -/

theorem exp_neg_pos_lt_one {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp (-ε) ∧ 1 - Real.exp (-ε) ≤ 1 := by
  have h1 : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.mpr (show -ε < 0 by linarith)
    simpa using this
  have h0 : 0 < Real.exp (-ε) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- One-sided noise: `n` with probability `exp (-ε) ^ n * (1 - exp (-ε))`. -/
def geometricNoise (ε : ℝ) (hε : 0 < ε) : PMF ℕ :=
  ProbabilityTheory.geometricPMF (exp_neg_pos_lt_one hε).1 (exp_neg_pos_lt_one hε).2

theorem geometricNoise_apply (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    geometricNoise ε hε n = ENNReal.ofReal (Real.exp (-ε) ^ n * (1 - Real.exp (-ε))) := by
  simp only [geometricNoise, ProbabilityTheory.geometricPMF, ProbabilityTheory.geometricPMFReal,
    sub_sub_cancel]
  rfl

theorem map_succ_zero (p : PMF ℕ) : p.map Nat.succ 0 = 0 := by
  simp [PMF.map_apply]

theorem map_succ_succ (p : PMF ℕ) (n : ℕ) : p.map Nat.succ (n + 1) = p n := by
  rw [PMF.map_apply, tsum_eq_single n]
  · simp
  · intro m hm
    rw [if_neg]
    intro h
    exact hm (Nat.succ.inj h).symm

/-- Shifting the noise by one costs a factor `exp ε`. -/
theorem geometricNoise_shift (ε : ℝ) (hε : 0 < ε) :
    RatioLE (ENNReal.ofReal (Real.exp ε)) ((geometricNoise ε hε).map Nat.succ)
      (geometricNoise ε hε) := by
  intro n
  cases n with
  | zero => simp [map_succ_zero]
  | succ n =>
    rw [map_succ_succ, geometricNoise_apply, geometricNoise_apply,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply le_of_eq
    congr 1
    have : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    rw [pow_succ]
    calc Real.exp (-ε) ^ n * (1 - Real.exp (-ε))
        = (Real.exp ε * Real.exp (-ε)) * (Real.exp (-ε) ^ n * (1 - Real.exp (-ε))) := by
          rw [this, one_mul]
      _ = Real.exp ε * (Real.exp (-ε) ^ n * Real.exp (-ε) * (1 - Real.exp (-ε))) := by ring

/-- The statistic `c` plus two-sided geometric noise (the difference of two one-sided draws). -/
def noisy (ε : ℝ) (hε : 0 < ε) (c : ℤ) : PMF ℤ :=
  (geometricNoise ε hε).bind fun up => (geometricNoise ε hε).map fun (down : ℕ) => c + (up : ℤ) - (down : ℤ)

theorem noisy_succ_le (ε : ℝ) (hε : 0 < ε) (c : ℤ) :
    RatioLE (ENNReal.ofReal (Real.exp ε)) (noisy ε hε (c + 1)) (noisy ε hε c) := by
  have shape : noisy ε hε (c + 1) = ((geometricNoise ε hε).map Nat.succ).bind fun up =>
      (geometricNoise ε hε).map fun (down : ℕ) => c + (up : ℤ) - (down : ℤ) := by
    rw [PMF.bind_map]
    simp only [noisy, Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    congr 1; funext up; congr 1; funext down; ring
  rw [shape]
  exact (geometricNoise_shift ε hε).bind_left _

theorem noisy_le_succ (ε : ℝ) (hε : 0 < ε) (c : ℤ) :
    RatioLE (ENNReal.ofReal (Real.exp ε)) (noisy ε hε c) (noisy ε hε (c + 1)) := by
  have shape : noisy ε hε c = (geometricNoise ε hε).bind fun up =>
      ((geometricNoise ε hε).map Nat.succ).map fun (down : ℕ) => c + 1 + (up : ℤ) - (down : ℤ) := by
    simp only [noisy, PMF.map_comp, Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one]
    congr 1; funext up; congr 1; funext down; ring
  rw [shape]
  exact RatioLE.bind_right _ (fun up => (geometricNoise_shift ε hε).map _)

theorem exp_nat_mul (ε : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp ((n + 1 : ℕ) * ε)) =
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (n * ε)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem noisy_add_le (ε : ℝ) (hε : 0 < ε) (c : ℤ) (n : ℕ) :
    RatioLE (ENNReal.ofReal (Real.exp (n * ε))) (noisy ε hε (c + n)) (noisy ε hε c) := by
  induction n with
  | zero => simpa using RatioLE.refl (noisy ε hε c)
  | succ n ih =>
    rw [exp_nat_mul]
    have step := (noisy_succ_le ε hε (c + n)).trans ih
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step

theorem noisy_le_add (ε : ℝ) (hε : 0 < ε) (c : ℤ) (n : ℕ) :
    RatioLE (ENNReal.ofReal (Real.exp (n * ε))) (noisy ε hε c) (noisy ε hε (c + n)) := by
  induction n with
  | zero => simpa using RatioLE.refl (noisy ε hε c)
  | succ n ih =>
    rw [exp_nat_mul, mul_comm]
    have step := ih.trans (noisy_le_succ ε hε (c + n))
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step

/-- Moving the statistic by `d` costs a factor `exp (d * ε)`. -/
theorem noisy_ratio (ε : ℝ) (hε : 0 < ε) (c c' : ℤ) :
    RatioLE (ENNReal.ofReal (Real.exp ((c - c').natAbs * ε))) (noisy ε hε c) (noisy ε hε c') := by
  rcases le_total c' c with h | h
  · obtain ⟨n, hn⟩ := Int.le.dest h
    have : (c - c').natAbs = n := by omega
    rw [this, ← hn]
    exact noisy_add_le ε hε c' n
  · obtain ⟨n, hn⟩ := Int.le.dest h
    have : (c - c').natAbs = n := by omega
    rw [this, ← hn]
    exact noisy_le_add ε hε c n

/-- **Geometric mechanism.** If adjacent inputs move the statistic by at most `Δ`, releasing it with
two-sided geometric noise of parameter `ε` is `Δ * ε`-differentially private. -/
theorem noisy_private {Input : Type} (ε : ℝ) (hε : 0 < ε) (adjacent : Input → Input → Prop)
    (stat : Input → ℤ) (Δ : ℕ) (sens : ∀ x y, adjacent x y → (stat x - stat y).natAbs ≤ Δ) :
    Properties.DifferentialPrivacy (Δ * ε) 0 adjacent (fun x => noisy ε hε (stat x)) := by
  apply differentialPrivacy_of_ratioLE (mul_nonneg (Nat.cast_nonneg _) hε.le)
  intro x y near
  refine (noisy_ratio ε hε (stat x) (stat y)).mono (ENNReal.ofReal_le_ofReal ?_)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sens x y near)) hε.le)

/-! ## Counting queries over neighbouring datasets -/

/-- Two datasets are neighbours when one is the other with a single row added. -/
def Neighbours (D D' : Dataset) : Prop :=
  ∃ (before after : List Row) (row : Row),
    (D = before ++ row :: after ∧ D' = before ++ after) ∨
    (D' = before ++ row :: after ∧ D = before ++ after)

theorem neighbours_symm {D D' : Dataset} (h : Neighbours D D') : Neighbours D' D := by
  obtain ⟨before, after, row, h | h⟩ := h
  · exact ⟨before, after, row, Or.inr h⟩
  · exact ⟨before, after, row, Or.inl h⟩

/-- A count moves by at most one between neighbours. -/
theorem countP_neighbours (keep : Row → Bool) {D D' : Dataset} (h : Neighbours D D') :
    ((D.countP keep : ℤ) - (D'.countP keep : ℤ)).natAbs ≤ 1 := by
  obtain ⟨before, after, row, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    · simp only [List.countP_append, List.countP_cons]
      split <;> omega

/-- The reply that carries one integer. -/
def countReply (n : ℤ) : Reply := [[("count", toString n)]]

/-- Randomized code for counting queries: the number of rows `keep q` selects, plus two-sided
geometric noise of parameter `ε`. The client chooses the predicate through its query. -/
def noisyCount (ε : ℝ) (hε : 0 < ε) (keep : Query → Row → Bool) : RandCode :=
  fun data q => (noisy ε hε (data.countP (keep q))).map countReply

theorem noisyCount_private (ε : ℝ) (hε : 0 < ε) (keep : Query → Row → Bool) (q : Query) :
    Properties.DifferentialPrivacy ε 0 Neighbours (fun D => noisyCount ε hε keep D q) := by
  have base := noisy_private ε hε Neighbours (fun D : Dataset => (D.countP (keep q) : ℤ)) 1
    (fun _ _ near => countP_neighbours (keep q) near)
  simp only [Nat.cast_one, one_mul] at base
  exact Properties.differential_postprocess Neighbours _ countReply ε 0 base

/-- Noisy counts behind a budget: every client, asking any counting queries it likes, adaptively and
for as long as it likes, obtains a view that is `budget`-differentially private in every single row.
It gets `⌊budget / ε⌋` answers; after that the service refuses. -/
theorem learnsPrivately_noisyCount (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (budget : ℝ≥0)
    (keep : Query → Row → Bool) :
    LearnsPrivately budget 0 Neighbours (budgeted budget (fun _ => ε) (noisyCount ε hε keep)) :=
  learnsPrivately_budgeted Neighbours budget (fun _ => ε) (noisyCount ε hε keep)
    (fun q => noisyCount_private ε hε keep q)

end Dovetail.Exchange.DataAccess
