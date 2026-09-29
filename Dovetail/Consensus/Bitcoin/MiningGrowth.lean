import Dovetail.Consensus.Bitcoin.MiningExecution
import Dovetail.Consensus.Bitcoin.AdaptiveMining
import Mathlib.Data.Finset.Lattice.Fold

/-! Connected finite-query chain-work growth for dissemination epochs.
Each epoch processes adversarial deliveries, tries one uniformly sampled
candidate on a selected node's actual tip, processes a rushing response, and
delivers any discovered branch to every node before the next epoch. Nodes need
not agree on their chains. Arbitrary private memory may affect future plans.

Epochs are not wall-clock seconds. This model enforces complete dissemination
between trials; a bounded-delay concurrent-mining refinement, adversarial hash
budgets, common prefix and chain quality remain separate obligations. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.Mining
open scoped ENNReal NNReal

variable {nodes : ℕ} {Seed Memory : Type}

structure Session (nodes : ℕ) (Memory : Type) where
  views : Nodes (nodes + 1)
  memory : Memory

/-- The plan is chosen before sampling the next seed. Its response may inspect
that seed and the result of validation, but cannot inspect future samples. -/
structure Plan (nodes : ℕ) (Seed Memory : Type) where
  before : List (Message (nodes + 1))
  miner : Fin (nodes + 1)
  candidate : Seed → Block
  response : Seed → Option Node → List (Message (nodes + 1))
  remember : Seed → Option Node → Memory

def publication (found : Option Node) : List (Message (nodes + 1)) :=
  match found with
  | none => []
  | some child => (List.finRange (nodes + 1)).map fun i => (i, child.chain)

def epoch (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (s : Session nodes Memory) (seed : Seed) : Session nodes Memory × Bool :=
  let plan := controller s
  let prepared := deliveries p now plan.before s.views
  let found := discover p now (prepared plan.miner) (plan.candidate seed)
  let messages := plan.response seed found ++ publication found
  (⟨deliveries p now messages prepared, plan.remember seed found⟩, found.isSome)

def initialSession (nodes : ℕ) (memory : Memory) : Session nodes Memory :=
  ⟨fun _ => initialNode, memory⟩

def ValidSession (p : Primitives) (now : ℕ) (s : Session nodes Memory) : Prop :=
  ∀ i, Validated p now (s.views i)

theorem initialSession_validated (p : Primitives) (now nodes : ℕ) (memory : Memory) :
    ValidSession p now (initialSession nodes memory) := fun _ => rfl

def workFloor (s : Nodes (nodes + 1)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (s i).state.work)

theorem workFloor_le (s : Nodes (nodes + 1)) (i : Fin (nodes + 1)) :
    workFloor s ≤ (s i).state.work := Finset.inf'_le _ (Finset.mem_univ i)

theorem le_workFloor (s : Nodes (nodes + 1)) (base : ℕ)
    (h : ∀ i, base ≤ (s i).state.work) : base ≤ workFloor s := by
  apply Finset.le_inf'
  intro i _
  exact h i

theorem epoch_validated (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (s : Session nodes Memory) (hs : ValidSession p now s) (seed : Seed) :
    ValidSession p now (epoch p now controller s seed).1 := by
  apply deliveries_validated
  exact deliveries_validated p now (controller s).before s.views hs

theorem epoch_progress (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (s : Session nodes Memory) (hs : ValidSession p now s) (seed : Seed) :
    workFloor s.views + minimumBlockWork * AdaptiveMining.indicator (epoch p now controller s seed).2 ≤
      workFloor (epoch p now controller s seed).1.views := by
  let plan := controller s
  let prepared := deliveries p now plan.before s.views
  have hp : ∀ i, Validated p now (prepared i) :=
    deliveries_validated p now plan.before s.views hs
  have hb : ∀ i, workFloor s.views ≤ (prepared i).state.work := fun i =>
    (workFloor_le s.views i).trans (deliveries_work_monotone p now plan.before s.views i)
  change workFloor s.views + minimumBlockWork *
      AdaptiveMining.indicator (discover p now (prepared plan.miner) (plan.candidate seed)).isSome ≤
    workFloor (deliveries p now
      (plan.response seed (discover p now (prepared plan.miner) (plan.candidate seed)) ++
        publication (discover p now (prepared plan.miner) (plan.candidate seed))) prepared)
  cases found : discover p now (prepared plan.miner) (plan.candidate seed) with
  | none =>
      simp only [publication, List.append_nil, Option.isSome_none, AdaptiveMining.indicator,
        Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      apply le_workFloor
      intro i
      exact (hb i).trans (deliveries_work_monotone p now (plan.response seed none) prepared i)
  | some child =>
      simp only [Option.isSome_some, AdaptiveMining.indicator, Bool.true_eq, ↓reduceIte, Nat.mul_one]
      apply le_workFloor
      apply discovered_disseminated_growth p now prepared plan.miner (plan.candidate seed)
        child _ (workFloor s.views) hp hb found
      intro i
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

variable [Fintype Seed] [Nonempty Seed]

def experiment (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (trials : ℕ) (s : Session nodes Memory) : PMF (Session nodes Memory × ℕ) :=
  AdaptiveMining.run (epoch p now controller) trials s

/-- The probability premise is a bound on the fraction of failed candidate
samples at the states reachable before the finite horizon. It is not a desired
network conclusion or a uniform-hash claim about SHA256. -/
def QueryCoverage (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (failureBound : ℝ≥0∞) (trials : ℕ) (s : Session nodes Memory) : Prop :=
  AdaptiveMining.FailureBound (epoch p now controller) failureBound trials s

theorem experiment_invariant (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (trials : ℕ) (s : Session nodes Memory) (hs : ValidSession p now s) :
    ∀ out ∈ (experiment p now controller trials s).support,
      ValidSession p now out.1 ∧ out.2 ≤ trials :=
  AdaptiveMining.run_invariant _ _ (epoch_validated p now controller) trials s hs

theorem experiment_growth (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (trials : ℕ) (s : Session nodes Memory) (hs : ValidSession p now s) :
    ∀ out ∈ (experiment p now controller trials s).support, ∀ i,
      workFloor s.views + minimumBlockWork * out.2 ≤ (out.1.views i).state.work := by
  intro out ho i
  have h := AdaptiveMining.run_progress (epoch p now controller) (ValidSession p now)
    (fun s => workFloor s.views) minimumBlockWork (epoch_validated p now controller)
    (epoch_progress p now controller) trials s hs out ho
  exact h.trans (workFloor_le out.1.views i)

/-- An explicit probability bound for actual delivered work in the node model.
The event asks whether any participant falls below the progress threshold. -/
theorem chainwork_lower_tail (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (trials k : ℕ) (s : Session nodes Memory) (hs : ValidSession p now s)
    (δ z : ℝ≥0∞) (hz0 : z ≠ 0) (hz : z ≤ 1)
    (coverage : QueryCoverage p now controller δ trials s) :
    (experiment p now controller trials s).toOuterMeasure
      {out | ∃ i, (out.1.views i).state.work < workFloor s.views + minimumBlockWork * k} ≤
      AdaptiveMining.factor δ z ^ trials / z ^ k := by
  have h := AdaptiveMining.progress_lower_tail (epoch p now controller) (ValidSession p now)
    (fun s => workFloor s.views) minimumBlockWork (epoch_validated p now controller)
    (epoch_progress p now controller) δ z hz0 hz trials k s hs coverage
  apply le_trans ?_ h
  apply PMF.toOuterMeasure_mono
  intro out ho
  obtain ⟨i, hi⟩ := ho.1
  exact (workFloor_le out.1.views i).trans_lt hi

theorem experiment_supply (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (trials : ℕ) (s : Session nodes Memory) (hs : ValidSession p now s) :
    ∀ out ∈ (experiment p now controller trials s).support, ∀ i,
      balance (out.1.views i).state.utxo + initialSubsidy ≤ scheduledSupply := by
  intro out ho i
  exact replay_supply_cap p now _ _ ((experiment_invariant p now controller trials s hs out ho).1 i)

/-- A readable specialization: if at least half the samples validate at every
reachable pre-terminal state, 4r trials deliver r minimum-work increments to
all nodes except with probability at most (81/128)^r. -/
theorem quarter_rate (p : Primitives) (now : ℕ)
    (controller : Session nodes Memory → Plan nodes Seed Memory)
    (r : ℕ) (s : Session nodes Memory) (hs : ValidSession p now s)
    (coverage : QueryCoverage p now controller (1 / 2) (4 * r) s) :
    (experiment p now controller (4 * r) s).toOuterMeasure
      {out | ∃ i, (out.1.views i).state.work < workFloor s.views + minimumBlockWork * r} ≤
      (81 / 128 : ℝ≥0∞) ^ r := by
  have h := chainwork_lower_tail p now controller (4 * r) r s hs
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) coverage
  have h2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := ENNReal.coe_div (by norm_num)
  have h4 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) = 3 / 4 := ENNReal.coe_div (by norm_num)
  have h128 : ((81 / 128 : ℝ≥0) : ℝ≥0∞) = 81 / 128 := ENNReal.coe_div (by norm_num)
  have he : AdaptiveMining.factor (1 / 2) (1 / 2) = (3 / 4 : ℝ≥0∞) := by
    unfold AdaptiveMining.factor
    rw [← h2, ← h4, ← ENNReal.coe_one, ← ENNReal.coe_sub,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    apply NNReal.coe_injective
    norm_num [NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
  have hc : (3 / 4 : ℝ≥0∞) ^ 4 / (1 / 2) = 81 / 128 := by
    rw [← h2, ← h4, ← h128, ← ENNReal.coe_pow,
      ← ENNReal.coe_div (by norm_num : (1 / 2 : ℝ≥0) ≠ 0), ENNReal.coe_inj]
    apply NNReal.coe_injective
    norm_num
  rw [he, pow_mul, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow,
    ← div_eq_mul_inv, hc] at h
  exact h

end Dovetail.Consensus.Bitcoin.Mining
