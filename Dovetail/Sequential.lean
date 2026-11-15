import Dovetail.BoundedUtility
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Finite-horizon information-set games and belief-based sequential equilibrium.
Beliefs are constrained by the actual execution law and completely mixed trembles.
They are not free interim payoff tables. Games with imperfect recall can be represented;
applications invoking perfect-recall results must prove the separate recall condition. -/
noncomputable section
namespace Dovetail
open scoped Classical ENNReal
open Filter

structure FiniteExtensive (n : ℕ) where
  Node : Type
  nodes : Fintype Node
  Action : Fin n → Type
  actions : ∀ i, Fintype (Action i)
  Info : Fin n → Type
  initial : PMF Node
  turn : Node → Option (Fin n)
  observe : (i : Fin n) → Node → Info i
  chance : Node → PMF Node
  transition : (i : Fin n) → Node → Action i → PMF Node
  horizon : ℕ
  terminalUtility : Node → Fin n → ℝ
attribute [instance] FiniteExtensive.nodes FiniteExtensive.actions

namespace FiniteExtensive
variable {n : ℕ} (G : FiniteExtensive n)
abbrev Profile := (i : Fin n) → G.Info i → PMF (G.Action i)

def next (σ : G.Profile) (s : G.Node) : PMF G.Node :=
  match G.turn s with
  | none => G.chance s
  | some i => (σ i (G.observe i s)).bind (G.transition i s)

def continuation (σ : G.Profile) (s : G.Node) : ℕ → PMF G.Node
  | 0 => PMF.pure s
  | t + 1 => (G.next σ s).bind (fun s' => continuation σ s' t)

def run (σ : G.Profile) : ℕ → PMF G.Node
  | 0 => G.initial
  | t + 1 => (run σ t).bind (G.next σ)

abbrev toGame : StrategicGame (Fin n) where
  Strategy i := G.Info i → PMF (G.Action i)
  payoff σ i := FiniteUtility.expected (G.run σ G.horizon) (fun s => G.terminalUtility s i)

def Cell (i : Fin n) (information : G.Info i) : Set G.Node :=
  {s | G.turn s = some i ∧ G.observe i s = information}

def Reachable (σ : G.Profile) (i : Fin n) (time : ℕ) (information : G.Info i) : Prop :=
  ∃ s, s ∈ G.Cell i information ∧ s ∈ (G.run σ time).support

/-- Information sets expose the round; merging different decision times would
    otherwise make time-indexed rationality an unintended information leak. -/
def PublicTime : Prop :=
  ∀ i info σ τ t u, t < G.horizon → u < G.horizon →
    G.Reachable σ i t info → G.Reachable τ i u info → t = u

/-- Only structurally possible decision information sets are assessed, including
    those not reached by the proposed equilibrium profile. -/
def Decision (i : Fin n) :=
  {point : ℕ × G.Info i // point.1 < G.horizon ∧ ∃ σ, G.Reachable σ i point.1 point.2}

def posterior (σ : G.Profile) (i : Fin n) (point : G.Decision i)
    (positive : G.Reachable σ i point.val.1 point.val.2) : PMF G.Node :=
  (G.run σ point.val.1).filter (G.Cell i point.val.2) positive

def FullyMixed (σ : G.Profile) : Prop := ∀ i information action, σ i information action ≠ 0

structure Assessment where
  profile : G.Profile
  belief : (i : Fin n) → G.Decision i → PMF G.Node
  supported : ∀ i point s, s ∈ (belief i point).support → s ∈ G.Cell i point.val.2

/-- Optimality at every possible information set, against all continuation policies.
    Future play and payoff are calculated by the game's actual transition kernel. -/
def Assessment.SequentialRational (assessment : G.Assessment) : Prop :=
  ∀ i point (deviation : G.Info i → PMF (G.Action i)),
    FiniteUtility.expected (assessment.belief i point)
      (fun s => FiniteUtility.expected
        (G.continuation (Function.update assessment.profile i deviation) s (G.horizon - point.val.1))
        (fun terminal => G.terminalUtility terminal i)) ≤
    FiniteUtility.expected (assessment.belief i point)
      (fun s => FiniteUtility.expected
        (G.continuation assessment.profile s (G.horizon - point.val.1))
        (fun terminal => G.terminalUtility terminal i))

/-- Kreps-Wilson consistency is expressed by limits of fully mixed behaviors and
    their actual Bayes posteriors, including at equilibrium-probability-zero information. -/
def Assessment.Consistent (assessment : G.Assessment) : Prop :=
  ∃ sequence : ℕ → G.Profile,
    (∀ k, G.FullyMixed (sequence k)) ∧
    (∀ i information action, Tendsto (fun k => sequence k i information action) atTop
      (nhds (assessment.profile i information action))) ∧
    ∃ positive : ∀ k i (point : G.Decision i), G.Reachable (sequence k) i point.val.1 point.val.2,
      ∀ i point s, Tendsto (fun k => G.posterior (sequence k) i point (positive k i point) s)
        atTop (nhds (assessment.belief i point s))

def Assessment.SequentialEquilibrium (assessment : G.Assessment) : Prop :=
  G.PublicTime ∧ assessment.SequentialRational G ∧ assessment.Consistent G

/-- A positive-probability belief requirement, useful independently of full trembling
    consistency (for example when checking a perfect Bayesian assessment). -/
def Assessment.BayesOnPath (assessment : G.Assessment) : Prop :=
  ∀ i point (positive : G.Reachable assessment.profile i point.val.1 point.val.2),
    assessment.belief i point = G.posterior assessment.profile i point positive

/-- A chosen observation history must contain the player's own past information and
    actions. Equality of information then cannot identify histories with different recall.
    The execution relation and projection are explicit arguments for each embedding. -/
def PerfectRecall {History : Type} (reachable : Set History)
    (information : (i : Fin n) → History → G.Info i)
    (recall : (i : Fin n) → History → List (G.Info i × G.Action i)) : Prop :=
  ∀ i h h', h ∈ reachable → h' ∈ reachable → information i h = information i h' → recall i h = recall i h'
end FiniteExtensive
end Dovetail
