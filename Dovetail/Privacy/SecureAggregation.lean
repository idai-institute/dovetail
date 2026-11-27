import Dovetail.Privacy.DiningCryptographers
import Dovetail.AdaptivePrivacy
import Mathlib.Data.ZMod.Basic

/-! Secure aggregation as an instance of the dining cryptographers. Clients hold
vectors (model updates); every pair of clients shares a mask; each client sends
its update plus its masks to a server, which adds what it receives. The server
obtains the sum of the updates and, for uniform masks, nothing else: its whole
observation can be simulated from the sum alone.

Consequently any differential-privacy guarantee for the sum of locally
perturbed updates is a guarantee for everything the server observes. The
statement here is for pure differential privacy and for a server that does not
collude with clients. Clients that drop out, and clients that misreport, are
covered only by the boundary results of the general protocol. -/
noncomputable section
namespace Dovetail.Privacy.SecureAggregation
open Dovetail.Privacy.DiningCryptographers
open scoped ENNReal

/-- A model update: a vector of `d` integers modulo `q`. -/
abbrev Update (d q : ℕ) := Fin d → ZMod q

/-- The server's result is the sum of the clients' updates, for every choice of masks. -/
theorem aggregate_correct {n d q : ℕ} (updates : Fin n → Update d q)
    (masks : Keys (Fin n) (Update d q)) :
    result (announce updates masks) = ∑ i, updates i :=
  result_announce updates masks

/-- The server together with any set of colluding clients observes the same law
for any two update vectors that agree on the colluding clients and have the same sum. -/
theorem aggregation_hides_updates {n d q : ℕ} [NeZero q] (colluding : Finset (Fin n))
    (updates updates' : Fin n → Update d q)
    (agree : ∀ i ∈ colluding, updates i = updates' i)
    (total : ∑ i, updates i = ∑ i, updates' i) :
    viewLaw colluding updates = viewLaw colluding updates' :=
  anonymity colluding updates updates' agree total

/-- A mechanism that ignores the data is differentially private at level zero. -/
theorem constant_private {Input Output : Type} (adjacent : Input → Input → Prop)
    (kernel : PMF Output) :
    Properties.DifferentialPrivacy 0 0 adjacent (fun _ : Input => kernel) := by
  refine ⟨le_refl 0, ?_⟩
  intro _ _ _ event
  show kernel.toOuterMeasure event ≤
    ENNReal.ofReal (Real.exp 0) * kernel.toOuterMeasure event + 0
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero, le_refl]

/-- Pure differential privacy survives any randomized postprocessing that does
not look at the data. Stated for abstract types so that it does not depend on
the protocol. -/
theorem private_under_kernel {Input X Y : Type} [Nonempty X]
    (adjacent : Input → Input → Prop) (first : Input → PMF X) (kernel : X → PMF Y) (ε : ℝ)
    (hidden : Properties.DifferentialPrivacy ε 0 adjacent first) :
    Properties.DifferentialPrivacy ε 0 adjacent (fun x => (first x).bind kernel) := by
  have composed := Properties.differential_adaptive adjacent first (fun _ => kernel) ε 0
    hidden (fun t => constant_private adjacent (kernel t))
  rw [add_zero] at composed
  exact composed

section Simulation
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- What a server acting alone would observe if client `r` held the whole total
and every other client held zero. It depends on the inputs only through the total. -/
def simulate (r : ι) (total : G) : PMF (View ι G) :=
  viewLaw (∅ : Finset ι) (fun i => if i = r then total else 0)

/-- Simulation: the law of everything the server observes is a function of the sum. -/
theorem server_view_simulated (r : ι) (m : ι → G) :
    viewLaw (∅ : Finset ι) m = simulate r (∑ i, m i) := by
  show viewLaw (∅ : Finset ι) m =
    viewLaw (∅ : Finset ι) (fun i => if i = r then ∑ j, m j else 0)
  exact anonymity (∅ : Finset ι) m _ (fun i member => by simp at member)
    (sum_indicator r (∑ j, m j)).symm

attribute [local irreducible] simulate viewLaw

/-- Running the protocol on perturbed updates is the same as perturbing, summing,
and then simulating the server's observation from the sum. -/
theorem protocol_eq_simulation (perturbed : PMF (ι → G)) (r : ι) :
    perturbed.bind (fun m => viewLaw (∅ : Finset ι) m) =
      (perturbed.map (fun m => ∑ i, m i)).bind (simulate r) := by
  have pointwise : (fun m : ι → G => viewLaw (∅ : Finset ι) m) =
      fun m => simulate r (∑ i, m i) := funext (server_view_simulated r)
  rw [PMF.bind_map, Function.comp_def]
  exact congrArg (PMF.bind perturbed) pointwise

/-- Distributed differential privacy. Let `perturb` be the joint law of the
clients' locally perturbed updates as a function of the underlying data. If the
sum of the perturbed updates is `ε`-differentially private, so is everything the
server observes in the aggregation protocol. -/
theorem server_view_private {Input : Type} (adjacent : Input → Input → Prop)
    (perturb : Input → PMF (ι → G)) (r : ι) (ε : ℝ)
    (sumPrivate : Properties.DifferentialPrivacy ε 0 adjacent
      (fun x => (perturb x).map (fun m => ∑ i, m i))) :
    Properties.DifferentialPrivacy ε 0 adjacent
      (fun x => (perturb x).bind (fun m => viewLaw (∅ : Finset ι) m)) := by
  haveI : Nonempty G := ⟨0⟩
  have simulated : Properties.DifferentialPrivacy ε 0 adjacent
      (fun x => ((perturb x).map (fun m => ∑ i, m i)).bind (simulate r)) :=
    private_under_kernel adjacent _ (simulate r) ε sumPrivate
  have laws : (fun x => (perturb x).bind (fun m => viewLaw (∅ : Finset ι) m)) =
      (fun x => ((perturb x).map (fun m => ∑ i, m i)).bind (simulate r)) :=
    funext (fun x => protocol_eq_simulation (perturb x) r)
  exact (congrArg (Properties.DifferentialPrivacy ε 0 adjacent) laws).mpr simulated

end Simulation
end Dovetail.Privacy.SecureAggregation
