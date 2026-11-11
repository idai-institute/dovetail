import Dovetail.Examples.FragmentFunding
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.FragmentFunding
open Mechanisms.CostSharing Mechanisms.FragmentFunding
open Mechanisms.FragmentFunding.Scenarios
open Verification

abbrev Observation := Submitted 4 20 × Participants 4

/-- Raw registration, outcome law and payoffs: no embedded correctness proof.
The finite deployment instance illustrates separately bannable contracts; the
closed algorithmic theorems quantify over all finite populations. -/
structure Subject where
  values : Fin 3 → Bid 20
  coalition : Set (Fin 3)
  owner : Fin 4 → Fin 3
  needs : Fin 4 → Fin 2 → Bool
  observe : PMF Observation
  utility : Participants 4 → Fin 3 → ℚ

def Subject.Fragments (s : Subject) : Prop :=
  ∀ a r, s.needs a r = true → workload.needs (s.owner a) r = true

def Subject.aliases (s : Subject) (h : s.Fragments) : Aliases workload 4 :=
  ⟨s.owner, s.needs, h⟩

def Subject.resources (s : Subject) : Resources 4 2 :=
  ⟨s.needs, workload.cost, workload.nonnegative⟩

def Subject.expected (s : Subject) (i : Fin 3) : ℝ :=
  FiniteUtility.expected s.observe (fun out => (s.utility out.2 i : ℝ))

def honestPayoff (s : Subject) (i : Fin 3) : ℝ :=
  (rule workload).utility (valueProfile s.values) ((rule workload).choose (valueProfile s.values)) i

def premises : List (Premise Subject) := [
  ⟨"registration/fragments-of-fixed-workloads", "Every alias requests only resources in its real owner's fixed public complete workload. This restricts the attack class; the price algorithm does not authenticate owners or enforce this condition.",
    Subject.Fragments⟩,
  ⟨"admission/unchanged-truthful-outsiders", "Each noncoalition owner has exactly one identity, requesting its entire fixed workload and submitting its true value in every supported outcome.",
    fun s => (∀ i, i ∉ s.coalition → ∃ a, s.owner a = i) ∧
      (∀ a b, s.owner a ∉ s.coalition → s.owner b = s.owner a → b = a) ∧
      (∀ a, s.owner a ∉ s.coalition → s.needs a = workload.needs (s.owner a)) ∧
      (∀ out ∈ s.observe.support, ∀ a, s.owner a ∉ s.coalition → out.1 a = some (s.values (s.owner a)))⟩,
  ⟨"execution/verified-fragment-settlement", "The actual delivered alias set is the result of complete elimination on the admitted reports, with the verified full-or-half per-resource prices.",
    fun s => ∀ out ∈ s.observe.support, out.2 = (rule s.resources).choose (reported out.1)⟩,
  ⟨"economics/complete-value-minus-all-owned-charges", "An owner receives its value once if served aliases cover its entire workload, zero gross value otherwise, minus every owned alias charge. No resale, externalities, fees or side transfers. Values are fixed before attack randomness.",
    fun s => ∀ h : s.Fragments, ∀ T i, s.utility T i = (s.aliases h).utility (valueProfile s.values) T i⟩]

def coalitionArgument : Argument Subject premises where
  name := "aliases/deployed-expected-Pareto-resistance"
  description := "At each fixed true profile, no allowed correlated alias attack weakly benefits every coalition member and strictly benefits one in expected physical owner utility. Fragment restriction and no transfers are essential."
  dependencies := ["registration/fragments-of-fixed-workloads", "admission/unchanged-truthful-outsiders",
    "execution/verified-fragment-settlement", "economics/complete-value-minus-all-owned-charges"]
  known := by simp [premises]
  conclusion s := ¬ ((∀ i ∈ s.coalition, honestPayoff s i ≤ s.expected i) ∧
    ∃ i ∈ s.coalition, honestPayoff s i < s.expected i)
  proof s evidence := by
    have fragments : s.Fragments := evidence premises[0] (by simp [premises]) (by simp [premises])
    have admission : (∀ i, i ∉ s.coalition → ∃ a, s.owner a = i) ∧
        (∀ a b, s.owner a ∉ s.coalition → s.owner b = s.owner a → b = a) ∧
        (∀ a, s.owner a ∉ s.coalition → s.needs a = workload.needs (s.owner a)) ∧
        (∀ out ∈ s.observe.support, ∀ a, s.owner a ∉ s.coalition → out.1 a = some (s.values (s.owner a))) :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    have execution : ∀ out ∈ s.observe.support, out.2 = (rule s.resources).choose (reported out.1) :=
      evidence premises[2] (by simp [premises]) (by simp [premises])
    have utilities : ∀ h : s.Fragments, ∀ T i, s.utility T i = (s.aliases h).utility (valueProfile s.values) T i :=
      evidence premises[3] (by simp [premises]) (by simp [premises])
    let A := s.aliases fragments
    let bids := fun out : Observation => reported out.1
    have honest : ∀ out ∈ s.observe.support, A.HonestOutside (valueProfile s.values) (bids out) s.coalition := by
      intro out possible
      refine ⟨admission.1, admission.2.1, admission.2.2.1, ?_⟩
      intro a outside
      have ha := admission.2.2.2 out possible a outside
      simp only [bids, reported, ha, Option.elim_some, valueProfile]
      rfl
    have integrable : ∀ j, Summable (fun out => (s.observe out).toReal *
        (A.utility (valueProfile s.values) ((rule A.resources).choose (bids out)) j : ℝ)) :=
      fun _ => (hasSum_fintype _).summable
    have equality : ∀ j, Probability.expectation s.observe
        (fun out => (A.utility (valueProfile s.values) ((rule A.resources).choose (bids out)) j : ℝ))
        (integrable j) = s.expected j := by
      intro j
      unfold Probability.expectation Subject.expected FiniteUtility.expected
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro out _
      by_cases zero : s.observe out = 0
      · simp [zero]
      · have possible := (PMF.mem_support_iff s.observe out).mpr zero
        dsimp only
        rw [utilities fragments, execution out possible]
        rfl
    intro ⟨no_harm, i, member, gain⟩
    have same := expected_false_name (valueProfile s.values) s.coalition s.observe
      (fun _ => 4) (fun _ => A) bids honest integrable
      (by intro j hj; rw [equality]; exact no_harm j hj) i member
    rw [equality] at same
    exact (ne_of_gt gain) same

def reference : Subject where
  values := values
  coalition := {0}
  owner := splitWorkload.owner
  needs := splitWorkload.needs
  observe := PMF.pure (fun a => some (splitValues a), splitServed)
  utility := splitWorkload.utility (valueProfile values)

theorem reference_valid : ∀ p ∈ premises, p.holds reference := by
  intro p member
  simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact splitWorkload.fragment
  · refine ⟨split_registration.present, split_registration.unique, split_registration.whole, ?_⟩
    intro out possible a outside
    have eq : out = (fun a => some (splitValues a), splitServed) := by
      simpa [reference] using possible
    rw [eq]
    have truthful : ∀ a, splitWorkload.owner a ∉ ({0} : Set (Fin 3)) →
        splitValues a = values (splitWorkload.owner a) := by decide
    exact congrArg some (truthful a outside)
  · intro out possible
    have eq : out = (fun a => some (splitValues a), splitServed) := by
      simpa [reference] using possible
    rw [eq]
    rfl
  · intro h T i; rfl

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"theory/random-populations", "The algorithmic theorem permits correlated randomness in alias count, owners, fragments and reports; it does not assume its incentive conclusion.",
    RandomizedResistance, fun _ _ _ _ => expected_false_name⟩]
  arguments := [coalitionArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := ⟨reference, reference_valid⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def registrationPackage : AssumptionPackage premises :=
  ⟨"fixed-workload-fragments", "Subset-only aliases and unchanged truthful outsiders.",
    ["registration/fragments-of-fixed-workloads", "admission/unchanged-truthful-outsiders"], by decide, by simp [premises]⟩
def executionPackage : AssumptionPackage premises :=
  ⟨"atomic-fragment-service", "Verified complete elimination and delivery.",
    ["execution/verified-fragment-settlement"], by decide, by simp [premises]⟩
def economicsPackage : AssumptionPackage premises :=
  ⟨"complete-workload-no-transfers", "Physical owner utility, without bribes or resale.",
    ["economics/complete-value-minus-all-owned-charges"], by decide, by simp [premises]⟩
def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [registrationPackage, executionPackage, economicsPackage], by decide⟩

end Dovetail.Examples.FragmentFunding
