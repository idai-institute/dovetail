import Dovetail.Examples.SharedInfrastructure
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.SharedInfrastructure
open Mechanisms.CostSharing
open Mechanisms.CostSharing.Scenarios
open Verification

abbrev Observation := Submitted 4 10 × Participants 4
abbrev Profile := Fin 4 → Bid 10

/-- Raw outcome laws and utilities, with no proof of correctness or incentives
built into the subject. The laws may contain arbitrary correlated reports. -/
structure Subject where
  observe : Profile → Set (Fin 4) → PMF Observation
  utility : Profile → Participants 4 → Fin 4 → ℚ

def Subject.expected (s : Subject) (v : Profile) (C : Set (Fin 4)) (i : Fin 4) : ℝ :=
  FiniteUtility.expected (s.observe v C) (fun out => (s.utility v out.2 i : ℝ))

def honestPayoff (v : Profile) (i : Fin 4) : ℝ :=
  infrastructure.rule.utility (valueProfile v) (infrastructure.rule.choose (valueProfile v)) i

def premises : List (Premise Subject) := [
  ⟨"admission/fixed-authenticated-outsiders", "Economic identities and public resource needs are fixed. Reports of nonmembers are their truthful values; coalition controllers cannot impersonate or overwrite outsiders.",
    fun s => ∀ v C out, out ∈ (s.observe v C).support → ∀ i, i ∉ C → out.1 i = some (v i)⟩,
  ⟨"execution/verified-cost-sharing", "Every supported execution settles to the verified complete elimination algorithm on its actual admitted reports, with atomic service and the specified resource-share charges.",
    fun s => ∀ v C out, out ∈ (s.observe v C).support → out.2 = infrastructure.rule.choose (reported out.1)⟩,
  ⟨"economics/excludable-value-without-side-transfers", "Actual utility is the value of receiving the complete public service bundle minus its verified charge. Unserved members get zero; no resale, externalities, fees, or side transfers change this payoff. True values are fixed before expectations over an attack.",
    fun s => ∀ v out i, s.utility v out i = infrastructure.rule.utility (valueProfile v) out i⟩]

def coalitionArgument : Argument Subject premises where
  name := "coalitions/deployed-expected-Pareto-resistance"
  description := "For every fixed true profile and every coalition, an arbitrary correlated supported outcome law cannot weakly benefit every member and strictly benefit one. This is not a transferable-utility or ex-ante-type-insurance claim."
  dependencies := ["admission/fixed-authenticated-outsiders", "execution/verified-cost-sharing", "economics/excludable-value-without-side-transfers"]
  known := by simp [premises]
  conclusion s := ∀ v C, ¬ ((∀ i ∈ C, honestPayoff v i ≤ s.expected v C i) ∧
    ∃ i ∈ C, honestPayoff v i < s.expected v C i)
  proof s evidence := by
    have admission : ∀ v C out, out ∈ (s.observe v C).support → ∀ i, i ∉ C → out.1 i = some (v i) :=
      evidence premises[0] (by simp [premises]) (by simp [premises])
    have execution : ∀ v C out, out ∈ (s.observe v C).support → out.2 = infrastructure.rule.choose (reported out.1) :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    have utilities : ∀ v out i, s.utility v out i = infrastructure.rule.utility (valueProfile v) out i :=
      evidence premises[2] (by simp [premises]) (by simp [premises])
    intro v C ⟨no_harm, i, member, gain⟩
    have integrable : ∀ j, Summable (fun out => ((s.observe v C) out).toReal *
        (infrastructure.rule.utility (valueProfile v) out.2 j : ℝ)) :=
      fun _ => (hasSum_fintype _).summable
    have equality : ∀ j, Probability.expectation (s.observe v C)
        (fun out => (infrastructure.rule.utility (valueProfile v) out.2 j : ℝ)) (integrable j) =
        s.expected v C j := by
      intro j
      simp [Probability.expectation, Subject.expected, FiniteUtility.expected, tsum_fintype, utilities]
    have same := infrastructure.rule.expected_group_strategyproof (valueProfile v) C (s.observe v C) Prod.snd
      (by
        intro out possible j served outside
        rw [execution v C out possible] at served ⊢
        have affordable := infrastructure.rule.choose_affordable (reported out.1) j served
        simpa [reported, admission v C out possible j outside, valueProfile] using affordable)
      integrable (by intro j hj; rw [equality]; exact no_harm j hj) i member
    rw [equality] at same
    exact (ne_of_gt gain) same

def reference : Subject where
  observe v _ := PMF.pure (fun i => some (v i), infrastructure.rule.choose (valueProfile v))
  utility v := infrastructure.rule.utility (valueProfile v)

theorem reference_valid : ∀ p ∈ premises, p.holds reference := by
  intro p member
  simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · intro v C out possible i outside
    have eq : out = (fun j => some (v j), infrastructure.rule.choose (valueProfile v)) := by
      simpa [reference] using possible
    rw [eq]
  · intro v C out possible
    have eq : out = (fun j => some (v j), infrastructure.rule.choose (valueProfile v)) := by
      simpa [reference] using possible
    rw [eq]
    rfl
  · intro v out i; rfl

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"theory/expected-coalition-resistance", "Correlated private-memory coalition resistance is proved from the algorithm and payoff semantics, not an assumption.",
    setup.ExpectedCoalitionResistance, infrastructure.rule.arbitrary_memory_coalitions 10⟩]
  arguments := [coalitionArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := ⟨reference, reference_valid⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def implementationPackage : AssumptionPackage premises :=
  ⟨"authenticated-shared-infrastructure", "Fixed authenticated enrollment and exact complete cost-sharing settlement.",
    ["admission/fixed-authenticated-outsiders", "execution/verified-cost-sharing"], by decide, by simp [premises]⟩
def economicsPackage : AssumptionPackage premises :=
  ⟨"excludable-service-no-side-transfers", "Fixed-type value-minus-charge incentives without transferable coalition utility.",
    ["economics/excludable-value-without-side-transfers"], by decide, by simp [premises]⟩
def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [implementationPackage, economicsPackage], by decide⟩

end Dovetail.Examples.SharedInfrastructure
