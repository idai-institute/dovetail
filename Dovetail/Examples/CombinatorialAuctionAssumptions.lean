import Dovetail.Examples.CombinatorialAuction
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.CombinatorialAuction
open Mechanisms.Combinatorial
open Mechanisms.Combinatorial.Scenarios
open Verification

/-- No correctness evidence is built into a deployment subject. -/
structure Subject where
  execute : Submitted 3 2 20 → Result 3 2 20
  utility : (Fin 3 → Bid 2 20) → Result 3 2 20 → Fin 3 → ℚ

def premises : List (Premise Subject) := [
  ⟨"implementation/verified-allocation-and-payment", "Actual admitted reports settle to the exact public-menu allocation and Clarke-pivot payments, with binding authenticated admission and atomic escrow settlement.",
    fun s => ∀ r, s.execute r = settle menu r⟩,
  ⟨"economics/quasilinear-no-externalities", "Actual utility is the value of the received bundle minus payment; identities are fixed, no fees, outside externalities or coalition side transfers enter the unilateral claim.",
    fun s => ∀ v out i, s.utility v out i = outcomeUtility v out i⟩]

def dsicArgument : Argument Subject premises where
  name := "allocation/deployed-report-DSIC"
  description := "For every bounded valuation profile and every other report profile, truthful bundle reporting weakly dominates every unilateral report or abstention."
  dependencies := ["implementation/verified-allocation-and-payment", "economics/quasilinear-no-externalities"]
  known := by simp [premises]
  conclusion s := ∀ (v : Fin 3 → Bid 2 20) r i d,
    s.utility v (s.execute (Function.update r i d)) i ≤
      s.utility v (s.execute (Function.update r i (some (v i)))) i
  proof s evidence := by
    have execution : ∀ r, s.execute r = settle menu r := evidence premises[0] (by simp [premises]) (by simp [premises])
    have utilities : ∀ v out i, s.utility v out i = outcomeUtility v out i := evidence premises[1] (by simp [premises]) (by simp [premises])
    intro v r i d
    rw [execution, execution, utilities, utilities]
    exact dominant menu 20 v r i d

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"mathematics/symbolic-truthfulness", "The optimizer and the unilateral incentive theorem are proved, not assumed.",
    (mechanism menu 20).Dominant, dominant menu 20⟩]
  arguments := [dsicArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := ⟨⟨settle menu, outcomeUtility⟩, by intro p hp; simp [premises] at hp; rcases hp with rfl | rfl <;> dsimp only <;> intros <;> rfl⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def implementationPackage : AssumptionPackage premises :=
  ⟨"verified-sealed-resource-service", "Binding private admission and exact atomic settlement with the verified solver.",
    ["implementation/verified-allocation-and-payment"], by decide, by simp [premises]⟩
def economicsPackage : AssumptionPackage premises :=
  ⟨"quasilinear-bundle-values", "Value-minus-payment utilities without fees or externalities.",
    ["economics/quasilinear-no-externalities"], by decide, by simp [premises]⟩
def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [implementationPackage, economicsPackage], by decide⟩
end Dovetail.Examples.CombinatorialAuction
