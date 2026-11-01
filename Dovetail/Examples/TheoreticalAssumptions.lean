import Dovetail.Protocol.AssumptionContracts
import Dovetail.Primitives.AtomicStore

/-! A theoretical protected register demonstrates independent, auditable hardware
and responsiveness premises. No physical device is asserted to satisfy them. -/
noncomputable section
namespace Dovetail.Examples.TheoreticalAssumptions
open Verification

structure Protected where
  code : ℕ
  cell : Primitives.Versioned ℕ

structure Platform where
  interfere : Protected → ℕ → Protected
  observe : Protected → ℕ
  responds : ℕ → Bool
  delayBound : ℕ

def codeIntegrity (p : Platform) := Assumptions.Preserves Protected.code p.interfere
def dataIntegrity (p : Platform) := Assumptions.Preserves (fun s : Protected => s.cell.value) p.interfere
def rollbackResistance (p : Platform) := Assumptions.NoRollback (fun s : Protected => s.cell.version) p.interfere
def confidentiality (p : Platform) := Assumptions.ObservationBoundary
  (fun s : Protected => (s.code, s.cell.version)) p.observe
def responsive (p : Platform) := Assumptions.ResponsiveWithin p.delayBound
  (fun (_ : Unit) (_ : Unit) (_ : ℕ) => True) (fun _ _ time => p.responds time = true)

def update (p : Platform) (s : Protected) (value attack : ℕ) : Protected :=
  p.interfere {s with cell := (Primitives.advance s.cell s.cell.version value).1} attack

theorem update_version (p : Platform) (safe : rollbackResistance p) (s : Protected) (value attack : ℕ) :
    s.cell.version + 1 ≤ (update p s value attack).cell.version := by
  simpa [update, Primitives.advance] using
    safe {s with cell := (Primitives.advance s.cell s.cell.version value).1} attack

theorem update_value (p : Platform) (safe : dataIntegrity p) (s : Protected) (value attack : ℕ) :
    (update p s value attack).cell.value = value := by
  simpa [update, Primitives.advance] using
    safe {s with cell := (Primitives.advance s.cell s.cell.version value).1} attack

def reference : Platform := ⟨fun s _ => s, fun s => s.cell.version, fun _ => true, 0⟩
def genesis : Protected := ⟨0, ⟨0, 0⟩⟩
abbrev arena : Arena 1 where
  State := Protected
  Event := Unit
  Action _ := ℕ
  EnvAction := ℕ
  PrivateType _ := Unit
  View _ := ℕ
  EnvView := Unit
  initial _ := PMF.pure genesis
  step state attack actions := PMF.pure (update reference state (actions 0) attack, [])
  observe _ history := reference.observe (History.current history)
  envObserve _ := ()
def context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (0 : ℕ), Set.mem_univ _⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))
abbrev model : Model 1 := ⟨arena, context, fun _ _ _ => PMF.pure (0 : ℕ),
  "Theoretical protected register; hardware integrity, confidentiality, rollback resistance and responsiveness remain separate typed premises."⟩
def requirements : List (Requirement model) := [
  ⟨"reference/update-keeps-value", ∀ s value attack, (update reference s value attack).cell.value = value⟩,
  ⟨"reference/version-advances", ∀ s value attack, s.cell.version + 1 ≤ (update reference s value attack).cell.version⟩]
abbrev bundle : Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩
theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact update_value reference (fun _ _ => rfl)
  · exact update_version reference (fun _ _ => le_rfl)

def premises : List (Premise Platform) := [
  ⟨"hardware/code-integrity", "Interference preserves the protected program's code projection.", codeIntegrity⟩,
  ⟨"hardware/data-integrity", "Interference preserves the protected payload projection.", dataIntegrity⟩,
  ⟨"hardware/no-rollback", "Interference cannot lower the protected version counter.", rollbackResistance⟩,
  ⟨"hardware/observation-boundary", "Equal public code/version gives equal outward observations.", confidentiality⟩,
  ⟨"participants/bounded-response", "A response occurs within the declared bound from every request time; no honesty condition is imposed.", responsive⟩]

def versionArgument : Argument Platform premises where
  name := "register/version-advances"
  description := "The actual interference operation preserves version advancement."
  dependencies := ["hardware/no-rollback"]
  known := by simp [premises]
  conclusion p := ∀ s value attack, s.cell.version + 1 ≤ (update p s value attack).cell.version
  proof p evidence := update_version p (evidence (premises[2]) (by simp [premises]) (by simp [premises]))

def valueArgument : Argument Platform premises where
  name := "register/value-preserved"
  description := "The actual interference operation preserves the value just stored."
  dependencies := ["hardware/data-integrity"]
  known := by simp [premises]
  conclusion p := ∀ s value attack, (update p s value attack).cell.value = value
  proof p evidence := update_value p (evidence (premises[1]) (by simp [premises]) (by simp [premises]))

def responseArgument : Argument Platform premises where
  name := "participants/eventual-response"
  description := "Bounded responsiveness implies eventual responsiveness, independently of honest choices."
  dependencies := ["participants/bounded-response"]
  known := by simp [premises]
  conclusion p := ∀ time, ∃ later, time ≤ later ∧ p.responds later = true
  proof p evidence := by
    have bounded : responsive p := evidence (premises[4]) (by simp [premises]) (by simp [premises])
    intro time
    exact bounded.responsive () () time trivial

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := []
  arguments := [versionArgument, valueArgument, responseArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨reference, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => le_rfl
    · exact fun _ _ same => congrArg Prod.snd same
    · exact fun _ _ time _ => ⟨time, le_rfl, le_rfl, rfl⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def hardwarePackage : AssumptionPackage premises where
  name := "untampered-hardware"
  description := "Code/data integrity and rollback resistance; secrecy is a separate package."
  members := ["hardware/code-integrity", "hardware/data-integrity", "hardware/no-rollback"]
  unique_members := by decide
  known := by simp [premises]
def confidentialPackage : AssumptionPackage premises where
  name := "confidential-hardware"
  description := "Only the declared public projection may affect outward observations."
  members := ["hardware/observation-boundary"]
  unique_members := by decide
  known := by simp [premises]
def responsivePackage : AssumptionPackage premises where
  name := "responsive-participants"
  description := "Bounded responses; participants may still choose malicious or strategically motivated messages."
  members := ["participants/bounded-response"]
  unique_members := by decide
  known := by simp [premises]
def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [hardwarePackage, confidentialPackage, responsivePackage], by decide⟩
end Dovetail.Examples.TheoreticalAssumptions
