import Dovetail.Computational
import Dovetail.Protocol.Executable
import Dovetail.Properties.Privacy

/-! Computational privacy over all uniform finite bit-tape adversaries with a
proved polynomial work bound. Random bits use a fixed port; unspecified oracle
ports return the empty reply. No requester-supplied predicate can quietly reduce
the class to constant distinguishers. Encoding and its length bound are reviewed
parts of the observation interface. -/
noncomputable section
namespace Dovetail.Privacy
open Resources

structure Encoding (Observation : ℕ → Type) where
  encode : (security : ℕ) → Observation security → Bits
  injective : ∀ security, Function.Injective (encode security)
  bound : PolynomialBudget
  length : ∀ security observation, (encode security observation).length ≤ bound.bound security

namespace Encoding
variable {Observation : ℕ → Type} (E : Encoding Observation)

def randomOracle : Oracle := Protocol.Executable.oracle []
def allowedOracle : Oracle → Prop := fun oracle => oracle = randomOracle
abbrev Attacker := Adversary allowedOracle E.bound.bound

def distinguish (attack : E.Attacker) (security : ℕ) (observation : Observation security) : PMF Bool :=
  (execute attack.code randomOracle (attack.budget.bound security)
    (initialConfig (E.encode security observation))).map (fun c => c.result.getD false)

/-- Exact connection to the existing resource-accounted experiment. -/
theorem experiment_eq (attack : E.Attacker) (security : ℕ) (observation : Observation security) :
    E.distinguish attack security observation =
      (experiment allowedOracle E.bound.bound).run security attack
        ⟨fun _ => randomOracle, fun _ => E.encode security observation⟩ := rfl

theorem finishes (attack : E.Attacker) (security : ℕ) (observation : Observation security)
    (c : Config) (hc : c ∈ (execute attack.code randomOracle (attack.budget.bound security)
      (initialConfig (E.encode security observation))).support) :
    c.result.isSome = true ∧ c.faulted = false ∧ c.work ≤ attack.budget.bound security :=
  attack.finishes security _ (E.length security observation) _ rfl c hc

def Indistinguishable (p q : (security : ℕ) → PMF (Observation security)) : Prop :=
  ∀ attack : E.Attacker, Properties.Negligible (fun security =>
    (((p security).bind (E.distinguish attack security)) true).toReal -
      (((q security).bind (E.distinguish attack security)) true).toReal)

/-- The semantic adapter admits exactly this entire machine class. -/
theorem semantic_iff (p q : (security : ℕ) → PMF (Observation security)) :
    E.Indistinguishable p q ↔ Properties.ComputationalIndistinguishable Observation p q
      (fun D => ∃ attack : E.Attacker, D = E.distinguish attack) := by
  constructor
  · rintro h D ⟨attack, rfl⟩
    exact h attack
  · intro h attack
    exact h _ ⟨attack, rfl⟩

theorem of_equal (p q : (security : ℕ) → PMF (Observation security))
    (equal : ∀ security, p security = q security) : E.Indistinguishable p q := by
  intro attack c
  refine ⟨0, ?_⟩
  intro security _
  dsimp only
  rw [equal security]
  simp only [sub_self, abs_zero]
  positivity
end Encoding

/-- A nonconstant distinguisher: branch on the first encoded input bit. -/
def readBitCode : Resources.Program := [.branch 1 2, .halt false, .halt true]

theorem readBit_polynomial (allowed : Oracle → Prop) (inputBound : ℕ → ℕ) :
    PolynomialTime readBitCode allowed inputBound := by
  refine ⟨⟨2, 0⟩, ?_⟩
  intro security input _ oracle _ c hc
  cases bit : (input.head?).getD false <;>
    simp [readBitCode, PolynomialBudget.bound, execute, step, transition, stopped,
      initialConfig, Tape.read, bit] at hc <;> subst c <;> simp [PolynomialBudget.bound]

/-- A stopped configuration cannot spend additional work or change its answer. -/
theorem execute_stopped (code : Resources.Program) (oracle : Oracle) (fuel : ℕ)
    (c : Config) (h : stopped c = true) : execute code oracle fuel c = PMF.pure c := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [execute, step, h, ih]

theorem readBit_answer (oracle : Oracle) (input : Bits) (fuel : ℕ) (c : Config)
    (hc : c ∈ (execute readBitCode oracle fuel (initialConfig input)).support)
    (finished : c.result.isSome = true) : c.result = some (input.headD false) := by
  cases fuel with
  | zero =>
    simp [execute] at hc
    subst c
    simp [initialConfig] at finished
  | succ fuel =>
    cases fuel with
    | zero =>
      cases bit : (input.head?).getD false <;>
        simp [execute, step, readBitCode, transition, stopped, initialConfig, Tape.read, bit] at hc <;>
        subst c <;> simp at finished
    | succ fuel =>
      cases bit : (input.head?).getD false <;>
        simp [execute, step, readBitCode, transition, stopped, initialConfig, Tape.read, bit,
          execute_stopped] at hc <;> subst c <;> simp only [List.headD_eq_head?_getD, bit]

def bitEncoding : Encoding (fun _ => Bool) where
  encode _ b := [b]
  injective _ := by intro x y h; simpa using h
  bound := ⟨1, 0⟩
  length _ _ := by simp [PolynomialBudget.bound]

def readBitAttack : bitEncoding.Attacker :=
  ⟨readBitCode, readBit_polynomial _ _⟩

theorem readBit_distinguishes (security : ℕ) (b : Bool) :
    bitEncoding.distinguish readBitAttack security b = PMF.pure b := by
  unfold Encoding.distinguish
  have equal := Properties.map_eq_of_support
    (execute readBitAttack.code Encoding.randomOracle (readBitAttack.budget.bound security)
      (initialConfig (bitEncoding.encode security b)))
    (fun c => c.result.getD false) (fun _ => b) (by
      intro c hc
      have answer := readBit_answer Encoding.randomOracle [b] _ c hc
        (bitEncoding.finishes readBitAttack security b c hc).1
      simp only [List.headD_cons] at answer
      simp [answer])
  exact equal.trans (PMF.map_const _ _)

theorem constant_one_not_negligible : ¬ Properties.Negligible (fun _ => (1 : ℝ)) := by
  intro h
  obtain ⟨N, bound⟩ := h 1
  have hb := bound (N + 1) (by omega)
  have positive : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  simp only [abs_one, pow_one] at hb
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ) + 1)).mp hb
  linarith

/-- Full observations that reveal one private bit fail computational privacy,
even though a constant projection would satisfy perfect privacy. -/
theorem leaked_bit_not_private : ¬ bitEncoding.Indistinguishable
    (fun _ => PMF.pure true) (fun _ => PMF.pure false) := by
  intro h
  have result := h readBitAttack
  simp only [PMF.pure_bind, readBit_distinguishes] at result
  simp [PMF.pure_apply] at result
  exact constant_one_not_negligible result
end Dovetail.Privacy
