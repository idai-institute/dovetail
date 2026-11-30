import Dovetail.Examples.CommitRevealCertificate
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the commit-and-reveal beacon.

The certificate is about a model: commitments hide and bind, one honest value
is uniform, and a withheld value forfeits the deposit. Here those are premises
about a deployment, each stated as a property of what is installed, and each
deployment-level conclusion names the premises it uses.

A deployment is over the group with three elements. It consists of the law of
the sum of the other participants' values and of what is installed for the
last revealer: the value it commits, which may depend on that sum only if
commitments leak; the value it can open, which may differ from what it
committed only if commitments do not bind; the deposit posted; and what is in
fact forfeited when it withholds.

* With a uniform sum and commitments that hide and bind, no withholding rule
  makes any event more than twice as likely as under a uniform source, and
  revealing gives a uniform output. The deposit is not needed.
* With the deposit forfeited as posted, revealing is at least as good as any
  rule for a last revealer whose values for the outputs differ by no more than
  the deposit. Nothing about the commitments or the other values is needed.

Three installations show that the premises are not redundant: with commitments
that leak, or that do not bind, the last revealer fixes the output without
withholding; with a deposit that is not collected, withholding pays.

The premises are obligations on a deployment. Nothing here shows that a
commitment scheme or a contract meets them. -/
namespace Dovetail.Examples.CommitReveal
open Verification
open scoped BigOperators
set_option maxRecDepth 16384

/-- What is installed for the last revealer. -/
structure Installation where
  /-- The value it commits, given the sum of the other values. -/
  committed : ZMod 3 → ZMod 3
  /-- The value it can open, given that sum and the value it committed. -/
  opened : ZMod 3 → ZMod 3 → ZMod 3
  /-- The deposit posted. -/
  posted : ℕ
  /-- What is forfeited when the value is withheld. -/
  forfeited : ℕ

namespace Installation

/-- The output at a sum of the other values, under a rule for withholding. -/
def emit (s : Installation) (rule : ZMod 3 → Bool) (h : ZMod 3) : ZMod 3 :=
  if rule h then h else h + s.opened h (s.committed h)

end Installation

/-- The value one is committed before anything is seen and is the value opened;
a deposit of two is posted and forfeited. -/
def specified : Installation := ⟨fun _ => 1, fun _ c => c, 2, 2⟩

/-- Commitments leak: the last revealer commits the value that makes the output zero. -/
def leaky : Installation := ⟨fun h => -h, fun _ c => c, 2, 2⟩

/-- Commitments do not bind: the last revealer opens the value that makes the output zero. -/
def unbound : Installation := ⟨fun _ => 1, fun h _ => -h, 2, 2⟩

/-- The deposit is posted and not collected. -/
def unenforced : Installation := ⟨fun _ => 1, fun _ c => c, 2, 0⟩

theorem leaky_fixes : ∀ h : ZMod 3, leaky.emit (fun _ => false) h = 0 := by
  decide +kernel

theorem unbound_fixes : ∀ h : ZMod 3, unbound.emit (fun _ => false) h = 0 := by
  decide +kernel

/-- With commitments that hide and bind, the installation emits the model's output. -/
theorem Installation.emit_eq (s : Installation) (x : ZMod 3)
    (hides : ∀ h, s.committed h = x) (binds : ∀ h c, s.opened h c = c)
    (rule : ZMod 3 → Bool) (h : ZMod 3) :
    s.emit rule h = Consensus.CommitReveal.output h x (rule h) := by
  show (if rule h then h else h + s.opened h (s.committed h)) =
    (bif rule h then h else h + x)
  rw [binds, hides]
  cases rule h <;> rfl

noncomputable section

/-- A deployment: the law of the sum of the other values, and what is installed. -/
structure Platform where
  others : PMF (ZMod 3)
  installed : Installation

/-- A uniform sum and the specified installation. -/
def ideal : Platform := ⟨PMF.uniformOfFintype (ZMod 3), specified⟩

/-- The law of the output under a rule for withholding. -/
def Platform.output (p : Platform) (rule : ZMod 3 → Bool) : PMF (ZMod 3) :=
  p.others.map (p.installed.emit rule)

/-- Under the three premises on the values, the output of the platform has the
law of the model's output. -/
theorem Platform.output_eq (p : Platform)
    (uniform : p.others = PMF.uniformOfFintype (ZMod 3))
    (hides : ∀ h h', p.installed.committed h = p.installed.committed h')
    (binds : ∀ h c, p.installed.opened h c = c) (rule : ZMod 3 → Bool) :
    p.output rule = Consensus.CommitReveal.outputLaw (p.installed.committed 0) rule := by
  have same : p.installed.emit rule =
      fun h => Consensus.CommitReveal.output h (p.installed.committed 0) (rule h) :=
    funext (fun h => p.installed.emit_eq (p.installed.committed 0)
      (fun h' => hides h' 0) binds rule h)
  show p.others.map (p.installed.emit rule) = (PMF.uniformOfFintype (ZMod 3)).map
    (fun h => Consensus.CommitReveal.output h (p.installed.committed 0) (rule h))
  rw [uniform, same]

/-- With a deposit that is not collected, withholding pays for a prize of two. -/
theorem unenforced_pays :
    ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) 1 (fun _ => false) h <
      ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h :=
  Consensus.CommitReveal.withholding_pays 2 (unenforced.forfeited : ℝ) (x := (1 : ZMod 3))
    (by decide +kernel) 0 (by
      show ((0 : ℕ) : ℝ) < 2
      norm_num)

def premises : List (Premise Platform) := [
  ⟨"others/sum-of-the-other-values-uniform",
    "The sum of the other participants' values is uniform. One honest participant whose value is uniform and independent of the rest is the intended means; how values are generated is not modelled.",
    fun p => p.others = PMF.uniformOfFintype (ZMod 3)⟩,
  ⟨"commitment/hiding",
    "The value the last revealer commits does not depend on the other values. This is the hiding of the other commitments; no commitment scheme is modelled and no computational claim is made.",
    fun p => ∀ h h', p.installed.committed h = p.installed.committed h'⟩,
  ⟨"commitment/binding",
    "The value the last revealer can open is the value it committed. This is the binding of its own commitment.",
    fun p => ∀ h c, p.installed.opened h c = c⟩,
  ⟨"deposit/forfeited-as-posted",
    "A last revealer that withholds forfeits exactly the deposit posted. That the deposit is collected is an obligation on the surrounding system.",
    fun p => p.installed.forfeited = p.installed.posted⟩]

def biasArgument : Argument Platform premises where
  name := "deployment/no-withholding-rule-more-than-doubles-any-event"
  description := "Under every rule for withholding, every event on the output is at most twice as likely as under a uniform source. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding"]
  known := by simp [premises]
  conclusion p := ∀ (rule : ZMod 3 → Bool) (B : Set (ZMod 3)),
    (p.output rule).toOuterMeasure B ≤ 2 * (PMF.uniformOfFintype (ZMod 3)).toOuterMeasure B
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    intro rule B
    rw [p.output_eq uniform hides binds rule]
    exact Consensus.CommitReveal.event_at_most_doubles _ rule B

def uniformArgument : Argument Platform premises where
  name := "deployment/revealing-gives-a-uniform-output"
  description := "When the last revealer always reveals, the output is uniform. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding"]
  known := by simp [premises]
  conclusion p := p.output (fun _ => false) = PMF.uniformOfFintype (ZMod 3)
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    rw [p.output_eq uniform hides binds (fun _ => false)]
    exact Consensus.CommitReveal.reveal_law _

def incentiveArgument : Argument Platform premises where
  name := "deployment/revealing-is-best-when-the-posted-deposit-covers-the-stake"
  description := "For a last revealer whose values for the outputs differ by no more than the deposit posted, revealing is at least as good as any rule for withholding, at every sum of the other values. Nothing about the commitments or the other values is needed."
  dependencies := ["deposit/forfeited-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ (u : ZMod 3 → ℝ), (∀ g g', u g - u g' ≤ (p.installed.posted : ℝ)) →
    ∀ (x : ZMod 3) (rule : ZMod 3 → Bool) (h : ZMod 3),
      Consensus.CommitReveal.payoff u (p.installed.forfeited : ℝ) x rule h ≤
        Consensus.CommitReveal.payoff u (p.installed.forfeited : ℝ) x (fun _ => false) h
  proof p evidence := by
    have enforced : p.installed.forfeited = p.installed.posted :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    intro u bounded x rule h
    rw [enforced]
    exact Consensus.CommitReveal.reveal_dominates u _ bounded x rule h

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/commitments-that-leak-fix-the-output",
      "On an installation whose last revealer commits a value that depends on the other values, the output is zero at every sum, with nothing withheld. The hiding premise is not redundant.",
      ∀ h : ZMod 3, leaky.emit (fun _ => false) h = 0, leaky_fixes⟩,
    ⟨"boundary/commitments-that-do-not-bind-fix-the-output",
      "On an installation whose last revealer can open a value other than the one it committed, the output is zero at every sum, with nothing withheld. The binding premise is not redundant.",
      ∀ h : ZMod 3, unbound.emit (fun _ => false) h = 0, unbound_fixes⟩,
    ⟨"boundary/uncollected-deposit-makes-withholding-pay",
      "On an installation whose deposit is posted and not collected, withholding when the sum already is the target is strictly better in total than revealing, for a prize of two. The deposit premise is not redundant.",
      ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) 1 (fun _ => false) h <
        ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h,
      unenforced_pays⟩]
  arguments := [biasArgument, uniformArgument, incentiveArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def commitmentPackage : AssumptionPackage premises :=
  ⟨"sound-commitments",
    "Commitments hide and bind: the last revealer commits before it can see the other values and opens what it committed. Nothing is assumed about how the values are drawn or about the deposit.",
    ["commitment/hiding", "commitment/binding"], by decide, by simp [premises]⟩

def entropyPackage : AssumptionPackage premises :=
  ⟨"honest-entropy", "The sum of the other participants' values is uniform.",
    ["others/sum-of-the-other-values-uniform"], by decide, by simp [premises]⟩

def depositPackage : AssumptionPackage premises :=
  ⟨"enforced-deposit", "A last revealer that withholds forfeits the deposit posted.",
    ["deposit/forfeited-as-posted"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [commitmentPackage, entropyPackage, depositPackage], by decide⟩

end
end Dovetail.Examples.CommitReveal
