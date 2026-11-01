import Dovetail.Protocol.Refinement

/-! Refinement across different interfaces. Every concrete call, including extra
ports, must have an abstract simulation. Clients may retain and return arbitrary
local data. Observer preservation is checked against an independently supplied
concrete observer, never obtained by defining concrete observations away. -/
noncomputable section
namespace Dovetail.Protocol

structure OpenRefinement {I J : Interface} (C : Service I) (A : Service J) where
  project : C.State → A.State
  simulateCall : (c : I.Call) → Program J (I.Reply c)
  initial : C.initial.map project = A.initial
  invoke : ∀ c s, (C.invoke c s).map (fun out => (project out.1, out.2)) =
    (simulateCall c).eval A (project s)

namespace OpenRefinement
variable {I J : Interface} {C : Service I} {A : Service J} (R : OpenRefinement C A)

theorem eval {X : Type} (p : Program I X) (s : C.State) :
    (p.eval C s).map (fun out => (R.project out.1, out.2)) =
      (p.link R.simulateCall).eval A (R.project s) := by
  induction p generalizing s with
  | pure x => simp [Program.eval, Program.link, PMF.pure_map]
  | sample n law next ih =>
    simp only [Program.eval, Program.link, PMF.map_bind]
    congr 1; funext x; exact ih _ _
  | call c next ih =>
    simp only [Program.eval, Program.link, Program.eval_bind, PMF.map_bind]
    simp_rw [ih]
    have h := congrArg (fun law => law.bind (fun out =>
      ((next out.2).link R.simulateCall).eval A out.1)) (R.invoke c s)
    simpa only [PMF.bind_map, Function.comp_def] using h

theorem run {X : Type} (p : Program I X) :
    (p.run C).map (fun out => (R.project out.1, out.2)) =
      (p.link R.simulateCall).run A := by
  simp only [Program.run, PMF.map_bind]
  simp_rw [R.eval]
  have h := congrArg (fun law => law.bind ((p.link R.simulateCall).eval A)) R.initial
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- The concrete observer is a separate input with a proof obligation. All
client results (including retained private memory) and chosen public ports count. -/
theorem observed {X View : Type} (p : Program I X)
    (concreteView : C.State × X → View) (abstractView : A.State × X → View)
    (complete : ∀ s x, concreteView (s, x) = abstractView (R.project s, x)) :
    (p.run C).map concreteView = ((p.link R.simulateCall).run A).map abstractView := by
  rw [← R.run, PMF.map_comp]
  congr 1
  funext out
  exact complete out.1 out.2

/-- Simulators compose over all concrete calls, including calls absent from the
middle interface. No surjectivity or honest-client restriction is used. -/
abbrev comp {K : Interface} {B : Service K} (S : OpenRefinement A B) : OpenRefinement C B where
  project := S.project ∘ R.project
  simulateCall c := (R.simulateCall c).link S.simulateCall
  initial := by rw [← PMF.map_comp, R.initial, S.initial]
  invoke c s := by
    have h := congrArg (fun law => law.map (fun out => (S.project out.1, out.2))) (R.invoke c s)
    simpa only [PMF.map_comp, Function.comp_def, S.eval] using h
end OpenRefinement

/-- The existing same-interface refinement is an instance of the stronger API. -/
def ServiceRefinement.openRefinement {I : Interface} {C A : Service I}
    (R : ServiceRefinement C A) : OpenRefinement C A where
  project := R.project
  simulateCall c := .call c .pure
  initial := R.initial
  invoke c s := by simpa [Program.eval, PMF.bind_pure] using R.invoke c s

namespace Program
variable {I : Interface} {X : Type}
abbrev Exchange (I : Interface) := (c : I.Call) × I.Reply c

/-- Record every call/reply in order, including extra ports and rejected calls.
Sampling remains private unless the client explicitly returns it. -/
def traced : Program I X → Program I (X × List (Exchange I))
  | .pure x => .pure (x, [])
  | .call c next => .call c fun r =>
      (traced (next r)).bind fun out => .pure (out.1, ⟨c, r⟩ :: out.2)
  | .sample n law next => .sample n law (fun r => traced (next r))

theorem traced_erases (S : Service I) (p : Program I X) (s : S.State) :
    ((p.traced).eval S s).map (fun out => (out.1, out.2.1)) = p.eval S s := by
  induction p generalizing s with
  | pure x => simp [traced, eval, PMF.pure_map]
  | call c next ih =>
    simp only [traced, eval, eval_bind, PMF.map_bind, PMF.pure_map]
    congr 1; funext out
    simpa only [PMF.map, Function.comp_def] using ih out.2 out.1
  | sample n law next ih =>
    simp only [traced, eval, PMF.map_bind]
    congr 1; funext x; exact ih _ _

/-- Every concrete transcript, including private results the client chooses to
retain, is covered by the cross-interface simulation theorem. -/
theorem traced_refines {J : Interface} {C : Service I} {A : Service J}
    (R : OpenRefinement C A) (p : Program I X) :
    (p.traced.run C).map (fun out => (R.project out.1, out.2)) =
      ((p.traced.link R.simulateCall).run A) := R.run p.traced
end Program
end Dovetail.Protocol
