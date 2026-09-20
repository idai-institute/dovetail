import Dovetail.Protocol.Language
import Dovetail.Utility
import Dovetail.Online

noncomputable section
namespace Dovetail.Protocol

/-- Exact stateful implementation correctness for every permitted request. Call
    translation can itself be a program by using `Program.implemented`. -/
structure ServiceRefinement {I : Interface} (C A : Service I) where
  project : C.State → A.State
  initial : C.initial.map project = A.initial
  invoke : ∀ c s, (C.invoke c s).map (fun out => (project out.1, out.2)) = A.invoke c (project s)

namespace ServiceRefinement
variable {I : Interface} {C A : Service I}

theorem eval (R : ServiceRefinement C A) {Result : Type} (p : Program I Result) (s : C.State) :
    (p.eval C s).map (fun out => (R.project out.1, out.2)) = p.eval A (R.project s) := by
  induction p generalizing s with
  | pure x => simp [Program.eval, PMF.pure_map]
  | sample n law next ih =>
    simp only [Program.eval, PMF.map_bind]
    congr 1; funext x; exact ih _ _
  | call c next ih =>
    simp only [Program.eval, PMF.map_bind]
    simp_rw [ih]
    have h := congrArg (fun law => law.bind (fun out => (next out.2).eval A out.1)) (R.invoke c s)
    simpa only [PMF.bind_map, Function.comp_def] using h

theorem run (R : ServiceRefinement C A) {Result : Type} (p : Program I Result) :
    (p.run C).map (fun out => (R.project out.1, out.2)) = p.run A := by
  simp only [Program.run, PMF.map_bind]
  simp_rw [R.eval]
  have h := congrArg (fun law => law.bind (p.eval A)) R.initial
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- One abstraction transports every observable output law of every client program. -/
theorem observed (R : ServiceRefinement C A) {Result View : Type} (p : Program I Result)
    (view : A.State × Result → View) :
    (p.run C).map (fun out => view (R.project out.1, out.2)) = (p.run A).map view := by
  rw [← R.run p, PMF.map_comp]
  rfl

def comp {B : Service I} (CA : ServiceRefinement C A) (AB : ServiceRefinement A B) :
    ServiceRefinement C B where
  project := AB.project ∘ CA.project
  initial := by rw [← PMF.map_comp, CA.initial, AB.initial]
  invoke c s := by
    have h := congrArg (fun p => p.map (fun out => (AB.project out.1, out.2))) (CA.invoke c s)
    simpa only [PMF.map_comp, Function.comp_def, AB.invoke] using h

/-- Refine one disjoint component while preserving the other component's full state. -/
def parallel {J : Interface} (sim : ServiceRefinement C A) (other : Service J) :
    ServiceRefinement (C.parallel other) (A.parallel other) where
  project s := (sim.project s.1, s.2)
  initial := by
    simp only [Service.parallel, PMF.map_bind, PMF.map_comp]
    have h := congrArg (fun p => p.bind (fun a => other.initial.map (fun r => (a, r)))) sim.initial
    simpa only [PMF.bind_map, Function.comp_def] using h
  invoke c s := by
    cases c with
    | inl c =>
      simp only [Service.parallel, PMF.map_comp]
      have h := congrArg (fun p => p.map (fun out => ((out.1, s.2), out.2))) (sim.invoke c s.1)
      simpa only [PMF.map_comp, Function.comp_def] using h
    | inr c => simp [Service.parallel, PMF.map_comp, Function.comp_def]
end ServiceRefinement
end Dovetail.Protocol
