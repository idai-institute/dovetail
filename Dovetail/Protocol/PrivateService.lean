import Dovetail.Protocol.Language
import Dovetail.AdaptivePrivacy

/-! A reusable privacy firewall for arbitrary terminating DSL clients, including
randomized and adaptively chosen queries. Each accepted call consumes one token;
exhausted calls return a data-independent refusal. The proof protects the complete
public query/reply log AND arbitrary client output, not just the final reply.
The private database is a service parameter and is never returned in public state.
-/
noncomputable section
namespace Dovetail.Protocol.PrivateService
open scoped ENNReal
variable {Input Query Reply Result Seed : Type}

structure State (Query Reply : Type) where
  remaining : ℕ
  log : List (Query × Option Reply)

abbrev interface (Query Reply : Type) : Interface := ⟨Query, fun _ => Option Reply⟩

abbrev service (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ) : Service (interface Query Reply) where
  State := State Query Reply
  initial := PMF.pure ⟨budget, []⟩
  invoke q s := match s.remaining with
    | 0 => PMF.pure ((⟨0, s.log ++ [(q, none)]⟩ : State Query Reply), none)
    | b + 1 => (answer input q).map (fun r => ((⟨b, s.log ++ [(q, some r)]⟩ : State Query Reply), some r))

theorem eval_call_zero (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (q : Query) (next : Option Reply → Program (interface Query Reply) Result)
    (s : State Query Reply) (zero : s.remaining = 0) :
    Program.eval (service answer input budget) (.call q next) s =
      Program.eval (service answer input budget) (next none) ⟨0, s.log ++ [(q, none)]⟩ := by
  simp only [Program.eval, service, zero, PMF.pure_bind]

theorem eval_call_succ (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (q : Query) (next : Option Reply → Program (interface Query Reply) Result)
    (s : State Query Reply) (b : ℕ) (successor : s.remaining = b + 1) :
    Program.eval (service answer input budget) (.call q next) s =
      (answer input q).bind (fun r => Program.eval (service answer input budget) (next (some r))
        ⟨b, s.log ++ [(q, some r)]⟩) := by
  simp only [Program.eval, service, successor, PMF.bind_map, Function.comp_def]

theorem constant_privacy (adjacent : Input → Input → Prop) (p : PMF Result)
    (epsilon : ℝ) (nonnegative : 0 ≤ epsilon) :
    Properties.DifferentialPrivacy epsilon 0 adjacent (fun _ => p) := by
  refine ⟨nonnegative, ?_⟩
  intro _ _ _ event
  have one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp epsilon) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr nonnegative)
  simpa using mul_le_mul_left one (p.toOuterMeasure event)

/-- Private local randomization by the analyst costs no privacy budget. -/
theorem mixture_privacy (adjacent : Input → Input → Prop) (p : PMF Seed)
    (next : Input → Seed → PMF Result) (epsilon : ℝ) (nonnegative : 0 ≤ epsilon)
    (privacy : ∀ seed, Properties.DifferentialPrivacy epsilon 0 adjacent (fun input => next input seed)) :
    Properties.DifferentialPrivacy epsilon 0 adjacent (fun input => p.bind (next input)) := by
  classical
  refine ⟨nonnegative, ?_⟩
  intro x y near event
  have atoms : ∀ seed r, next x seed r ≤ ENNReal.ofReal (Real.exp epsilon) * next y seed r := by
    intro seed r
    simpa [PMF.toOuterMeasure_apply_singleton] using (privacy seed).2 x y near {r}
  have bound := Sampling.event_bound
    (Properties.adaptive_likelihood p p (next x) (next y) 1 (ENNReal.ofReal (Real.exp epsilon))
      (fun _ => by simp) atoms) event
  simpa using bound

/-- End-to-end DP for EVERY client interaction tree. The query may depend on
all previous answers, and the caller may sample, stop early, or keep querying
after exhaustion. A client cannot read the private service parameter directly. -/
theorem eval_privacy [Nonempty Reply] (adjacent : Input → Input → Prop)
    (answer : Input → Query → PMF Reply) (epsilon : ℝ)
    (nonnegative : 0 ≤ epsilon)
    (privacy : ∀ q, Properties.DifferentialPrivacy epsilon 0 adjacent (fun input => answer input q))
    (budget : ℕ) (p : Program (interface Query Reply) Result) (s : State Query Reply) :
    Properties.DifferentialPrivacy (Output := State Query Reply × Result) (s.remaining * epsilon) 0 adjacent
      (fun input => Program.eval (service answer input budget) p s) := by
  induction p generalizing s with
  | pure r =>
    simpa only [Program.eval] using constant_privacy adjacent (PMF.pure (s, r))
      (s.remaining * epsilon) (mul_nonneg (Nat.cast_nonneg _) nonnegative)
  | call q next ih =>
    change Query at q
    cases hs : s.remaining with
    | zero =>
      simp_rw [eval_call_zero answer _ budget q next s hs]
      simpa only [hs] using ih none (⟨0, s.log ++ [(q, none)]⟩ : State Query Reply)
    | succ b =>
      have h := Properties.differential_adaptive (Y := State Query Reply × Result) adjacent (fun input => answer input q)
        (fun input r => Program.eval (service answer input budget) (next (some r)) ⟨b, s.log ++ [(q, some r)]⟩)
        epsilon (b * epsilon) (privacy q) (fun r => ih (some r) ⟨b, s.log ++ [(q, some r)]⟩)
      have arithmetic : epsilon + b * epsilon = ((b + 1 : ℕ) : ℝ) * epsilon := by push_cast; ring
      simp_rw [eval_call_succ answer _ budget q next s b hs]
      simpa only [hs, arithmetic] using h
  | sample count law next ih =>
    exact mixture_privacy (Result := State Query Reply × Result) adjacent law (fun input seed => Program.eval (service answer input budget) (next seed) s)
      _ (mul_nonneg (Nat.cast_nonneg _) nonnegative) (fun seed => ih seed s)

theorem run_privacy [Nonempty Reply] (adjacent : Input → Input → Prop)
    (answer : Input → Query → PMF Reply) (epsilon : ℝ) (nonnegative : 0 ≤ epsilon)
    (privacy : ∀ q, Properties.DifferentialPrivacy epsilon 0 adjacent (fun input => answer input q))
    (budget : ℕ) (p : Program (interface Query Reply) Result) :
    Properties.DifferentialPrivacy (Output := State Query Reply × Result) (budget * epsilon) 0 adjacent
      (fun input => Program.run (service answer input budget) p) := by
  simpa only [Program.run, service, PMF.pure_bind] using
    eval_privacy adjacent answer epsilon nonnegative privacy budget p ⟨budget, []⟩

/-- Exhaustion is an actual service transition, not an assumption that clients
voluntarily stop. The public refusal can be included in the adversary's view. -/
theorem exhausted (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (log : List (Query × Option Reply)) (q : Query) :
    (service answer input budget).invoke q ⟨0, log⟩ = PMF.pure (⟨0, log ++ [(q, none)]⟩, none) := rfl
def accounted (s : State Query Reply) : ℕ :=
  s.remaining + s.log.countP (fun entry => entry.2.isSome)

theorem invoke_accounting (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (q : Query) (s : State Query Reply) (out : State Query Reply × Option Reply)
    (possible : out ∈ ((service answer input budget).invoke q s).support) :
    accounted out.1 = accounted s := by
  cases s with
  | mk remaining log =>
    cases remaining with
    | zero =>
      have eq : out = (⟨0, log ++ [(q, none)]⟩, none) := by simpa [service] using possible
      rw [eq]
      simp [accounted, List.countP_append]
    | succ b =>
      obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
      simp [accounted, List.countP_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem eval_accounting (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (p : Program (interface Query Reply) Result) (s : State Query Reply)
    (out : State Query Reply × Result)
    (possible : out ∈ (Program.eval (service answer input budget) p s).support) :
    accounted out.1 = accounted s := by
  induction p generalizing s out with
  | pure r =>
    have eq : out = (s, r) := by simpa [Program.eval] using possible
    simp [eq]
  | call q next ih =>
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
    exact (ih mid.2 mid.1 out ho).trans (invoke_accounting answer input budget q s mid hm)
  | sample count law next ih =>
    obtain ⟨seed, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
    exact ih seed s out ho

theorem accepted_calls_bounded (answer : Input → Query → PMF Reply) (input : Input) (budget : ℕ)
    (p : Program (interface Query Reply) Result) (out : State Query Reply × Result)
    (possible : out ∈ (Program.run (service answer input budget) p).support) :
    out.1.log.countP (fun entry => entry.2.isSome) ≤ budget := by
  have evalPossible : out ∈ (Program.eval (service answer input budget) p ⟨budget, []⟩).support := by
    simpa only [Program.run, service, PMF.pure_bind] using possible
  have h := eval_accounting answer input budget p ⟨budget, []⟩ out evalPossible
  simp only [accounted, List.countP_nil, Nat.add_zero] at h
  omega

end Dovetail.Protocol.PrivateService
