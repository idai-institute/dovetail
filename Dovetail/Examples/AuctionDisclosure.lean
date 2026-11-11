import Dovetail.Examples.AuctionIncentives

/-! Full-lifetime simulation with one permitted disclosure query. The simulator
knows the coalition's types, code and local transcript. Only the ideal release
oracle knows outsiders' bids, and it is called at close with the binding coalition
admissions. Equality covers all finite horizons, including post-release attacks. -/
noncomputable section
namespace Dovetail.Examples.Auction.Disclosure
open scoped Classical
variable {C : Set Player} {Memory : Type}

theorem bind_eq_of_support {X Y : Type} (p : PMF X) (f g : X → PMF Y)
    (eq : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : p x = 0
  · simp [hx]
  · rw [eq x ((PMF.mem_support_iff p x).mpr hx)]

abbrev Outcome := Option Player × ℕ
abbrev ReleaseOracle (C : Set Player) := (C → Local) → Outcome

structure Visible (C : Set Player) where
  clock : ℕ
  admissions : C → Local
  previous : C → Option Action
  outcome : Option Outcome

def erase (s : State) : Visible C :=
  ⟨s.clock, fun i => s.admissions i.val, fun i => s.previous i.val, released s⟩

def observations (s : Visible C) (i : C) : arena.View 0 := (s.clock, s.admissions i, s.previous i, s.outcome)

def releaseOracle (values : arena.Types) : ReleaseOracle C := fun admitted =>
  let r : Reports := fun i => if hi : i ∈ C then (admitted ⟨i, hi⟩).map Prod.snd else some (values i)
  (chooseWinner r, price r)

/-- Release is queried once, on the close transition. No query occurs during
admission or after settlement. The simulator has no access to honest inputs. -/
def advance (oracle : ReleaseOracle C) (s : Visible C) (a : C → Action) : Visible C :=
  if 3 ≤ s.clock then s
  else if s.clock < 2 then
    ⟨s.clock + 1, fun i => admit (s.admissions i) (a i), fun i => some (a i), none⟩
  else {s with clock := 3, outcome := some (oracle s.admissions)}

def Ready (values : arena.Types) (C : Set Player) (s : State) : Prop :=
  ∃ time ≤ 3, Admitted values C time s

theorem ready_advance (values : arena.Types) (s : State) (a : C → Action)
    (ready : Ready values C s) : Ready values C (transition s true (attackActions values s a)) := by
  obtain ⟨time, bound, old⟩ := ready
  by_cases closed : 3 ≤ s.clock
  · rw [settlement_final s closed]
    exact ⟨time, bound, old⟩
  · refine ⟨time + 1, by have := old.1; omega, ?_⟩
    apply admitted_step values C time s _ (by have := old.1; omega) old
    intro j hj
    simp [attackActions, hj]

theorem ready_run (values : arena.Types) (attack : arena.CoalitionPolicy C Memory) (time : ℕ) :
    ∀ w ∈ (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) time).support,
      Ready values C (History.current w.1) := by
  induction time with
  | zero =>
    intro w hw
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind] at hw
    obtain ⟨m, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact ⟨0, by omega, rfl, fun _ _ => rfl⟩
  | succ time ih =>
    intro w hw
    obtain ⟨old, ho, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    rw [coalitionNext_eq] at hw
    obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact ready_advance values _ choice.1 (ih old ho)

theorem erase_advance (values : arena.Types) (s : State) (a : C → Action)
    (ready : Ready values C s) :
    erase (C := C) (transition s true (attackActions values s a)) =
      advance (releaseOracle values) (erase s) a := by
  by_cases closed : 3 ≤ s.clock
  · simp [settlement_final s closed, advance, erase, closed]
  · by_cases before : s.clock < 2
    · simp only [transition, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        if_neg closed, if_pos before, advance, erase]
      simp [closed, before, released, show ¬ 3 ≤ s.clock + 1 by omega,
        attackActions, Subtype.property]
    · have eq : reports s = fun i => if hi : i ∈ C then
          ((fun j : C => s.admissions j.val) ⟨i, hi⟩).map Prod.snd else some (values i) := by
        funext i
        by_cases hi : i ∈ C
        · simp [reports, hi]
        · obtain ⟨time, _, old⟩ := ready
          have clock := old.1
          have nonzero : time ≠ 0 := by omega
          simp [hi, reports, old.2 i hi, nonzero]
      simp [transition, closed, before, advance, erase, released, releaseOracle, show reports {s with clock := 3} = reports s from rfl, eq]

/-- Store the entire permitted sequence of bidder observations, not merely the
last view. The adversary's separate Memory may also retain all its random choices. -/
def transcript (h : arena.Hist) : List (C → arena.View 0) :=
  (fun i : C => view h.1 i.val) :: h.2.reverse.map (fun round i => view round.2.2.2 i.val)

theorem transcript_advance (h : arena.Hist) (a : Player → Action) (s : State) :
    transcript (C := C) (History.advance h true a (s, [])) =
      transcript h ++ [fun i => view s i.val] := by
  simp [transcript, History.advance, List.reverse_cons, List.map_append]

structure World (C : Set Player) (Memory : Type) where
  visible : Visible C
  memory : Memory
  transcript : List (C → arena.View 0)

def project (w : arena.CoalitionWorld Memory) : World C Memory :=
  ⟨erase (History.current w.1), w.2, transcript w.1⟩

def advanceWorld (oracle : ReleaseOracle C) (w : World C Memory)
    (choice : (C → Action) × Memory) : World C Memory :=
  let visible := advance oracle w.visible choice.1
  ⟨visible, choice.2, w.transcript ++ [observations visible]⟩

def next (inputs : C → Bid) (attack : arena.CoalitionPolicy C Memory)
    (oracle : ReleaseOracle C) (w : World C Memory) : PMF (World C Memory) :=
  (attack.move inputs (observations w.visible) w.memory).map (advanceWorld oracle w)

def simulate (inputs : C → Bid) (attack : arena.CoalitionPolicy C Memory)
    (oracle : ReleaseOracle C) : ℕ → PMF (World C Memory)
  | 0 => (attack.initial inputs).map fun memory =>
      ⟨erase initial, memory, [observations (erase initial)]⟩
  | t + 1 => (simulate inputs attack oracle t).bind (next inputs attack oracle)

theorem project_advance (values : arena.Types) (w : arena.CoalitionWorld Memory)
    (choice : (C → Action) × Memory) (ready : Ready values C (History.current w.1)) :
    project (attackAdvance values w choice) =
      advanceWorld (releaseOracle values) (project w) choice := by
  have eq := erase_advance values (History.current w.1) choice.1 ready
  unfold project attackAdvance advanceWorld
  simp only [History.current_advance, transcript_advance]
  change World.mk _ _ _ = World.mk _ _ _
  congr 1
  erw [transcript_advance]
  have obs := congrArg observations eq
  exact congrArg (fun v : C → arena.View 0 => transcript w.1 ++ [v]) obs

/-- Exact simulation of observations, full transcript and arbitrary retained memory,
for the same attack code at every finite horizon. The simulator receives only own
inputs and a single-use public-result oracle; it never receives outsiders' bids. -/
theorem full_lifetime_simulation (values : arena.Types) (attack : arena.CoalitionPolicy C Memory) (time : ℕ) :
    (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) time).map project =
      simulate (fun i => values i.val) attack (releaseOracle values) time := by
  induction time with
  | zero =>
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind,
      PMF.map_comp, simulate]
    rfl
  | succ time ih =>
    simp only [Arena.runCoalition, PMF.map_bind, simulate]
    rw [← ih, PMF.bind_map]
    apply bind_eq_of_support
    intro w hw
    rw [coalitionNext_eq, PMF.map_comp]
    unfold next
    apply congrArg (fun f => (attack.move (fun i => values i.val)
      (fun i => view (History.current w.1) i.val) w.2).map f)
    funext choice
    exact project_advance values w choice (ready_run values attack time w hw)
end Dovetail.Examples.Auction.Disclosure
