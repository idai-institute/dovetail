import Dovetail.Institutions.ParticipatoryBudgeting.ResidualFairness
import Dovetail.Optimization.FiniteMax
import Mathlib.Data.List.Sublists

/-! Exact allocation: approval ballots use Residual-Budget Greedy; general scores
use a Greedy Cohesive Rule enumerating project bundles and observed utilities.
Both receive exhaustive completion. No maximization or fairness oracle is an
input, and proportional shares always use the original electorate and budget. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators
open Optimization

/-- Canonical executable enumeration; no choice-based `Finset.toList`. -/
def subsets (k : ℕ) : List (Finset (Fin k)) :=
  (List.finRange k).sublists.map List.toFinset

theorem subsets_complete {k : ℕ} (S : Finset (Fin k)) : S ∈ subsets k := by
  let xs := (List.finRange k).filter (fun i => i ∈ S)
  apply List.mem_map.mpr
  refine ⟨xs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp [xs]

structure Candidate (n m : ℕ) where
  voters : Voters n
  projects : Projects m
  level : ℕ
  deriving DecidableEq

namespace Election
variable {n m : ℕ} (E : Election n m)

def Eligible (remaining : Voters n) (c : Candidate n m) : Prop :=
  c.voters ⊆ remaining ∧ E.Cohesive c.voters c.projects c.level

instance (remaining : Voters n) (c : Candidate n m) : Decidable (E.Eligible remaining c) :=
  inferInstanceAs (Decidable (c.voters ⊆ remaining ∧ c.voters.Nonempty ∧
    n * E.expense c.projects ≤ c.voters.card * E.budget ∧
    ∀ i ∈ c.voters, c.level ≤ E.utility i c.projects))

/-- A bundle and threshold determine the largest eligible voter group directly. -/
def supporters (remaining : Voters n) (T : Projects m) (beta : ℕ) : Voters n :=
  remaining.filter (fun i => beta ≤ E.utility i T)

def proposal (remaining : Voters n) (T : Projects m) (i : Fin n) : Candidate n m :=
  ⟨E.supporters remaining T (E.utility i T), T, E.utility i T⟩

/-- Only observed utility levels are needed: no voter subsets or numeric ranges. -/
def candidates (remaining : Voters n) : List (Candidate n m) :=
  ((subsets m).flatMap fun T => (List.finRange n).map (E.proposal remaining T)).filter
    (fun c => E.Eligible remaining c)

theorem candidate_sound (remaining : Voters n) (c : Candidate n m)
    (member : c ∈ E.candidates remaining) : E.Eligible remaining c :=
  of_decide_eq_true (List.mem_filter.mp member).2

/-- Every feasible group/bundle/threshold is dominated by an enumerated proposal. -/
theorem candidate_cover (remaining : Voters n) (c : Candidate n m)
    (eligible : E.Eligible remaining c) :
    ∃ d ∈ E.candidates remaining, c.level ≤ d.level := by
  obtain ⟨i, hi, minimum⟩ := Finset.exists_min_image c.voters
    (fun j => E.utility j c.projects) eligible.2.1
  let d := E.proposal remaining c.projects i
  have sub : c.voters ⊆ d.voters := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨eligible.1 hj, minimum j hj⟩
  have hd : E.Eligible remaining d := by
    refine ⟨Finset.filter_subset _ _, eligible.2.1.mono sub, ?_, ?_⟩
    · exact eligible.2.2.1.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub))
    · intro j hj; exact (Finset.mem_filter.mp hj).2
  refine ⟨d, List.mem_filter.mpr ⟨?_, decide_eq_true hd⟩, eligible.2.2.2 i hi⟩
  apply List.mem_flatMap.mpr
  refine ⟨c.projects, subsets_complete _, ?_⟩
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

def dummy : Candidate n m := ⟨∅, ∅, 0⟩
def candidateScore (c : Candidate n m) : ℚ :=
  if c.voters.Nonempty then (c.level : ℚ) + 1 else 0

def menu (remaining : Voters n) : Menu (Candidate n m) := ⟨dummy, E.candidates remaining⟩
def select (remaining : Voters n) : Candidate n m := (E.menu remaining).maximize candidateScore

theorem select_mem (remaining : Voters n) :
    E.select remaining = dummy ∨ E.Eligible remaining (E.select remaining) := by
  have h := (E.menu remaining).maximize_mem candidateScore
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (E.candidate_sound remaining _ h)

theorem select_eligible (remaining : Voters n) (hne : remaining.Nonempty) :
    E.Eligible remaining (E.select remaining) := by
  rcases E.select_mem remaining with h | h
  · obtain ⟨d, hd, _⟩ := E.candidate_cover remaining ⟨remaining, ∅, 0⟩
      ⟨Finset.Subset.refl _, hne, by simp, fun _ _ => Nat.zero_le _⟩
    have ed := E.candidate_sound remaining d hd
    have bound := (E.menu remaining).maximize_optimal candidateScore d (List.mem_cons_of_mem _ hd)
    change candidateScore d ≤ candidateScore (E.select remaining) at bound
    rw [h] at bound
    simp [candidateScore, dummy, ed.2.1] at bound
    have positive : (0 : ℚ) ≤ d.level := Nat.cast_nonneg _
    linarith
  · exact h

theorem select_maximal (remaining : Voters n) (c : Candidate n m)
    (hc : E.Eligible remaining c) : c.level ≤ (E.select remaining).level := by
  obtain ⟨d, hd, dominate⟩ := E.candidate_cover remaining c hc
  have hs := E.select_eligible remaining (hc.2.1.mono hc.1)
  have ed := E.candidate_sound remaining d hd
  have bound := (E.menu remaining).maximize_optimal candidateScore d (List.mem_cons_of_mem _ hd)
  change candidateScore d ≤ candidateScore (E.select remaining) at bound
  simp only [candidateScore, if_pos ed.2.1, if_pos hs.2.1] at bound
  have level : d.level ≤ (E.select remaining).level := by
    exact_mod_cast (by linarith : (d.level : ℚ) ≤ (E.select remaining).level)
  exact dominate.trans level


/-- At most one nonempty voter group is removed in each round. -/
def greedy (E : Election n m) : ℕ → Voters n → Projects m
  | 0, _ => ∅
  | fuel + 1, remaining =>
      if remaining.Nonempty then
        let c := E.select remaining
        c.projects ∪ E.greedy fuel (remaining \ c.voters)
      else ∅

/-- Accounting and representation are proved together. The proportional budget
is always measured against the original n, including in recursive calls. -/
theorem greedy_spec (fuel : ℕ) (remaining : Voters n) (enough : remaining.card ≤ fuel) :
    n * E.expense (E.greedy fuel remaining) ≤ remaining.card * E.budget ∧
    ∀ S T beta, S ⊆ remaining → E.Cohesive S T beta →
      ∃ i ∈ S, beta ≤ E.utility i (E.greedy fuel remaining) := by
  induction fuel generalizing remaining with
  | zero =>
      have hempty : remaining = ∅ := Finset.card_eq_zero.mp (by omega)
      subst remaining
      refine ⟨by simp [greedy], ?_⟩
      intro S T beta sub coh
      have empty : S = ∅ := Finset.subset_empty.mp sub
      simpa [empty] using coh.1
  | succ fuel ih =>
      by_cases hn : remaining.Nonempty
      · let c := E.select remaining
        have eligible : E.Eligible remaining c := E.select_eligible remaining hn
        have card := Finset.card_sdiff_add_card_eq_card eligible.1
        have positive : 0 < c.voters.card := Finset.card_pos.mpr eligible.2.1
        have small : (remaining \ c.voters).card ≤ fuel := by omega
        obtain ⟨account, fair⟩ := ih (remaining \ c.voters) small
        have equation : E.greedy (fuel + 1) remaining =
            c.projects ∪ E.greedy fuel (remaining \ c.voters) := by simp [greedy, hn, c]
        rw [equation]
        refine ⟨?_, ?_⟩
        · have union := E.expense_union c.projects (E.greedy fuel (remaining \ c.voters))
          have paid := eligible.2.2.1
          calc
            n * E.expense (c.projects ∪ E.greedy fuel (remaining \ c.voters))
                ≤ n * (E.expense c.projects + E.expense (E.greedy fuel (remaining \ c.voters))) :=
                  Nat.mul_le_mul_left n union
            _ ≤ c.voters.card * E.budget + (remaining \ c.voters).card * E.budget := by
                  rw [Nat.mul_add]; exact Nat.add_le_add paid account
            _ = remaining.card * E.budget := by nlinarith [card]
        · intro S T beta sub coh
          by_cases hit : ∃ i ∈ S, i ∈ c.voters
          · obtain ⟨i, hi, hc⟩ := hit
            have maxed : beta ≤ c.level := E.select_maximal remaining ⟨S, T, beta⟩ ⟨sub, coh⟩
            exact ⟨i, hi, maxed.trans ((eligible.2.2.2 i hc).trans
              (E.utility_mono i Finset.subset_union_left))⟩
          · have sub' : S ⊆ remaining \ c.voters := by
              intro i hi
              exact Finset.mem_sdiff.mpr ⟨sub hi, fun hc => hit ⟨i, hi, hc⟩⟩
            obtain ⟨i, hi, good⟩ := fair S T beta sub' coh
            exact ⟨i, hi, good.trans (E.utility_mono i Finset.subset_union_right)⟩
      · have empty : remaining = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        subst remaining
        refine ⟨by simp [greedy], ?_⟩
        intro S T beta sub coh
        have empty : S = ∅ := Finset.subset_empty.mp sub
        simpa [empty] using coh.1

/-- Add affordable projects in public project order. This cannot remove already
obtained representation; it also includes zero-cost projects. -/
def fill (E : Election n m) : List (Fin m) → Projects m → Projects m
  | [], W => W
  | p :: rest, W =>
      E.fill rest (if E.expense (insert p W) ≤ E.budget then insert p W else W)

theorem fill_spec (todo : List (Fin m)) (W : Projects m) (feasible : E.Feasible W) :
    W ⊆ E.fill todo W ∧ E.Feasible (E.fill todo W) ∧
    ∀ p ∈ todo, p ∉ E.fill todo W → E.budget < E.expense (insert p (E.fill todo W)) := by
  induction todo generalizing W with
  | nil => exact ⟨Finset.Subset.refl _, feasible, by simp⟩
  | cons p rest ih =>
      by_cases fits : E.expense (insert p W) ≤ E.budget
      · have next := ih (insert p W) fits
        simp only [fill, if_pos fits]
        refine ⟨(Finset.subset_insert p W).trans next.1, next.2.1, ?_⟩
        intro q member absent
        rcases List.mem_cons.mp member with rfl | member
        · exact False.elim (absent (next.1 (Finset.mem_insert_self q W)))
        · exact next.2.2 q member absent
      · have next := ih W feasible
        simp only [fill, if_neg fits]
        refine ⟨next.1, next.2.1, ?_⟩
        intro q member absent
        rcases List.mem_cons.mp member with rfl | member
        · exact (Nat.lt_of_not_ge fits).trans_le
            (E.expense_mono (Finset.insert_subset_insert q next.1))
        · exact next.2.2 q member absent

/-- Approval ballots use the polynomial residual-budget construction. Arbitrary
integer scores use exact bundle search. The empty electorate is handled safely. -/
def allocationCore : Projects m :=
  if 0 < n ∧ E.IsApproval then E.residualAllocate else E.greedy n Finset.univ

def allocate : Projects m := E.fill (List.finRange m) E.allocationCore

theorem allocationCore_spec (population : 0 < n) :
    E.Feasible E.allocationCore ∧ E.FJR E.allocationCore := by
  by_cases approval : E.IsApproval
  · simpa [allocationCore, population, approval] using E.residualAllocate_spec approval population
  · simp only [allocationCore, approval, and_false, ↓reduceIte]
    have core := E.greedy_spec n Finset.univ (by simp)
    refine ⟨?_, ?_⟩
    · have bound := core.1
      simp only [Finset.card_univ, Fintype.card_fin] at bound
      unfold Feasible
      nlinarith
    · intro S T beta cohesive
      exact core.2 S T beta (Finset.subset_univ S) cohesive

theorem allocation_meets (population : 0 < n) : E.Meets E.allocate := by
  have core := E.allocationCore_spec population
  have filled := E.fill_spec (List.finRange m) E.allocationCore core.1
  refine ⟨filled.2.1, E.fjr_mono filled.1 core.2, ?_⟩
  intro p hp
  exact filled.2.2 p (by simp) hp

end Election

/-- Approval ballots are the zero/one specialization of the score domain. -/
def approvalElection {n m : ℕ} (budget : ℕ) (cost : Fin m → ℕ)
    (ballot : Fin n → Projects m) : Election n m :=
  ⟨budget, cost, fun i p => if p ∈ ballot i then 1 else 0⟩

theorem approval_utility {n m : ℕ} (budget : ℕ) (cost : Fin m → ℕ)
    (ballot : Fin n → Projects m) (i : Fin n) (W : Projects m) :
    (approvalElection budget cost ballot).utility i W = (W ∩ ballot i).card := by
  simp [Election.utility, approvalElection, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Approval EJR: a group unanimously approving an affordable bundle gets at
least that many approved winners for some member. No strategic claim is implied. -/
theorem allocation_ejr {n m : ℕ} (population : 0 < n) (budget : ℕ)
    (cost : Fin m → ℕ) (ballot : Fin n → Projects m) (S : Voters n) (T : Projects m)
    (nonempty : S.Nonempty)
    (affordable : n * (∑ p ∈ T, cost p) ≤ S.card * budget)
    (agree : ∀ i ∈ S, T ⊆ ballot i) :
    ∃ i ∈ S, T.card ≤ ((approvalElection budget cost ballot).allocate ∩ ballot i).card := by
  let E := approvalElection budget cost ballot
  have coh : E.Cohesive S T T.card := by
    refine ⟨nonempty, affordable, ?_⟩
    intro i hi
    change T.card ≤ (approvalElection budget cost ballot).utility i T
    rw [approval_utility, Finset.inter_eq_left.mpr (agree i hi)]
  obtain ⟨i, hi, good⟩ := (E.allocation_meets population).2.1 S T T.card coh
  exact ⟨i, hi, by simpa [E, approval_utility] using good⟩

end Dovetail.Institutions.ParticipatoryBudgeting
