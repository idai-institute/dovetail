import Dovetail.Privacy.PrivateSelection.ExactSampler

/-! Private empirical selection: choose a classifier, pattern or policy by its
number of satisfied records. Neighboring databases differ by replacement of one
record. The family of candidates is public; the entire record can be sensitive.
-/
namespace Dovetail.Privacy.PrivateSelection
open scoped BigOperators ENNReal
variable {N k : ℕ} {Record : Type}
abbrev Database (N : ℕ) (Record : Type) := Fin N → Record
abbrev Query (Record : Type) (k : ℕ) := Fin k → Record → Bool

def adjacent (x y : Database N Record) : Prop := ∃ i value, y = Function.update x i value

theorem adjacent_symmetric (x y : Database N Record) (near : adjacent x y) : adjacent y x := by
  obtain ⟨i, value, rfl⟩ := near
  exact ⟨i, x i, by simp⟩

def score (query : Query Record k) (input : Database N Record) (o : Fin k) : ℕ :=
  ∑ i, if query o (input i) then 1 else 0

theorem score_bounded (query : Query Record k) (input : Database N Record) (o : Fin k) :
    score query input o ≤ N := by
  calc
    score query input o ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _ = N := by simp

theorem score_change (query : Query Record k) (input : Database N Record) (i : Fin N) (value : Record) (o : Fin k) :
    score query input o ≤ score query (Function.update input i value) o + 1 := by
  have left := Finset.sum_erase_add Finset.univ (fun j => if query o (input j) then 1 else 0) (Finset.mem_univ i)
  have right := Finset.sum_erase_add Finset.univ
    (fun j => if query o (Function.update input i value j) then 1 else 0) (Finset.mem_univ i)
  have same : (∑ j ∈ Finset.univ.erase i, if query o (Function.update input i value j) then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if query o (input j) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [same] at right
  try dsimp only at left right
  unfold score
  have small : (if query o (input i) then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  omega

theorem sensitivity (query : Query Record k) :
    Sensitive (adjacent (N := N)) (fun input o => (score query input o : ℝ)) 1 := by
  intro x y near o
  obtain ⟨i, value, hy⟩ := near
  have forward : score query x o ≤ score query y o + 1 := hy ▸ score_change query x i value o
  have backward : score query y o ≤ score query x o + 1 := by
    have h := score_change query y i (x i) o
    simpa [hy] using h
  have hf : (score query x o : ℝ) ≤ (score query y o : ℝ) + 1 := by exact_mod_cast forward
  have hb : (score query y o : ℝ) ≤ (score query x o : ℝ) + 1 := by exact_mod_cast backward
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [NeZero k]
noncomputable def answer (base : ℕ) (positive : 0 < base) (query : Query Record k) (input : Database N Record) : PMF (Fin k) :=
  sampled (fun o => base ^ score query input o) (fun _ => pow_pos positive _)

theorem answer_privacy (base : ℕ) (positive : 0 < base) (query : Query Record k) :
    Properties.DifferentialPrivacy (2 * Real.log base) 0 (adjacent (N := N)) (answer base positive query) := by
  have h := differential_privacy (adjacent (N := N)) (fun input o => (score query input o : ℝ))
    (Real.log base) 1 (Real.log_nonneg (by exact_mod_cast positive)) (by norm_num) (sensitivity query)
  have same : answer (N := N) base positive query = release (fun input o => (score query input o : ℝ)) (Real.log base) :=
    funext (fun input => integer_exponential (score query) base positive input)
  rw [same]
  simpa only [mul_one] using h

theorem answer_accuracy (base : ℕ) (positive : 0 < base) (query : Query Record k)
    (input : Database N Record) (reference : Fin k) (gap : ℝ) :
    (answer base positive query input).toOuterMeasure
      {o | (score query input o : ℝ) ≤ score query input reference - gap} ≤
    (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Real.log base * gap)) := by
  have h := accuracy (fun input o => (score query input o : ℝ)) (Real.log base)
    (Real.log_nonneg (by exact_mod_cast positive)) input reference gap
  simpa only [← integer_exponential (score query) base positive, answer, Fintype.card_fin] using h
end Dovetail.Privacy.PrivateSelection
