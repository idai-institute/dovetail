import Dovetail.Privacy.DiningCryptographers

/-! Dining cryptographers on a ring, seen from a coalition whose members sit
next to each other. The honest parties then form an arc of `n + 1` neighbours.
Each honest party shares one coin with each neighbour; the first and last coins
of the arc are shared with the coalition. For uniform coins, the coalition's
observation has the same law for any two honest message vectors with the same
sum, for every arc length and every finite commutative group.

A single observer is the case in which the coalition holds no coins of its own.
A larger contiguous coalition also holds coins between its members; they are
independent of everything on the arc and are carried here as the private
component `Ω` of the observation. Coalitions that split the honest parties into
several arcs are outside this result: each arc then leaks its own sum. -/
noncomputable section
namespace Dovetail.Privacy.DiningCryptographers.Arc

/-- Coins along the arc: coin `j.castSucc` lies to the left of honest party `j`
and coin `j.succ` to its right. Coins `0` and `Fin.last` are held by the coalition. -/
abbrev Coins (n : ℕ) (G : Type) := Fin (n + 2) → G

section Protocol
variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Honest party `j` adds the coin on its right and subtracts the coin on its left. -/
def announce (m : Fin (n + 1) → G) (c : Coins n G) (j : Fin (n + 1)) : G :=
  m j + (c j.succ - c j.castSucc)

/-- Sum of the message differences of the honest parties strictly before coin `j`. -/
def partialSum (δ : Fin (n + 1) → G) (j : Fin (n + 2)) : G :=
  ∑ t : Fin (n + 1), if (t : ℕ) < (j : ℕ) then δ t else 0

/-- The partial sum before the first coin is zero. -/
theorem partialSum_zero (δ : Fin (n + 1) → G) : partialSum δ 0 = 0 := by
  show ∑ t : Fin (n + 1), (if (t : ℕ) < ((0 : Fin (n + 2)) : ℕ) then δ t else 0) = 0
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right (by simp)

/-- The partial sum before the last coin is the sum of all the honest parties' message
differences. -/
theorem partialSum_last (δ : Fin (n + 1) → G) :
    partialSum δ (Fin.last (n + 1)) = ∑ t, δ t := by
  show ∑ t : Fin (n + 1),
      (if (t : ℕ) < ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) then δ t else 0) = ∑ t, δ t
  refine Finset.sum_congr rfl ?_
  intro t _
  exact ite_eq_left (by rw [Fin.val_last]; exact t.isLt)

/-- The partial sum before the coin on an honest party's right is the partial sum before the coin
on its left plus that party's difference. -/
theorem partialSum_succ (δ : Fin (n + 1) → G) (j : Fin (n + 1)) :
    partialSum δ j.succ = partialSum δ j.castSucc + δ j := by
  have single : ∑ t : Fin (n + 1), (if t = j then δ t else 0) = δ j := by
    have only : ∑ t : Fin (n + 1), (if t = j then δ t else 0) = (if j = j then δ j else 0) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro t _ other
        exact ite_eq_right other
      · intro absent
        exact absurd (Finset.mem_univ j) absent
    rw [only]
    exact ite_eq_left rfl
  have pointwise : ∀ t ∈ (Finset.univ : Finset (Fin (n + 1))),
      (if (t : ℕ) < ((j.succ : Fin (n + 2)) : ℕ) then δ t else 0) =
        (if (t : ℕ) < ((j.castSucc : Fin (n + 2)) : ℕ) then δ t else 0) +
          (if t = j then δ t else 0) := by
    intro t _
    have hs : ((j.succ : Fin (n + 2)) : ℕ) = (j : ℕ) + 1 := Fin.val_succ j
    have hc : ((j.castSucc : Fin (n + 2)) : ℕ) = (j : ℕ) := rfl
    rw [hs, hc]
    by_cases before : (t : ℕ) < (j : ℕ)
    · have other : t ≠ j := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt before)
      rw [ite_eq_left (show (t : ℕ) < (j : ℕ) + 1 by omega), ite_eq_left before,
        ite_eq_right other, add_zero]
    · by_cases here : t = j
      · have val : (t : ℕ) = (j : ℕ) := congrArg Fin.val here
        rw [ite_eq_left (show (t : ℕ) < (j : ℕ) + 1 by omega), ite_eq_right before,
          ite_eq_left here, zero_add]
      · have after : ¬ (t : ℕ) < (j : ℕ) + 1 := by
          intro h
          apply here
          apply Fin.ext
          omega
        rw [ite_eq_right after, ite_eq_right before, ite_eq_right here, add_zero]
  show ∑ t : Fin (n + 1), (if (t : ℕ) < ((j.succ : Fin (n + 2)) : ℕ) then δ t else 0) =
    (∑ t : Fin (n + 1), if (t : ℕ) < ((j.castSucc : Fin (n + 2)) : ℕ) then δ t else 0) + δ j
  rw [Finset.sum_congr rfl pointwise, Finset.sum_add_distrib, single]

/-- With coins adjusted by the partial sums, the other message vector produces
the same announcements. -/
theorem announce_shift (m m' : Fin (n + 1) → G) (c : Coins n G) (j : Fin (n + 1)) :
    announce m' (c + partialSum (fun t => m t - m' t)) j = announce m c j := by
  show m' j + ((c + partialSum (fun t => m t - m' t)) j.succ -
      (c + partialSum (fun t => m t - m' t)) j.castSucc) = m j + (c j.succ - c j.castSucc)
  simp only [Pi.add_apply]
  rw [partialSum_succ]
  show m' j + (c j.succ + (partialSum (fun t => m t - m' t) j.castSucc + (m j - m' j)) -
      (c j.castSucc + partialSum (fun t => m t - m' t) j.castSucc)) =
    m j + (c j.succ - c j.castSucc)
  abel

/-- Along the arc, the differences between each honest party's right and left coins sum to the
last coin less the first. -/
theorem telescope (c : Coins n G) :
    ∑ j : Fin (n + 1), (c j.succ - c j.castSucc) = c (Fin.last (n + 1)) - c 0 := by
  have bySucc : ∑ i : Fin (n + 2), c i = c 0 + ∑ j : Fin (n + 1), c j.succ :=
    Fin.sum_univ_succ c
  have byCast : ∑ i : Fin (n + 2), c i =
      ∑ j : Fin (n + 1), c j.castSucc + c (Fin.last (n + 1)) := Fin.sum_univ_castSucc c
  have key : c 0 + ∑ j : Fin (n + 1), c j.succ =
      ∑ j : Fin (n + 1), c j.castSucc + c (Fin.last (n + 1)) := bySucc.symm.trans byCast
  have solved : ∑ j : Fin (n + 1), c j.succ =
      ∑ j : Fin (n + 1), c j.castSucc + c (Fin.last (n + 1)) - c 0 := eq_sub_of_add_eq' key
  rw [Finset.sum_sub_distrib, solved]
  abel

/-- The honest announcements sum to the honest messages plus the two boundary coins. -/
theorem announce_sum (m : Fin (n + 1) → G) (c : Coins n G) :
    ∑ j, announce m c j = ∑ j, m j + (c (Fin.last (n + 1)) - c 0) := by
  show ∑ j : Fin (n + 1), (m j + (c j.succ - c j.castSucc)) =
    ∑ j, m j + (c (Fin.last (n + 1)) - c 0)
  rw [Finset.sum_add_distrib, telescope]

end Protocol

section Observation
variable {n : ℕ} {G Ω : Type} [AddCommGroup G]

/-- Everything the coalition observes: its private data, every honest
announcement, and the two boundary coins. -/
abbrev View (n : ℕ) (G Ω : Type) := Ω × (Fin (n + 1) → G) × G × G

def view (m : Fin (n + 1) → G) (s : Ω × Coins n G) : View n G Ω :=
  (s.1, announce m s.2, s.2 0, s.2 (Fin.last (n + 1)))

/-- Adjusting the arc's coins is a bijection that leaves the private data alone. -/
def translate (d : Coins n G) : Ω × Coins n G ≃ Ω × Coins n G where
  toFun s := (s.1, s.2 + d)
  invFun s := (s.1, s.2 - d)
  left_inv s := by simp
  right_inv s := by simp

/-- For two message vectors of the honest parties with the same total, adjusting the arc's coins
by the partial sums of their differences turns the coalition's observation under one vector into
its observation under the other. -/
theorem view_shift (m m' : Fin (n + 1) → G) (total : ∑ t, m t = ∑ t, m' t)
    (s : Ω × Coins n G) :
    view m' (translate (partialSum (fun t => m t - m' t)) s) = view m s := by
  have balanced : ∑ t, (m t - m' t) = 0 := by
    rw [Finset.sum_sub_distrib, total, sub_self]
  have announcements :
      announce m' (s.2 + partialSum (fun t => m t - m' t)) = announce m s.2 :=
    funext (announce_shift m m' s.2)
  have endZero : partialSum (fun t => m t - m' t) (Fin.last (n + 1)) = 0 :=
    (partialSum_last (fun t => m t - m' t)).trans balanced
  have atStart : (s.2 + partialSum (fun t => m t - m' t)) 0 = s.2 0 := by
    show s.2 0 + partialSum (fun t => m t - m' t) 0 = s.2 0
    rw [partialSum_zero, add_zero]
  have atEnd : (s.2 + partialSum (fun t => m t - m' t)) (Fin.last (n + 1)) =
      s.2 (Fin.last (n + 1)) := by
    show s.2 (Fin.last (n + 1)) + partialSum (fun t => m t - m' t) (Fin.last (n + 1)) =
      s.2 (Fin.last (n + 1))
    rw [endZero, add_zero]
  show (s.1, announce m' (s.2 + partialSum (fun t => m t - m' t)),
      (s.2 + partialSum (fun t => m t - m' t)) 0,
      (s.2 + partialSum (fun t => m t - m' t)) (Fin.last (n + 1))) =
    (s.1, announce m s.2, s.2 0, s.2 (Fin.last (n + 1)))
  rw [announcements, atStart, atEnd]

/-- Tightness: one observation determines the sum of the honest messages. -/
theorem view_determines (m m' : Fin (n + 1) → G) (s s' : Ω × Coins n G)
    (same : view m s = view m' s') : ∑ t, m t = ∑ t, m' t := by
  have announcements : announce m s.2 = announce m' s'.2 :=
    congrArg (fun v : View n G Ω => v.2.1) same
  have atStart : s.2 0 = s'.2 0 := congrArg (fun v : View n G Ω => v.2.2.1) same
  have atEnd : s.2 (Fin.last (n + 1)) = s'.2 (Fin.last (n + 1)) :=
    congrArg (fun v : View n G Ω => v.2.2.2) same
  have mine := announce_sum m s.2
  have theirs := announce_sum m' s'.2
  rw [announcements, atStart, atEnd] at mine
  exact add_right_cancel (mine.symm.trans theirs)

end Observation

section Law
variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The law of the coalition's observation when the arc's coins and the
coalition's private data are uniform and independent. -/
def viewLaw (Ω : Type) [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (m : Fin (n + 1) → G) :
    PMF (View n G Ω) :=
  Sampling.law (view (Ω := Ω) m)

/-- Anonymity on a ring for every arc length: honest message vectors with the
same sum induce the same law on everything a contiguous coalition observes. -/
theorem anonymity (Ω : Type) [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (m m' : Fin (n + 1) → G) (total : ∑ t, m t = ∑ t, m' t) :
    viewLaw Ω m = viewLaw Ω m' := by
  have relabel : (view m : Ω × Coins n G → View n G Ω) =
      fun s => view m' (translate (partialSum (fun t => m t - m' t)) s) := by
    funext s
    exact (view_shift m m' total s).symm
  show Sampling.law (view m : Ω × Coins n G → View n G Ω) = Sampling.law (view m')
  rw [relabel]
  exact Sampling.law_comp_equiv _ (view m')

/-- Anonymity in the library's privacy vocabulary. -/
theorem perfect_privacy (Ω : Type) [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] :
    Properties.PerfectPrivacy (fun m : Fin (n + 1) → G => viewLaw Ω m)
      (fun m m' => ∑ t, m t = ∑ t, m' t) :=
  fun m m' total => anonymity Ω m m' total

end Law
end Dovetail.Privacy.DiningCryptographers.Arc
