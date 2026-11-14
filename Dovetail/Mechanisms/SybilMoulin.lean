import Dovetail.Properties.Sybil
import Mathlib.Algebra.Order.Group.Int

/-!
# Count-indexed cost-sharing tables and checkable false-name certificates

The family searched by `experiments/sybil-autoresearch`. One excludable good
costs `C`. A table gives the per-identity share when `s` identities are served
(`table[s-1]`, constant tail). Starting from every identity, the mechanism
repeatedly drops identities bidding below the current share and serves the
survivors at that share. It never sees ownership.

Checking false-name-proofness by brute force over all bids is too expensive for
the kernel. `Moulin.Equiv` records the exact reason it is unnecessary: a bid
enters only through comparisons with table entries, so threshold-equivalent bid
lists produce identical outcomes (`run_congr`). `check_sound` therefore turns a
check over a covering list of representative bids, and *every* true value up to
`G`, into `FalseNameProofWithin` for all bids up to `G`.
-/

namespace Dovetail.Sybil.Moulin

/-- Per-identity share with `s` served identities (`0` for an empty table). -/
def shareAt (table : List ℕ) (s : ℕ) : ℕ := table.getD (min s table.length - 1) 0

/-- One elimination round on the state (running price floor, survivor count).
Survivors are always exactly the bids at or above the floor, because a bid
dropped earlier is below some earlier price and the floor only increases. Two
numbers of state keep kernel evaluation small. -/
def stepState (table bids : List ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  (max st.1 (shareAt table st.2), bids.countP fun b => max st.1 (shareAt table st.2) ≤ b)

/-- State after `|bids| + 1` rounds, starting with every identity (floor `0`). -/
def finalState (table bids : List ℕ) : ℕ × ℕ :=
  (stepState table bids)^[bids.length + 1] (0, bids.length)

def outcomes (table bids : List ℕ) : List (Bool × ℕ) :=
  bids.map fun b => if (finalState table bids).1 ≤ b
    then (true, shareAt table (finalState table bids).2) else (false, 0)

def mechanism (table : List ℕ) : IdentityMechanism ℕ (Bool × ℕ) where
  run := outcomes table
  length_run bids := by simp [outcomes]

/-- Value `v` if any alias is served; payments are shares; extra identities cost `c`. -/
def env (c : ℤ) : Environment ℕ ℕ (Bool × ℕ) ℤ where
  truth := id
  value v outs := if outs.any (·.1) then (v : ℤ) else 0
  payment o := (o.2 : ℤ)
  extraCost := c

/-! ### Threshold equivalence -/

/-- Bids `b` and `b'` pass exactly the same table thresholds (and `0`). -/
def Equiv (table : List ℕ) (b b' : ℕ) : Prop := ∀ t ∈ 0 :: table, (t ≤ b ↔ t ≤ b')

theorem Equiv.refl (table : List ℕ) (b : ℕ) : Equiv table b b := fun _ _ => Iff.rfl

theorem shareAt_mem (table : List ℕ) (s : ℕ) : shareAt table s ∈ 0 :: table := by
  unfold shareAt
  rw [List.getD_eq_getElem?_getD]
  cases h : table[min s table.length - 1]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact List.mem_cons_of_mem _ (List.mem_of_getElem? h)

theorem max_mem (table : List ℕ) {m : ℕ} (hm : m ∈ 0 :: table) (s : ℕ) :
    max m (shareAt table s) ∈ 0 :: table := by
  rcases le_total m (shareAt table s) with h | h
  · rw [max_eq_right h]; exact shareAt_mem table s
  · rw [max_eq_left h]; exact hm

theorem countP_congr (table : List ℕ) {t : ℕ} (ht : t ∈ 0 :: table) {bids bids' : List ℕ}
    (h : List.Forall₂ (Equiv table) bids bids') :
    bids.countP (fun b => t ≤ b) = bids'.countP (fun b => t ≤ b) := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    simp only [List.countP_cons, ih, decide_eq_decide.2 (e t ht)]

theorem iterate_congr (table : List ℕ) {bids bids' : List ℕ}
    (h : List.Forall₂ (Equiv table) bids bids') (n : ℕ) :
    (stepState table bids)^[n] (0, bids.length) = (stepState table bids')^[n] (0, bids'.length) ∧
      ((stepState table bids)^[n] (0, bids.length)).1 ∈ 0 :: table := by
  induction n with
  | zero => exact ⟨by simp [h.length_eq], by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    refine ⟨?_, max_mem table ih.2 _⟩
    simp only [stepState, countP_congr table (max_mem table ih.2 _) h]

theorem map_congr (table : List ℕ) {t p : ℕ} (ht : t ∈ 0 :: table) {bids bids' : List ℕ}
    (h : List.Forall₂ (Equiv table) bids bids') :
    bids.map (fun b => if t ≤ b then (true, p) else (false, 0)) =
      bids'.map (fun b => if t ≤ b then (true, p) else (false, 0)) := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [List.map_cons, ih, propext (e t ht)]

theorem run_congr (table : List ℕ) {bids bids' : List ℕ}
    (h : List.Forall₂ (Equiv table) bids bids') :
    outcomes table bids = outcomes table bids' := by
  have st := iterate_congr table h (bids.length + 1)
  have fin : finalState table bids = finalState table bids' := by
    simpa [finalState, h.length_eq] using st.1
  have mem : (finalState table bids).1 ∈ 0 :: table := st.2
  unfold outcomes
  rw [← fin]
  exact map_congr table mem h

/-! ### Enumerating bounded lists -/

/-- All lists of length at most `n` with entries from `alphabet`. -/
def lists (alphabet : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap fun a => (lists alphabet n).map (a :: ·)

theorem mem_lists (alphabet : List ℕ) :
    ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → (∀ x ∈ l, x ∈ alphabet) → l ∈ lists alphabet n
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    simp [lists, this]
  | n + 1, [], _, _ => by simp [lists]
  | n + 1, a :: l, hl, hx => by
    simp only [lists, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨a, hx a (by simp), l,
      mem_lists alphabet n l (by simpa using hl) (fun x hx' => hx x (by simp [hx'])), rfl⟩

/-- `reps` covers every bid `b ≤ G` up to threshold equivalence. -/
def Covers (table reps : List ℕ) (G : ℕ) : Prop :=
  ∀ b ≤ G, ∃ r ∈ reps, Equiv table b r

theorem represent (table reps : List ℕ) (G : ℕ) (cover : Covers table reps G) :
    ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → (∀ x ∈ l, x ≤ G) →
      ∃ l' ∈ lists reps n, List.Forall₂ (Equiv table) l l'
  | n, [], _, _ => ⟨[], mem_lists reps n [] (by simp) (by simp), .nil⟩
  | 0, _ :: _, hl, _ => absurd hl (by simp)
  | n + 1, a :: l, hl, hx => by
    obtain ⟨r, hr, e⟩ := cover a (hx a (by simp))
    obtain ⟨l', hl', f⟩ := represent table reps G cover n l (by simpa using hl)
      (fun x h => hx x (by simp [h]))
    refine ⟨r :: l', ?_, .cons e f⟩
    simp only [lists, List.mem_cons, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨r, hr, l', hl', rfl⟩

/-- Bool-valued `Covers`, so `decide` can establish it. -/
def coversB (table reps : List ℕ) (G : ℕ) : Bool :=
  (List.range (G + 1)).all fun b => reps.any fun r =>
    (0 :: table).all fun t => decide (t ≤ b) == decide (t ≤ r)

theorem covers_of_coversB {table reps : List ℕ} {G : ℕ} (h : coversB table reps G = true) :
    Covers table reps G := by
  intro b hb
  simp only [coversB, List.all_eq_true, List.mem_range, List.any_eq_true] at h
  obtain ⟨r, hr, e⟩ := h b (by omega)
  refine ⟨r, hr, fun t ht => ?_⟩
  have := e t ht
  simp only [beq_iff_eq, decide_eq_decide] at this
  exact this

/-! ### The checked certificate -/

/-- For one true value `v` and one list of other identities: every
representative list of at most `K` aliases. Certificates check each
`(v, others)` pair in its own declaration so kernel memory stays bounded. -/
def checkOne (table reps : List ℕ) (c : ℤ) (v : ℕ) (others : List ℕ) (K : ℕ) : Bool :=
  (lists reps K).all fun as => decide
    (aliasUtility (mechanism table) (env c) v as others ≤
      truthfulUtility (mechanism table) (env c) v others)

theorem aliasUtility_congr (table : List ℕ) (c : ℤ) (v : ℕ) {as as' others others' : List ℕ}
    (ha : List.Forall₂ (Equiv table) as as') (ho : List.Forall₂ (Equiv table) others others') :
    aliasUtility (mechanism table) (env c) v as others =
      aliasUtility (mechanism table) (env c) v as' others' := by
  have run := run_congr table (List.rel_append ha ho)
  have len := ha.length_eq
  simp only [aliasUtility, mechanism, run, len]

/-- **Soundness.** A passing check with a covering representative list proves
bounded false-name-proofness for all integer values and bids in `0..G`. -/
theorem check_sound {table reps : List ℕ} {c : ℤ} {G M K : ℕ}
    (cover : coversB table reps G = true)
    (h : ∀ v, v ≤ G → ∀ o ∈ lists reps M, checkOne table reps c v o K = true) :
    FalseNameProofWithin (mechanism table) (env c) (· ≤ G) (· ≤ G)
      (fun others => others.length ≤ M ∧ ∀ x ∈ others, x ≤ G) K := by
  intro v others as hv ⟨hlen, hbound⟩ has hallowed
  have cov := covers_of_coversB cover
  obtain ⟨o', ho', fo⟩ := represent table reps G cov M others hlen hbound
  obtain ⟨a', ha', fa⟩ := represent table reps G cov K as has hallowed
  have hv' := h v hv o' ho'
  simp only [checkOne, List.all_eq_true, decide_eq_true_eq] at hv'
  have := hv' a' ha'
  rw [aliasUtility_congr table c v fa fo]
  unfold truthfulUtility at this ⊢
  have truth : (env c).truth v = v := rfl
  rw [truth, aliasUtility_congr table c v (.cons (Equiv.refl table v) .nil) fo]
  exact this

/-- Assemble a universally quantified certificate from separately checked chunks. -/
theorem forall_mem_of_chunks {α : Type} {p : α → Prop} {L : List α} (chunks : List (List α))
    (split : L = chunks.flatten) (each : ∀ c ∈ chunks, ∀ x ∈ c, p x) : ∀ x ∈ L, p x := by
  intro x hx
  rw [split, List.mem_flatten] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  exact each c hc x hxc

/-! ### Budget: no deficit -/

/-- Whenever the good is produced, payments cover `C`; unserved identities pay nothing. -/
def NoDeficit (table : List ℕ) (C : ℕ) (Bids : List ℕ → Prop) : Prop :=
  ∀ bids, Bids bids →
    (∀ o ∈ outcomes table bids, o.1 = false → o.2 = 0) ∧
    ((outcomes table bids).any (·.1) = true → C ≤ ((outcomes table bids).map (·.2)).sum)

def budgetOne (table : List ℕ) (C : ℕ) (bids : List ℕ) : Bool :=
  ((outcomes table bids).all fun o => o.1 || o.2 == 0) &&
    (!(outcomes table bids).any (·.1) || decide (C ≤ ((outcomes table bids).map (·.2)).sum))

theorem budget_sound {table reps : List ℕ} {C G N : ℕ}
    (cover : coversB table reps G = true)
    (h : ∀ bids ∈ lists reps N, budgetOne table C bids = true) :
    NoDeficit table C (fun bids => bids.length ≤ N ∧ ∀ x ∈ bids, x ≤ G) := by
  intro bids ⟨hlen, hbound⟩
  obtain ⟨b', hb', f⟩ := represent table reps G (covers_of_coversB cover) N bids hlen hbound
  rw [run_congr table f]
  have hb := h b' hb'
  simp only [budgetOne, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at hb
  refine ⟨fun o ho hf => ?_, fun hany => ?_⟩
  · rcases hb.1 o ho with h1 | h1
    · simp [hf] at h1
    · exact h1
  · rcases hb.2 with h2 | h2
    · simp [hany] at h2
    · exact h2

end Dovetail.Sybil.Moulin
