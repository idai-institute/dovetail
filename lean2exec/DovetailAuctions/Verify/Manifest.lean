/-! # Comparing file lists with their digests (proved)

The pure core of `verify-artifacts`. An `Entry` is a file path with its SHA-256
digest (64 lowercase hexadecimal characters). `check expected actual` returns every
problem: an invalid digest, a path listed twice, a missing file, an extra file, or
a different digest.

Proved below, using only Lean core (no Mathlib):
- `check_sound`: if `check` finds no problem, both lists contain exactly the same
  entries, no path appears twice in either, and every digest is well-formed;
  - `accepted_same_paths`, `accepted_digest`: the same set of paths, and every
    file has its expected digest.
- `check_complete`: two lists with the same entries, no repeated path and valid
  digests are always accepted, in any order.

The proofs are about this comparison only. That the digests really are the
SHA-256 of the files, and that the expected list is authentic, come from
`sha256sum` and from the release signature, which are outside these proofs. -/

namespace DovetailAuctions.Verify

structure Entry where
  path : String
  digest : String
  deriving DecidableEq, Repr, Inhabited

inductive Side where
  | expected
  | actual
  deriving DecidableEq, Repr

inductive Problem where
  | invalidDigest (side : Side) (path digest : String)
  | duplicate (side : Side) (path : String)
  | missing (path : String)
  | extra (path : String)
  | differs (path expected actual : String)
  deriving DecidableEq, Repr

def isHexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A SHA-256 digest as `sha256sum` prints it. -/
def validDigest (d : String) : Bool := d.toList.length == 64 && d.toList.all isHexDigit

def sortByPath (l : List Entry) : List Entry :=
  l.mergeSort fun a b => decide (a.path ≤ b.path)

/-- In a list sorted by path, adjacent paths that are not strictly increasing are
repeated paths. -/
def duplicates (side : Side) : List Entry → List Problem
  | a :: b :: rest =>
    (if a.path < b.path then [] else [.duplicate side b.path]) ++ duplicates side (b :: rest)
  | _ => []

def invalidDigests (side : Side) (l : List Entry) : List Problem :=
  l.filterMap fun e => if validDigest e.digest then none else some (.invalidDigest side e.path e.digest)

/-- Walks two lists sorted by path side by side. -/
def compareSorted : List Entry → List Entry → List Problem
  | [], [] => []
  | e :: es, [] => .missing e.path :: compareSorted es []
  | [], a :: as => .extra a.path :: compareSorted [] as
  | e :: es, a :: as =>
    if e.path = a.path then
      (if e.digest = a.digest then [] else [.differs e.path e.digest a.digest]) ++ compareSorted es as
    else if e.path < a.path then .missing e.path :: compareSorted es (a :: as)
    else .extra a.path :: compareSorted (e :: es) as
termination_by e a => e.length + a.length

/-- Every problem found when comparing the expected list with the actual one. -/
def check (expected actual : List Entry) : List Problem :=
  let e := sortByPath expected
  let a := sortByPath actual
  invalidDigests .expected e ++ invalidDigests .actual a ++
    duplicates .expected e ++ duplicates .actual a ++ compareSorted e a

def accepts (expected actual : List Entry) : Bool := (check expected actual).isEmpty

/-! ## Soundness -/

theorem eq_of_compareSorted_nil : ∀ {e a : List Entry}, compareSorted e a = [] → e = a
  | [], [], _ => rfl
  | _ :: _, [], h => by rw [compareSorted] at h; exact nomatch h
  | [], _ :: _, h => by rw [compareSorted] at h; exact nomatch h
  | x :: xs, y :: ys, h => by
    rw [compareSorted] at h
    by_cases hp : x.path = y.path
    · by_cases hd : x.digest = y.digest
      · simp only [hp, hd, ↓reduceIte, List.nil_append] at h
        have := eq_of_compareSorted_nil h
        cases x; cases y; simp_all
      · simp [hp, hd] at h
    · by_cases hl : x.path < y.path
      · simp [hp, hl] at h
      · simp [hp, hl] at h

theorem pairwise_of_duplicates_nil {side : Side} :
    ∀ (l : List Entry), duplicates side l = [] → l.Pairwise (fun x y => x.path < y.path)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [duplicates, List.append_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hab : a.path < b.path := by
      by_cases hlt : a.path < b.path
      · exact hlt
      · simp [hlt] at h1
    have ih := pairwise_of_duplicates_nil (b :: rest) h2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hab
    · exact String.lt_trans hab (List.rel_of_pairwise_cons ih hz)

theorem valid_of_invalidDigests_nil {side : Side} {l : List Entry}
    (h : invalidDigests side l = []) : ∀ x ∈ l, validDigest x.digest = true := by
  intro x hx
  have := List.filterMap_eq_nil_iff.1 h x hx
  by_cases hv : validDigest x.digest = true
  · exact hv
  · simp [hv] at this

theorem nodup_of_pairwise {l : List Entry} (h : l.Pairwise (fun x y => x.path < y.path)) :
    (l.map Entry.path).Nodup :=
  List.pairwise_map.2 (h.imp fun hlt => String.ne_of_lt hlt)

theorem sortByPath_perm (l : List Entry) : (sortByPath l).Perm l := List.mergeSort_perm _ _

/-- If `check` finds no problem: the two lists hold exactly the same entries, no
path is listed twice in either, and every digest is well-formed. -/
theorem check_sound {expected actual : List Entry} (h : check expected actual = []) :
    (∀ x, x ∈ expected ↔ x ∈ actual) ∧
    (expected.map Entry.path).Nodup ∧ (actual.map Entry.path).Nodup ∧
    (∀ x ∈ expected, validDigest x.digest = true) := by
  simp only [check, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨hve, _⟩, hde⟩, hda⟩, hc⟩ := h
  have heq := eq_of_compareSorted_nil hc
  refine ⟨fun x => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [← (sortByPath_perm expected).mem_iff, ← (sortByPath_perm actual).mem_iff, heq]
  · exact ((sortByPath_perm expected).map Entry.path).nodup_iff.1
      (nodup_of_pairwise (pairwise_of_duplicates_nil _ hde))
  · exact ((sortByPath_perm actual).map Entry.path).nodup_iff.1
      (nodup_of_pairwise (pairwise_of_duplicates_nil _ hda))
  · exact valid_of_invalidDigests_nil hve x ((sortByPath_perm expected).mem_iff.2 hx)

theorem check_nil_of_accepts {expected actual : List Entry} (h : accepts expected actual = true) :
    check expected actual = [] := by
  simpa [accepts] using h

/-- Accepted: every expected file is present and every present file is expected. -/
theorem accepted_same_paths {expected actual : List Entry} (h : accepts expected actual = true) :
    ∀ p, p ∈ expected.map Entry.path ↔ p ∈ actual.map Entry.path := by
  have hs := (check_sound (check_nil_of_accepts h)).1
  intro p
  simp only [List.mem_map]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, (hs x).1 hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, (hs x).2 hx, hp⟩⟩

theorem eq_of_path_eq : ∀ {l : List Entry}, (l.map Entry.path).Nodup →
    ∀ {x y : Entry}, x ∈ l → y ∈ l → x.path = y.path → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | z :: l, hn, x, y, hx, hy, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with hxz | hxl
    · rcases List.mem_cons.1 hy with hyz | hyl
      · rw [hxz, hyz]
      · subst hxz; exact absurd (List.mem_map.2 ⟨y, hyl, hp.symm⟩) hn.1
    · rcases List.mem_cons.1 hy with hyz | hyl
      · subst hyz; exact absurd (List.mem_map.2 ⟨x, hxl, hp⟩) hn.1
      · exact eq_of_path_eq hn.2 hxl hyl hp

/-- Accepted: every present file has exactly the digest expected for its path. -/
theorem accepted_digest {expected actual : List Entry} (h : accepts expected actual = true) :
    ∀ x ∈ actual, ∀ y ∈ expected, x.path = y.path → x.digest = y.digest := by
  obtain ⟨hs, hn, _, _⟩ := check_sound (check_nil_of_accepts h)
  intro x hx y hy hp
  rw [eq_of_path_eq hn ((hs x).2 hx) hy hp]

/-! ## Completeness -/

theorem string_lt_of_le_of_ne {a b : String} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases hba : b ≤ a
  · exact absurd (String.le_antisymm h hba) hne
  · exact String.not_le.1 hba

theorem pairwise_lt_of_sorted {l : List Entry}
    (hs : l.Pairwise (fun a b => decide (a.path ≤ b.path) = true)) (hn : (l.map Entry.path).Nodup) :
    l.Pairwise (fun x y => x.path < y.path) := by
  have hn' : l.Pairwise (fun x y => x.path ≠ y.path) := List.pairwise_map.1 hn
  exact (hs.and hn').imp fun ⟨hle, hne⟩ => string_lt_of_le_of_ne (of_decide_eq_true hle) hne

theorem sortByPath_sorted (l : List Entry) :
    (sortByPath l).Pairwise (fun a b => decide (a.path ≤ b.path) = true) := by
  unfold sortByPath
  exact List.pairwise_mergeSort (le := fun a b : Entry => decide (a.path ≤ b.path))
    (fun a b c hab hbc => decide_eq_true (String.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by cases String.le_total a.path b.path <;> simp_all)
    l

/-- Two lists strictly sorted by path with the same entries are equal. -/
theorem eq_of_strictly_sorted : ∀ {l₁ l₂ : List Entry},
    l₁.Pairwise (fun x y => x.path < y.path) → l₂.Pairwise (fun x y => x.path < y.path) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | x :: _, [], _, _, hm => nomatch (hm x).1 (List.mem_cons_self ..)
  | [], y :: _, _, _, hm => nomatch (hm y).2 (List.mem_cons_self ..)
  | x :: xs, y :: ys, h₁, h₂, hm => by
    have hxy : x = y := by
      rcases List.mem_cons.1 ((hm x).1 (List.mem_cons_self ..)) with h | hx
      · exact h
      rcases List.mem_cons.1 ((hm y).2 (List.mem_cons_self ..)) with h | hy
      · exact h.symm
      exact absurd (List.rel_of_pairwise_cons h₂ hx) (String.lt_asymm (List.rel_of_pairwise_cons h₁ hy))
    subst hxy
    have hrest : ∀ z, z ∈ xs ↔ z ∈ ys := by
      intro z
      constructor
      · intro hz
        rcases List.mem_cons.1 ((hm z).1 (List.mem_cons_of_mem _ hz)) with rfl | hz'
        · exact absurd (List.rel_of_pairwise_cons h₁ hz) (String.lt_irrefl _)
        · exact hz'
      · intro hz
        rcases List.mem_cons.1 ((hm z).2 (List.mem_cons_of_mem _ hz)) with rfl | hz'
        · exact absurd (List.rel_of_pairwise_cons h₂ hz) (String.lt_irrefl _)
        · exact hz'
    rw [eq_of_strictly_sorted (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂) hrest]

theorem compareSorted_self : ∀ (l : List Entry), compareSorted l l = []
  | [] => by rw [compareSorted]
  | x :: xs => by
    rw [compareSorted]
    simp [compareSorted_self xs]

theorem duplicates_nil_of_pairwise {side : Side} :
    ∀ {l : List Entry}, l.Pairwise (fun x y => x.path < y.path) → duplicates side l = []
  | [], _ => by simp [duplicates]
  | [_], _ => by simp [duplicates]
  | a :: b :: rest, h => by
    rw [duplicates]
    simp [List.rel_of_pairwise_cons h (List.mem_cons_self ..),
      duplicates_nil_of_pairwise (side := side) (List.Pairwise.of_cons h)]

theorem invalidDigests_nil {side : Side} {l : List Entry}
    (h : ∀ x ∈ l, validDigest x.digest = true) : invalidDigests side l = [] :=
  List.filterMap_eq_nil_iff.2 fun x hx => by simp [h x hx]

/-- Two lists with the same entries (in any order), no repeated path and valid
digests are always accepted. -/
theorem check_complete {expected actual : List Entry} (hperm : expected.Perm actual)
    (hn : (expected.map Entry.path).Nodup) (hv : ∀ x ∈ expected, validDigest x.digest = true) :
    check expected actual = [] := by
  have hna : (actual.map Entry.path).Nodup := (hperm.map Entry.path).nodup_iff.1 hn
  have he := pairwise_lt_of_sorted (sortByPath_sorted expected)
    (((sortByPath_perm expected).map Entry.path).nodup_iff.2 hn)
  have ha := pairwise_lt_of_sorted (sortByPath_sorted actual)
    (((sortByPath_perm actual).map Entry.path).nodup_iff.2 hna)
  have heq : sortByPath expected = sortByPath actual :=
    eq_of_strictly_sorted he ha fun x => by
      rw [(sortByPath_perm expected).mem_iff, (sortByPath_perm actual).mem_iff, hperm.mem_iff]
  have hva : ∀ x ∈ sortByPath actual, validDigest x.digest = true := by
    rw [← heq]; exact fun x hx => hv x ((sortByPath_perm expected).mem_iff.1 hx)
  -- keep: rewriting with `heq` first turns both sides into `sortByPath actual`
  simp only [check, heq, invalidDigests_nil hva, duplicates_nil_of_pairwise ha, compareSorted_self,
    List.append_nil]

end DovetailAuctions.Verify
