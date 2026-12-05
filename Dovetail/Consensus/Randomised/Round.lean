import Dovetail.Prelude
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! One round of Ben-Or's Byzantine agreement with a common coin.

There are `n` processes, and every process sends a message to every process: a
bit or nothing. A table records who sent what to whom. A set of processes, the
followers, send the same message to all; nothing is assumed of the others, who
may send different bits to different receivers or stay silent. All but at most
`f` processes are followers, and `n` is more than three times `f`.

A round has two tables. In the first each follower reports its current bit. A
receiver that counts reports of one bit from more than `(n + f) / 2` processes
proposes that bit, and otherwise proposes nothing. In the second table each
follower sends its proposal. A receiver that counts at least `f + 1` proposals
for a bit adopts it, and otherwise adopts the coin; one that counts proposals
for a bit from more than `(n + f) / 2` processes decides it.

What a receiver counts for a bit is the number of followers sending that bit
plus at most the number of other processes. Everything follows from that.

* No two receivers propose different bits.
* If all followers hold the same bit, every receiver decides it and adopts it.
* If any receiver decides a bit, every receiver adopts it, whatever the coin.
  So no two receivers decide different bits.
* Some value of the coin makes every receiver adopt the same bit. If no
  follower proposed, every value of the coin does.

These are the thresholds of Ben-Or's protocol for Byzantine faults, with one
coin for all in place of a coin for each. That more than three times `f`
processes suffice is for rounds in which every message sent is received. -/
namespace Dovetail.Consensus.Randomised

/-- Who sent what to whom: `table i j` is the message from `i` to `j`. -/
abbrev Table (n : ℕ) := Fin n → Fin n → Option Bool

section Round
variable {n : ℕ}

/-- How many processes sent receiver `j` the bit `v`. -/
def count (table : Table n) (j : Fin n) (v : Bool) : ℕ :=
  (Finset.univ.filter (fun i => table i j = some v)).card

/-- The bit that more than `(n + f) / 2` processes sent to `j`, if there is one. -/
def majority (f : ℕ) (table : Table n) (j : Fin n) : Option Bool :=
  if n + f < 2 * count table j true then some true
  else if n + f < 2 * count table j false then some false else none

/-- The bit `j` holds after the round: one that at least `f + 1` processes
proposed to it, and otherwise the coin. -/
def adopt (f : ℕ) (table : Table n) (j : Fin n) (coin : Bool) : Bool :=
  if f < count table j true then true else if f < count table j false then false else coin

/-- What a receiver counts for the two bits together is at most the number of processes. -/
theorem counts_le (table : Table n) (j : Fin n) :
    count table j true + count table j false ≤ n := by
  have total := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun i => table i j = some true))
    (Finset.univ.filter (fun i => table i j = some false))
  have whole : ((Finset.univ.filter (fun i => table i j = some true)) ∪
      (Finset.univ.filter (fun i => table i j = some false))).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at whole
  have apart : ((Finset.univ.filter (fun i => table i j = some true)) ∩
      (Finset.univ.filter (fun i => table i j = some false))).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (fun i both => ?_))
    have isTrue := (Finset.mem_filter.mp (Finset.mem_inter.mp both).1).2
    have isFalse := (Finset.mem_filter.mp (Finset.mem_inter.mp both).2).2
    rw [isTrue] at isFalse
    exact absurd (Option.some.inj isFalse) (by decide)
  show (Finset.univ.filter (fun i => table i j = some true)).card +
    (Finset.univ.filter (fun i => table i j = some false)).card ≤ n
  omega

/-- A receiver that counts the bit true from more than `(n + f) / 2` processes proposes true. -/
theorem majority_true (f : ℕ) (table : Table n) (j : Fin n)
    (big : n + f < 2 * count table j true) : majority f table j = some true :=
  ite_eq_left big

/-- A receiver that counts the bit false from more than `(n + f) / 2` processes proposes false. -/
theorem majority_false (f : ℕ) (table : Table n) (j : Fin n)
    (big : n + f < 2 * count table j false) : majority f table j = some false := by
  have bound := counts_le table j
  have small : ¬ n + f < 2 * count table j true := by omega
  have outer : majority f table j =
      (if n + f < 2 * count table j false then some false else none) := ite_eq_right small
  have inner : (if n + f < 2 * count table j false then some false else none) = some false :=
    ite_eq_left big
  exact outer.trans inner

/-- A receiver that counts either bit from more than `(n + f) / 2` processes proposes that bit. -/
theorem majority_of (f : ℕ) (table : Table n) (j : Fin n) (v : Bool)
    (big : n + f < 2 * count table j v) : majority f table j = some v := by
  cases v
  · exact majority_false f table j big
  · exact majority_true f table j big

/-- A receiver proposes a bit only if it counts that bit from more than `(n + f) / 2` processes. -/
theorem majority_some (f : ℕ) (table : Table n) (j : Fin n) (v : Bool)
    (chosen : majority f table j = some v) : n + f < 2 * count table j v := by
  by_cases upper : n + f < 2 * count table j true
  · have value : majority f table j = some true := ite_eq_left upper
    rw [value] at chosen
    have same : true = v := Option.some.inj chosen
    subst same
    exact upper
  · have outer : majority f table j =
        (if n + f < 2 * count table j false then some false else none) := ite_eq_right upper
    by_cases lower : n + f < 2 * count table j false
    · have inner : (if n + f < 2 * count table j false then some false else none) =
          some false := ite_eq_left lower
      rw [outer, inner] at chosen
      have same : false = v := Option.some.inj chosen
      subst same
      exact lower
    · have inner : (if n + f < 2 * count table j false then some false else none) =
          (none : Option Bool) := ite_eq_right lower
      rw [outer, inner] at chosen
      cases chosen

/-- A receiver that counts more than `f` proposals for true adopts true, whatever the coin. -/
theorem adopt_true (f : ℕ) (table : Table n) (j : Fin n) (coin : Bool)
    (big : f < count table j true) : adopt f table j coin = true :=
  ite_eq_left big

/-- A receiver that counts at most `f` proposals for true and more than `f` for false adopts
false, whatever the coin. -/
theorem adopt_false (f : ℕ) (table : Table n) (j : Fin n) (coin : Bool)
    (small : ¬ f < count table j true) (big : f < count table j false) :
    adopt f table j coin = false := by
  have outer : adopt f table j coin = (if f < count table j false then false else coin) :=
    ite_eq_right small
  have inner : (if f < count table j false then false else coin) = false := ite_eq_left big
  exact outer.trans inner

/-- A receiver that counts at most `f` proposals for each bit adopts the coin. -/
theorem adopt_coin (f : ℕ) (table : Table n) (j : Fin n) (coin : Bool)
    (small : ¬ f < count table j true) (smaller : ¬ f < count table j false) :
    adopt f table j coin = coin := by
  have outer : adopt f table j coin = (if f < count table j false then false else coin) :=
    ite_eq_right small
  have inner : (if f < count table j false then false else coin) = coin :=
    ite_eq_right smaller
  exact outer.trans inner

/-- Filtering a set of processes by a condition that does not depend on the process and holds
keeps the whole set. -/
theorem filter_const_true (H : Finset (Fin n)) (p : Prop) [Decidable p] (holds : p) :
    (H.filter (fun _ : Fin n => p)).card = H.card :=
  congrArg Finset.card (Finset.filter_true_of_mem (fun _ _ => holds))

/-- Filtering a set of processes by a condition that does not depend on the process and fails
leaves nothing. -/
theorem filter_const_false (H : Finset (Fin n)) (p : Prop) [Decidable p] (fails : ¬ p) :
    (H.filter (fun _ : Fin n => p)).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_false_of_mem (fun _ _ => fails))

/-- What a receiver counts. If the processes of `H` each send the same message
to all, a receiver counts for a bit at least the processes of `H` sending it,
and at most those plus the processes outside `H`. -/
theorem count_bounds (H : Finset (Fin n)) (sent : Table n) (said : Fin n → Option Bool)
    (uniform : ∀ i ∈ H, ∀ j, sent i j = said i) (j : Fin n) (v : Bool) :
    (H.filter (fun i => said i = some v)).card ≤ count sent j v ∧
      count sent j v + H.card ≤ (H.filter (fun i => said i = some v)).card + n := by
  have lower : H.filter (fun i => said i = some v) ⊆
      Finset.univ.filter (fun i => sent i j = some v) := by
    intro i member
    have parts := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (uniform i parts.1 j).trans parts.2⟩
  have inside : (Finset.univ.filter (fun i => sent i j = some v)).filter (fun i => i ∈ H) ⊆
      H.filter (fun i => said i = some v) := by
    intro i member
    have parts := Finset.mem_filter.mp member
    have counted := (Finset.mem_filter.mp parts.1).2
    exact Finset.mem_filter.mpr ⟨parts.2, (uniform i parts.2 j).symm.trans counted⟩
  have outside : (Finset.univ.filter (fun i => sent i j = some v)).filter (fun i => ¬ i ∈ H) ⊆
      Finset.univ.filter (fun i : Fin n => ¬ i ∈ H) := by
    intro i member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp member).2⟩
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun i => sent i j = some v)) (fun i => i ∈ H)
  have whole := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => i ∈ H)
  have members : Finset.univ.filter (fun i : Fin n => i ∈ H) = H :=
    Finset.ext (fun i => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩)
  rw [members, Finset.card_univ, Fintype.card_fin] at whole
  have fromFollowers := Finset.card_le_card lower
  have followersPart := Finset.card_le_card inside
  have othersPart := Finset.card_le_card outside
  refine And.intro fromFollowers ?_
  show (Finset.univ.filter (fun i => sent i j = some v)).card + H.card ≤
    (H.filter (fun i => said i = some v)).card + n
  omega

/-- The followers report the bits they hold, the same to every receiver. -/
def Reports (H : Finset (Fin n)) (held : Fin n → Bool) (reports : Table n) : Prop :=
  ∀ i ∈ H, ∀ j, reports i j = some (held i)

/-- The followers send, to every receiver, the proposal the reports give them. -/
def Proposes (f : ℕ) (H : Finset (Fin n)) (reports proposals : Table n) : Prop :=
  ∀ i ∈ H, ∀ j, proposals i j = majority f reports i

/-- In any set of processes, those holding true and those holding false together number the whole
set. -/
theorem holders_total (H : Finset (Fin n)) (held : Fin n → Bool) :
    (H.filter (fun i => some (held i) = some true)).card +
      (H.filter (fun i => some (held i) = some false)).card = H.card := by
  have parts := Finset.card_filter_add_card_filter_not (s := H)
    (fun i => some (held i) = some true)
  have same : H.filter (fun i => ¬ some (held i) = some true) =
      H.filter (fun i => some (held i) = some false) :=
    Finset.filter_congr (fun i _ => by cases held i <;> decide)
  rw [same] at parts
  exact parts

/-- Proposals do not conflict: no two receivers propose different bits. -/
theorem proposals_agree (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (held : Fin n → Bool) (reports : Table n) (follow : Reports H held reports)
    (j j' : Fin n) (v v' : Bool) (chose : majority f reports j = some v)
    (chose' : majority f reports j' = some v') : v = v' := by
  have big := majority_some f reports j v chose
  have big' := majority_some f reports j' v' chose'
  have total := holders_total H held
  have upTrue : count reports j true + H.card ≤
      (H.filter (fun i => some (held i) = some true)).card + n :=
    (count_bounds H reports (fun i => some (held i)) follow j true).2
  have upFalse : count reports j false + H.card ≤
      (H.filter (fun i => some (held i) = some false)).card + n :=
    (count_bounds H reports (fun i => some (held i)) follow j false).2
  have upTrue' : count reports j' true + H.card ≤
      (H.filter (fun i => some (held i) = some true)).card + n :=
    (count_bounds H reports (fun i => some (held i)) follow j' true).2
  have upFalse' : count reports j' false + H.card ≤
      (H.filter (fun i => some (held i) = some false)).card + n :=
    (count_bounds H reports (fun i => some (held i)) follow j' false).2
  cases v <;> cases v'
  · rfl
  · exfalso
    omega
  · exfalso
    omega
  · rfl

/-- If all followers hold the same bit, every receiver proposes it. -/
theorem unanimous_majority (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (held : Fin n → Bool) (reports : Table n)
    (follow : Reports H held reports) (v : Bool) (all : ∀ i ∈ H, held i = v) (j : Fin n) :
    majority f reports j = some v := by
  have lower : (H.filter (fun i => some (held i) = some v)).card ≤ count reports j v :=
    (count_bounds H reports (fun i => some (held i)) follow j v).1
  have full : (H.filter (fun i => some (held i) = some v)).card = H.card :=
    congrArg Finset.card
      (Finset.filter_true_of_mem (fun i member => congrArg some (all i member)))
  exact majority_of f reports j v (by omega)

/-- Validity for one round. If all followers hold the same bit, every receiver
decides it in this round and holds it afterwards, whatever the coin. -/
theorem unanimous_round (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (held : Fin n → Bool) (reports proposals : Table n)
    (follow : Reports H held reports) (act : Proposes f H reports proposals) (v : Bool)
    (all : ∀ i ∈ H, held i = v) (j : Fin n) (coin : Bool) :
    majority f proposals j = some v ∧ adopt f proposals j coin = v := by
  have said : ∀ i ∈ H, ∀ k, proposals i k = (fun _ : Fin n => some v) i :=
    fun i member k => (act i member k).trans
      (unanimous_majority f H few third held reports follow v all i)
  have boundsTrue := count_bounds H proposals (fun _ : Fin n => some v) said j true
  have boundsFalse := count_bounds H proposals (fun _ : Fin n => some v) said j false
  cases v
  · have lower : (H.filter (fun _ : Fin n => some false = some false)).card ≤
        count proposals j false := boundsFalse.1
    have upper : count proposals j true + H.card ≤
        (H.filter (fun _ : Fin n => some false = some true)).card + n := boundsTrue.2
    have full : (H.filter (fun _ : Fin n => some false = some false)).card = H.card :=
      filter_const_true H _ rfl
    have empty : (H.filter (fun _ : Fin n => some false = some true)).card = 0 :=
      filter_const_false H _ (by decide)
    exact And.intro (majority_of f proposals j false (by omega))
      (adopt_false f proposals j coin (by omega) (by omega))
  · have lower : (H.filter (fun _ : Fin n => some true = some true)).card ≤
        count proposals j true := boundsTrue.1
    have full : (H.filter (fun _ : Fin n => some true = some true)).card = H.card :=
      filter_const_true H _ rfl
    exact And.intro (majority_of f proposals j true (by omega))
      (adopt_true f proposals j coin (by omega))

/-- A decision binds. If any receiver decides a bit, every receiver holds that
bit after the round, whatever the coin. -/
theorem decision_binds (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (held : Fin n → Bool) (reports proposals : Table n)
    (follow : Reports H held reports) (act : Proposes f H reports proposals) (j : Fin n)
    (v : Bool) (decided : majority f proposals j = some v) (k : Fin n) (coin : Bool) :
    adopt f proposals k coin = v := by
  have big := majority_some f proposals j v decided
  have upper : count proposals j v + H.card ≤
      (H.filter (fun i => majority f reports i = some v)).card + n :=
    (count_bounds H proposals (fun i => majority f reports i) act j v).2
  have many : f < (H.filter (fun i => majority f reports i = some v)).card := by omega
  have positive : 0 < (H.filter (fun i => majority f reports i = some v)).card := by omega
  obtain ⟨witness, member⟩ := Finset.card_pos.mp positive
  have chose := (Finset.mem_filter.mp member).2
  have noOther : ∀ w : Bool, w ≠ v →
      (H.filter (fun i => majority f reports i = some w)).card = 0 := by
    intro w differ
    refine Finset.card_eq_zero.mpr (Finset.filter_false_of_mem (fun i _ other => ?_))
    exact differ (proposals_agree f H few held reports follow i witness w v other chose)
  have lower : (H.filter (fun i => majority f reports i = some v)).card ≤
      count proposals k v :=
    (count_bounds H proposals (fun i => majority f reports i) act k v).1
  cases v
  · have upperTrue : count proposals k true + H.card ≤
        (H.filter (fun i => majority f reports i = some true)).card + n :=
      (count_bounds H proposals (fun i => majority f reports i) act k true).2
    have vanish := noOther true (by decide)
    exact adopt_false f proposals k coin (by omega) (by omega)
  · exact adopt_true f proposals k coin (by omega)

/-- No two receivers decide different bits in the same round. -/
theorem decisions_agree (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (held : Fin n → Bool) (reports proposals : Table n)
    (follow : Reports H held reports) (act : Proposes f H reports proposals) (j j' : Fin n)
    (v v' : Bool) (decided : majority f proposals j = some v)
    (decided' : majority f proposals j' = some v') : v = v' :=
  (decision_binds f H few third held reports proposals follow act j v decided j true).symm.trans
    (decision_binds f H few third held reports proposals follow act j' v' decided' j true)

/-- If no follower proposed any bit other than `w`, then with the coin at `w`
every receiver holds `w` after the round. -/
theorem coin_side (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (reports proposals : Table n) (act : Proposes f H reports proposals) (w : Bool)
    (noOther : ∀ i ∈ H, ∀ u : Bool, u ≠ w → majority f reports i ≠ some u) (k : Fin n) :
    adopt f proposals k w = w := by
  have absent : ∀ u : Bool, u ≠ w →
      (H.filter (fun i => majority f reports i = some u)).card = 0 := by
    intro u differ
    exact Finset.card_eq_zero.mpr
      (Finset.filter_false_of_mem (fun i member => noOther i member u differ))
  cases w
  · have upper : count proposals k true + H.card ≤
        (H.filter (fun i => majority f reports i = some true)).card + n :=
      (count_bounds H proposals (fun i => majority f reports i) act k true).2
    have vanish := absent true (by decide)
    have small : ¬ f < count proposals k true := by omega
    by_cases adopts : f < count proposals k false
    · exact adopt_false f proposals k false small adopts
    · exact adopt_coin f proposals k false small adopts
  · by_cases adopts : f < count proposals k true
    · exact adopt_true f proposals k true adopts
    · have upper : count proposals k false + H.card ≤
          (H.filter (fun i => majority f reports i = some false)).card + n :=
        (count_bounds H proposals (fun i => majority f reports i) act k false).2
      have vanish := absent false (by decide)
      have small : ¬ f < count proposals k false := by omega
      exact adopt_coin f proposals k true adopts small

/-- If no follower made a proposal, every receiver holds the coin after the round. -/
theorem no_proposal_follows_coin (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (reports proposals : Table n) (act : Proposes f H reports proposals)
    (silent : ∀ i ∈ H, majority f reports i = none) (coin : Bool) (k : Fin n) :
    adopt f proposals k coin = coin :=
  coin_side f H few reports proposals act coin
    (fun i member u _ chose => by
      rw [silent i member] at chose
      cases chose) k

/-- The coin can always agree: some value of the coin makes every receiver hold
the same bit after the round. -/
theorem coin_can_agree (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (held : Fin n → Bool) (reports proposals : Table n) (follow : Reports H held reports)
    (act : Proposes f H reports proposals) :
    ∃ coin v : Bool, ∀ k, adopt f proposals k coin = v := by
  by_cases proposed : ∃ i ∈ H, ∃ w : Bool, majority f reports i = some w
  · obtain ⟨witness, _, w, chose⟩ := proposed
    exact ⟨w, w, coin_side f H few reports proposals act w
      (fun i _ u differ other =>
        differ (proposals_agree f H few held reports follow i witness u w other chose))⟩
  · exact ⟨true, true, coin_side f H few reports proposals act true
      (fun i member u _ other => proposed ⟨i, member, u, other⟩)⟩

end Round
end Dovetail.Consensus.Randomised
