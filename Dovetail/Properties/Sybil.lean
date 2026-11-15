import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-!
# Sybil (false-name) resistance

A fixed-roster incentive theorem says nothing about a principal who registers
several protocol identities. This module states the missing requirement for
mechanisms whose input is a *variable-length* list of identity reports.

* The mechanism sees reports only. It never learns which principal owns which
  identity, and must produce one outcome per identity.
* A principal of private type `θ` controls a finite list of alias reports. The
  list may be empty (abstain), a single truthful report, a misreport, or many
  identities with arbitrary reports.
* The principal's gross value is a function of the whole list of outcomes its
  aliases receive, so "one item delivered twice" or "an incomplete bundle" is
  valued by the environment, not by summing fictional alias valuations.
* Each identity beyond the first costs `extraCost` (stake, proof-of-personhood
  effort, registration fee). `extraCost = 0` is the classical zero-cost setting.

`FalseNameProof` is the dominant-strategy notion of Yokoo, Sakurai and Matsubara
(2004): whatever list of identities the rest of the world declares, one truthful
identity is at least as good as every alias strategy. Choosing the empty alias
list makes it imply individual rationality; choosing one alias makes it imply
ordinary strategyproofness. `CoalitionFalseNameProof` is the strong-Pareto
coalition variant without side transfers.

Aliases are placed before the other identities. That is without loss of
generality only for anonymous mechanisms; `Anonymous` states that requirement
separately so the placement convention is explicit rather than silent.

Bounded variants (`FalseNameProofWithin`) restrict the number of aliases, the
number of other identities and the report alphabet. A bounded certificate is a
weaker claim; `falseNameProof_of_within` recovers the unbounded-alias claim when
extra identities have a positive cost that exceeds every possible gross gain.
-/

namespace Dovetail.Sybil

/-- A mechanism over a variable, finite list of protocol identities. -/
structure IdentityMechanism (Report Outcome : Type) where
  run : List Report → List Outcome
  length_run : ∀ rs, (run rs).length = rs.length

/-- How a principal evaluates outcomes. `U` is the utility scale (ℤ, ℚ or ℝ). -/
structure Environment (Kind Report Outcome U : Type) where
  truth : Kind → Report
  value : Kind → List Outcome → U
  payment : Outcome → U
  /-- Cost of every identity beyond the first one a principal registers. -/
  extraCost : U

variable {Kind Report Outcome U : Type}
variable [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U]
variable (M : IdentityMechanism Report Outcome) (E : Environment Kind Report Outcome U)

/-- Outcomes delivered to the first `k` identities. -/
def own (k : ℕ) (outs : List Outcome) : List Outcome := outs.take k

/-- Real-principal utility when its aliases `as` precede the identities `others`. -/
def aliasUtility (θ : Kind) (as others : List Report) : U :=
  let outs := own as.length (M.run (as ++ others))
  E.value θ outs - (outs.map E.payment).sum - (as.length - 1) • E.extraCost

/-- Utility of the honest strategy: exactly one identity reporting the truth. -/
def truthfulUtility (θ : Kind) (others : List Report) : U :=
  aliasUtility M E θ [E.truth θ] others

/-- Dominant-strategy false-name-proofness: against every declared list of other
identities, one truthful identity is at least as good as every alias strategy. -/
def FalseNameProof : Prop :=
  ∀ (θ : Kind) (others as : List Report),
    aliasUtility M E θ as others ≤ truthfulUtility M E θ others

/-- False-name-proofness for principal types in `Kinds`, alias reports in
`Allowed` and other-identity lists in `Others`, with any number of aliases. -/
def FalseNameProofOn (Kinds : Kind → Prop) (Allowed : Report → Prop)
    (Others : List Report → Prop) : Prop :=
  ∀ (θ : Kind) (others as : List Report), Kinds θ → Others others →
    (∀ r ∈ as, Allowed r) →
    aliasUtility M E θ as others ≤ truthfulUtility M E θ others

/-- The bounded requirement a finite certificate can check: additionally at
most `K` aliases. -/
def FalseNameProofWithin (Kinds : Kind → Prop) (Allowed : Report → Prop)
    (Others : List Report → Prop) (K : ℕ) : Prop :=
  ∀ (θ : Kind) (others as : List Report), Kinds θ → Others others → as.length ≤ K →
    (∀ r ∈ as, Allowed r) →
    aliasUtility M E θ as others ≤ truthfulUtility M E θ others

/-- Truthful identities never lose by participating, relative to abstention. -/
def IndividuallyRational : Prop :=
  ∀ (θ : Kind) (others : List Report),
    aliasUtility M E θ [] others ≤ truthfulUtility M E θ others

/-- Ordinary single-identity strategyproofness. -/
def Strategyproof : Prop :=
  ∀ (θ : Kind) (others : List Report) (r : Report),
    aliasUtility M E θ [r] others ≤ truthfulUtility M E θ others

/-- The mechanism treats identities symmetrically: permuting the reports permutes
the (report, outcome) pairs. This is what makes "aliases first" a convention
rather than a restriction on the attacker. -/
def Anonymous : Prop :=
  ∀ rs rs' : List Report, rs.Perm rs' →
    (rs.zip (M.run rs)).Perm (rs'.zip (M.run rs'))

/-! ### Coalitions -/

/-- A coalition of `m` principals jointly registers `as`; `owner a` names the
member owning alias `a`. Members' utilities are computed from their own aliases. -/
def coalitionUtility {m : ℕ} (θ : Fin m → Kind) (as : List Report)
    (owner : Fin as.length → Fin m) (others : List Report) (j : Fin m) : U :=
  let outs := M.run (as ++ others)
  let mine : List Outcome := (List.finRange as.length).filterMap fun a =>
    if owner a = j then outs[a.val]? else none
  let count := ((List.finRange as.length).filter fun a => owner a = j).length
  E.value (θ j) mine - (mine.map E.payment).sum - (count - 1) • E.extraCost

/-- Honest coalition baseline: each member registers one truthful identity. -/
def honestCoalitionUtility {m : ℕ} (θ : Fin m → Kind) (others : List Report)
    (j : Fin m) : U :=
  coalitionUtility M E θ (List.ofFn fun i => E.truth (θ i))
    (fun a => Fin.cast (by simp) a) others j

/-- Strong-Pareto coalition false-name-proofness: no joint alias registration
leaves every member weakly better off and one member strictly better off. -/
def CoalitionFalseNameProof (m : ℕ) : Prop :=
  ∀ (θ : Fin m → Kind) (others as : List Report) (owner : Fin as.length → Fin m),
    ¬ ((∀ j, honestCoalitionUtility M E θ others j ≤
          coalitionUtility M E θ as owner others j) ∧
       ∃ j, honestCoalitionUtility M E θ others j <
          coalitionUtility M E θ as owner others j)

/-! ### Basic consequences -/

omit [IsOrderedAddMonoid U] in
theorem FalseNameProof.individuallyRational (h : FalseNameProof M E) :
    IndividuallyRational M E := fun θ others => h θ others []

omit [IsOrderedAddMonoid U] in
theorem FalseNameProof.strategyproof (h : FalseNameProof M E) :
    Strategyproof M E := fun θ others r => h θ others [r]

omit [IsOrderedAddMonoid U] in
theorem FalseNameProof.on (h : FalseNameProof M E) (Kinds : Kind → Prop)
    (Allowed : Report → Prop) (Others : List Report → Prop) :
    FalseNameProofOn M E Kinds Allowed Others :=
  fun θ others as _ _ _ => h θ others as

omit [IsOrderedAddMonoid U] in
theorem FalseNameProofOn.within {Kinds : Kind → Prop} {Allowed : Report → Prop}
    {Others : List Report → Prop} (h : FalseNameProofOn M E Kinds Allowed Others) (K : ℕ) :
    FalseNameProofWithin M E Kinds Allowed Others K :=
  fun θ others as hθ ho _ ha => h θ others as hθ ho ha

omit [IsOrderedAddMonoid U] in
theorem falseNameProof_iff_on :
    FalseNameProof M E ↔ FalseNameProofOn M E (fun _ => True) (fun _ => True) (fun _ => True) :=
  ⟨fun h => h.on M E _ _ _, fun h θ others as => h θ others as trivial trivial (fun _ _ => trivial)⟩

/-- If alias payments are nonnegative and the gross value of type `θ` never
exceeds `B`, an alias strategy with `n` identities earns at most
`B - (n - 1) • extraCost`. -/
theorem aliasUtility_le (θ : Kind) (B : U) (value_le : ∀ outs, E.value θ outs ≤ B)
    (payment_nonneg : ∀ o, 0 ≤ E.payment o) (as others : List Report) :
    aliasUtility M E θ as others ≤ B - (as.length - 1) • E.extraCost := by
  unfold aliasUtility
  have pay : 0 ≤ ((own as.length (M.run (as ++ others))).map E.payment).sum :=
    List.sum_nonneg (by
      intro x hx
      obtain ⟨o, _, rfl⟩ := List.mem_map.1 hx
      exact payment_nonneg o)
  have hv := value_le (own as.length (M.run (as ++ others)))
  apply sub_le_sub_right
  exact (sub_le_self _ pay).trans hv

/-- **Alias-count reduction.** Suppose gross value of every type in `Kinds` is
at most `B`, payments are nonnegative, identity cost is nonnegative, and `K`
extra identities cost more than `B`. Then a certificate for at most `K` aliases
is a certificate for every alias count, with the same restrictions on types,
reports and other identities. The `K = 0` alias list (abstention) in the
bounded certificate supplies the individual-rationality step. -/
theorem falseNameProofOn_of_within (Kinds : Kind → Prop) (Allowed : Report → Prop)
    (Others : List Report → Prop) (B : U) (K : ℕ)
    (value_le : ∀ θ outs, Kinds θ → E.value θ outs ≤ B)
    (payment_nonneg : ∀ o, 0 ≤ E.payment o)
    (cost_nonneg : 0 ≤ E.extraCost)
    (abstain : ∀ θ others, aliasUtility M E θ [] others = 0)
    (expensive : B < K • E.extraCost)
    (bounded : FalseNameProofWithin M E Kinds Allowed Others K) :
    FalseNameProofOn M E Kinds Allowed Others := by
  intro θ others as hθ ho ha
  by_cases short : as.length ≤ K
  · exact bounded θ others as hθ ho short ha
  · have long : K ≤ as.length - 1 := by omega
    have rational := bounded θ others [] hθ ho (Nat.zero_le K) (by simp)
    rw [abstain] at rational
    have mono : K • E.extraCost ≤ (as.length - 1) • E.extraCost :=
      nsmul_le_nsmul_left cost_nonneg long
    have upper := aliasUtility_le M E θ B (fun outs => value_le θ outs hθ) payment_nonneg as others
    have neg : B - (as.length - 1) • E.extraCost ≤ 0 :=
      sub_nonpos.2 ((expensive.trans_le mono).le)
    exact (upper.trans neg).trans rational

/-- Unrestricted form of the reduction. -/
theorem falseNameProof_of_within (B : U) (K : ℕ)
    (value_le : ∀ θ outs, E.value θ outs ≤ B)
    (payment_nonneg : ∀ o, 0 ≤ E.payment o)
    (cost_nonneg : 0 ≤ E.extraCost)
    (abstain : ∀ θ others, aliasUtility M E θ [] others = 0)
    (expensive : B < K • E.extraCost)
    (bounded : FalseNameProofWithin M E (fun _ => True) (fun _ => True) (fun _ => True) K) :
    FalseNameProof M E :=
  (falseNameProof_iff_on M E).2 <|
    falseNameProofOn_of_within M E _ _ _ B K (fun θ outs _ => value_le θ outs)
      payment_nonneg cost_nonneg abstain expensive bounded

end Dovetail.Sybil
