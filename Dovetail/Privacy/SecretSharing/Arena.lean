import Dovetail.Privacy.SecretSharing.Shamir
import Dovetail.OperationalContext
import Dovetail.IndependentLaws
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-! An arena for dealing and reconstructing a threshold sharing.

A trusted dealer shares a secret with Shamir's scheme: the dealer's draw of the
coefficients is the arena's initial state. Each of the `n` shareholders sees its
own share and nothing else. There is one round, in which every shareholder
announces a field element or nothing. The honest strategy is to announce one's
share. There are no utilities: nothing here is a claim about incentives.

* After dealing, what any set of shareholders sees has exactly the law of the
  scheme, whatever strategies anyone holds. So any `d` of them see the same law
  for every secret.
* If the shareholders of a set of at least `d + 1` announce honestly, then
  reconstruction from that set's announcements gives the secret, whatever the
  other shareholders announce and whether or not they announce at all.
* With exactly `d + 1` shareholders, one who adds a non-zero amount to its share
  makes the reconstruction wrong. By `any_values_are_shares` the announcements
  are then exactly the honest shares of another secret, so nothing shows it. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

/-- What the dealer fixes: the degree, the shareholders' points and the secret. -/
structure Deal (F : Type) (n : ℕ) where
  degree : ℕ
  point : Fin n → F
  secret : F

/-- The state: the shares as dealt, and the announcements once made. -/
abbrev Table (F : Type) (n : ℕ) := (Fin n → F) × Option (Fin n → Option F)

/-- One round: the announcements are recorded; after that nothing changes. -/
def proceed {F : Type} {n : ℕ} : Table F n → (Fin n → Option F) → Table F n
  | (shares, none), said => (shares, some said)
  | (shares, some earlier), _ => (shares, some earlier)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The shares for the dealer's coefficients. -/
def Deal.shares (D : Deal F n) (a : Fin D.degree → F) : Fin n → F :=
  (shamir D.degree D.point).share D.secret a

/-- The state after dealing with the given coefficients. -/
def Deal.dealt (D : Deal F n) (a : Fin D.degree → F) : Table F n := (D.shares a, none)

abbrev arena (D : Deal F n) : Arena n where
  State := Table F n
  Event := Unit
  Action := fun _ => Option F
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => F
  EnvView := Unit
  initial _ := (PMF.uniformOfFintype (Fin D.degree → F)).map D.dealt
  step table _ said := PMF.pure (proceed table said, [])
  observe i h := (History.current h).1 i
  envObserve _ := ()

def environment (D : Deal F n) : (arena D).Environment := fun _ => PMF.pure ()

/-- The honest strategy: announce one's share. -/
def honest (D : Deal F n) : (arena D).Profile := fun _ _ share => PMF.pure (some share)

/-- A shareholder that adds a fixed amount to its share before announcing it. -/
def liar (D : Deal F n) (j : Fin n) (δ : F) : (arena D).Strategy j :=
  fun _ share => PMF.pure (some (share + δ))

def context (D : Deal F n) : OperationalContext (arena D) where
  prior := PMF.pure (fun _ => ())
  environments := {environment D}
  environments_nonempty := ⟨environment D, rfl⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : (arena D).Hist => (0 : ℝ)))

/-- What a set of shareholders has seen: its own shares. -/
def seen (D : Deal F n) (C : Finset (Fin n)) (h : (arena D).Hist) : Fin n → F :=
  fun i => if i ∈ C then (History.current h).1 i else 0

/-- After dealing, what a set of shareholders has seen has the law of the scheme. -/
theorem dealt_law (D : Deal F n) (C : Finset (Fin n)) (θ : (arena D).Types)
    (σ : (arena D).Profile) :
    ((arena D).run θ σ (environment D) 0).map (seen D C) =
      (shamir D.degree D.point).viewLaw C D.secret := by
  show (((PMF.uniformOfFintype (Fin D.degree → F)).map D.dealt).map History.start).map
      (seen D C) =
    (PMF.uniformOfFintype (Fin D.degree → F)).map
      ((shamir D.degree D.point).view C D.secret)
  rw [PMF.map_comp, PMF.map_comp] <;> rfl

/-- One round under any profile: the new state comes from the old one by a
round of announcements, each of which its shareholder's strategy can make. -/
theorem step_support (D : Deal F n) (θ : (arena D).Types) (σ : (arena D).Profile)
    (h h' : (arena D).Hist)
    (reached : h' ∈ ((arena D).next θ σ (environment D) h).support) :
    ∃ said : Fin n → Option F,
      (∀ j, said j ∈ (σ j (θ j) ((History.current h).1 j)).support) ∧
        History.current h' = proceed (History.current h) said := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have settled : out ∈ (PMF.pure
      ((proceed (History.current h) a, ([] : List Unit)))).support := ho
  have landed : out = (proceed (History.current h) a, []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact independent_support _ a ha j
  · rw [landed] <;> rfl

/-- The whole execution under any profile: some coefficients are dealt, and each
shareholder announces something its strategy can announce on seeing its share. -/
theorem one_round (D : Deal F n) (θ : (arena D).Types) (σ : (arena D).Profile)
    (h : (arena D).Hist)
    (reached : h ∈ ((arena D).run θ σ (environment D) 1).support) :
    ∃ (a : Fin D.degree → F) (said : Fin n → Option F),
      (∀ j, said j ∈ (σ j (θ j) (D.shares a j)).support) ∧
        History.current h = (D.shares a, some said) := by
  have outer : h ∈ (((arena D).run θ σ (environment D) 0).bind
      ((arena D).next θ σ (environment D))).support := reached
  obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
  have began : h0 ∈ (((PMF.uniformOfFintype (Fin D.degree → F)).map D.dealt).map
      History.start).support := reached0
  obtain ⟨table, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp opened
  obtain ⟨said, support, final⟩ := step_support D θ σ _ h later
  exact ⟨a, said, support, final⟩

/-- Reconstruction from the announcements of a set, with silence read as zero. -/
def recover (D : Deal F n) (S : Finset (Fin n)) (said : Fin n → Option F) : F :=
  reconstruct D.point S (fun i => (said i).getD 0)

/-- If the shareholders of a set of at least `d + 1` announce honestly,
reconstruction from that set gives the secret, whatever the others do. -/
theorem honest_reconstructs (D : Deal F n) (inj : Function.Injective D.point)
    (S : Finset (Fin n)) (large : D.degree + 1 ≤ S.card) (θ : (arena D).Types)
    (σ : (arena D).Profile) (follow : ∀ j ∈ S, σ j = honest D j) (h : (arena D).Hist)
    (reached : h ∈ ((arena D).run θ σ (environment D) 1).support) :
    ∃ said : Fin n → Option F,
      (History.current h).2 = some said ∧ recover D S said = D.secret := by
  obtain ⟨a, said, support, final⟩ := one_round D θ σ h reached
  refine ⟨said, congrArg Prod.snd final, ?_⟩
  have values : ∀ i ∈ S, (said i).getD 0 = D.shares a i := by
    intro i member
    have possible := support i
    rw [follow i member] at possible
    have told : said i = some (D.shares a i) := (PMF.mem_support_pure_iff _ _).mp possible
    rw [told] <;> rfl
  have same : recover D S said = reconstruct D.point S (D.shares a) :=
    Finset.sum_congr rfl
      (fun i member => congrArg (fun z => weight D.point S i * z) (values i member))
  exact same.trans (reconstruct_shares D.degree D.point inj S large D.secret a)

/-- With exactly `d + 1` shareholders, one that adds a non-zero amount to its
share makes the reconstruction wrong. -/
theorem false_announcement (D : Deal F n) (inj : Function.Injective D.point)
    (nonzero : ∀ i, D.point i ≠ 0) (S : Finset (Fin n)) (full : S.card = D.degree + 1)
    (j : Fin n) (member : j ∈ S) (δ : F) (changed : δ ≠ 0) (θ : (arena D).Types)
    (σ : (arena D).Profile) (lies : σ j = liar D j δ)
    (follow : ∀ i ∈ S, i ≠ j → σ i = honest D i) (h : (arena D).Hist)
    (reached : h ∈ ((arena D).run θ σ (environment D) 1).support) :
    ∃ said : Fin n → Option F,
      (History.current h).2 = some said ∧ recover D S said ≠ D.secret := by
  obtain ⟨a, said, support, final⟩ := one_round D θ σ h reached
  refine ⟨said, congrArg Prod.snd final, ?_⟩
  have values : ∀ i ∈ S,
      (said i).getD 0 = Function.update (D.shares a) j (D.shares a j + δ) i := by
    intro i inS
    by_cases here : i = j
    · have possible := support j
      rw [lies] at possible
      have told : said j = some (D.shares a j + δ) :=
        (PMF.mem_support_pure_iff _ _).mp possible
      rw [here, told, Function.update_self] <;> rfl
    · have possible := support i
      rw [follow i inS here] at possible
      have told : said i = some (D.shares a i) := (PMF.mem_support_pure_iff _ _).mp possible
      rw [told, Function.update_of_ne here] <;> rfl
  have same : recover D S said =
      reconstruct D.point S (Function.update (D.shares a) j (D.shares a j + δ)) :=
    Finset.sum_congr rfl
      (fun i inS => congrArg (fun z => weight D.point S i * z) (values i inS))
  have honestly : reconstruct D.point S (D.shares a) = D.secret :=
    reconstruct_shares D.degree D.point inj S (le_of_eq full.symm) D.secret a
  have moved := tampering_changes_result D.degree D.point inj nonzero S full (D.shares a) j
    member δ changed
  intro equal
  exact moved (same.symm.trans (equal.trans honestly.symm))

end Dovetail.Privacy.SecretSharing
