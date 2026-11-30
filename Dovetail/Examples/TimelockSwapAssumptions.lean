import Dovetail.Examples.TimelockSwap
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the hashed timelock swap.

The certificate is about a model: both locks are under the same hash, the
participant's lock expires first, nobody produces the secret before it is
shown, and collateral is collected. Here those are premises about a
deployment, each stated as a property of what is installed, and each
deployment-level conclusion names the premises it uses.

A deployment consists of the two locks as installed, with their hash function,
their targets and their deadlines; the secret the participant can put forward
before it has been shown one; the agreed terms; and what the participant in
fact receives of the collateral when it locked and the secret was never shown.

* If the secret the participant can put forward does not hash to the target of
  the initiator's lock, a claim of that lock with it is refused in every state.
  Nothing else is needed.
* With both locks under the same hash, after every client program a claimed
  participant's lock has a public secret that opens the initiator's lock for as
  long as that lock is held and its deadline has not passed. The order of the
  deadlines is not needed for this.
* With the same hash and the participant's lock expiring no later than the
  initiator's, the secret with which the initiator takes the participant's
  token opens the initiator's lock at that moment, if it is still held.
* With the collateral collected as posted, the initiator prefers completing to
  walking away on every price path exactly when the posted collateral covers
  the lowest price.

Four deployments show that the premises are not redundant: with locks under
different hashes, or with the initiator's lock expiring first, the initiator
ends with both tokens; with a secret the participant can find, it takes the
initiator's tokens having locked nothing; with collateral that is not
collected, walking away after two falls beats completing although the posted
collateral covers that price.

The premises are obligations on a deployment. Nothing here shows that a hash
function or a chain meets them. Fees, the time a transaction takes to confirm
and clocks that disagree are not modelled; the locks share one clock. -/
namespace Dovetail.Examples.TimelockSwap
open Verification
open Finance.Swap
open scoped BigOperators
set_option maxRecDepth 16384

/-- A number for each lock. -/
def sideOf (onA onB : ℕ) : Chain → ℕ
  | Chain.a => onA
  | Chain.b => onB

/-- The locks are under different hashes: target eight for the initiator's and
seven for the participant's. Deadlines as in the sample. -/
def mismatchedLocks : Locks ℕ ℕ := ⟨id, sideOf 8 7, sideOf 4 2⟩

/-- The initiator's lock expires first: deadline two for it and four for the
participant's. Both under target seven. -/
def reversedLocks : Locks ℕ ℕ := ⟨id, sideOf 7 7, sideOf 2 4⟩

/-- Both locks funded; the initiator takes the participant's token with the
secret; the participant tries the same secret on the initiator's lock; the
initiator asks for a refund after its deadline. -/
def keepBothRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.claim Chain.b 7, Ask.claim Chain.a 7, Ask.wait,
    Ask.wait, Ask.wait, Ask.wait, Ask.refund Chain.a]

/-- Both locks funded; after two ticks the initiator asks for a refund of its
own lock and then claims the participant's. -/
def refundThenTakeRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.wait, Ask.wait, Ask.refund Chain.a,
    Ask.claim Chain.b 7]

/-- The initiator's lock funded; the participant, having locked nothing, claims
it with the secret it can put forward. -/
def forgeRequests (forged : ℕ) : List (Ask ℕ) := [Ask.fund Chain.a, Ask.claim Chain.a forged]

/-- Where the initiator's and the participant's lock stand after a list of requests. -/
def standing (L : Locks ℕ ℕ) (requests : List (Ask ℕ)) : Status × Status :=
  ((afterRequests L requests).status Chain.a, (afterRequests L requests).status Chain.b)

/-- On the sample locks the three request lists do no harm: the swap completes,
the early refund and the late claim are both refused, and a secret that does
not hash to the target is refused. -/
theorem sample_standings :
    standing sampleLocks keepBothRequests = (Status.claimed, Status.claimed) ∧
      standing sampleLocks refundThenTakeRequests = (Status.held, Status.held) ∧
      standing sampleLocks (forgeRequests 0) = (Status.held, Status.empty) := by
  decide +kernel

theorem mismatched_keeps_both :
    standing mismatchedLocks keepBothRequests = (Status.refunded, Status.claimed) := by
  decide +kernel

theorem reversed_keeps_both :
    standing reversedLocks refundThenTakeRequests = (Status.refunded, Status.claimed) := by
  decide +kernel

theorem found_secret_takes :
    standing sampleLocks (forgeRequests 7) = (Status.claimed, Status.empty) := by
  decide +kernel

theorem sample_shared : sampleLocks.target Chain.a = sampleLocks.target Chain.b := rfl

theorem sample_ordered : sampleLocks.deadline Chain.b ≤ sampleLocks.deadline Chain.a := by
  decide +kernel

theorem sample_closed : sampleLocks.hash 0 ≠ sampleLocks.target Chain.a := by
  decide +kernel

section
variable {Secret Hash : Type} [DecidableEq Hash]

/-- A secret that does not hash to the target of the initiator's lock is
refused there in every state. -/
theorem forged_refused (L : Locks Secret Hash) (forged : Secret)
    (closed : L.hash forged ≠ L.target Chain.a) (s : Escrow Secret) :
    (tryClaim L s Chain.a forged).2 = false :=
  eq_false_of_ne_true (fun accepted => closed (claim_needs L s Chain.a forged accepted).2.2)

/-- An accepted claim of the participant's lock leaves the initiator's lock and
the clock as they were. -/
theorem claim_keeps (L : Locks Secret Hash) (s : Escrow Secret) (x : Secret)
    (accepted : (tryClaim L s Chain.b x).2 = true) :
    (tryClaim L s Chain.b x).1.status Chain.a = s.status Chain.a ∧
      (tryClaim L s Chain.b x).1.clock = s.clock := by
  have accept := claim_needs L s Chain.b x accepted
  unfold tryClaim
  split_ifs
  have apart : Chain.a ≠ Chain.b := by decide
  exact ⟨Function.update_of_ne apart Status.claimed s.status, rfl⟩

/-- With both locks under the same hash and the participant's lock expiring no
later than the initiator's, the secret of an accepted claim of the
participant's lock is accepted at once on the initiator's lock, if that lock is
held. -/
theorem claim_follows (L : Locks Secret Hash) (shared : L.target Chain.a = L.target Chain.b)
    (ordered : L.deadline Chain.b ≤ L.deadline Chain.a) (s : Escrow Secret) (x : Secret)
    (held : s.status Chain.a = Status.held)
    (accepted : (tryClaim L s Chain.b x).2 = true) :
    (tryClaim L (tryClaim L s Chain.b x).1 Chain.a x).2 = true := by
  have needs := claim_needs L s Chain.b x accepted
  have kept := claim_keeps L s x accepted
  have early : (tryClaim L s Chain.b x).1.clock < L.deadline Chain.a := by
    rw [kept.2]
    exact lt_of_lt_of_le needs.2.1 ordered
  exact (claim_enabled L (tryClaim L s Chain.b x).1 Chain.a x (kept.1.trans held) early
    (needs.2.2.trans shared.symm)).2

end

noncomputable section

/-- A deployment. -/
structure Platform where
  /-- The two locks as installed. -/
  locks : Locks ℕ ℕ
  /-- The secret the participant can put forward before it has been shown one. -/
  forged : ℕ
  /-- The agreed terms, with the collateral posted. -/
  terms : Terms
  /-- What the participant receives of the collateral when it locked and the
  secret was never shown. -/
  collected : ℝ

namespace Platform

/-- What the initiator ends with when the participant locked and it never
shows the secret: its own tokens less what is collected. -/
def walkAway (p : Platform) : ℝ := p.terms.rate - p.collected

/-- What the initiator ends with when the swap completes at a price. -/
def complete (p : Platform) (P : ℝ) : ℝ := (1 + p.terms.initiatorPremium) * P

/-- With the collateral collected as posted these are the model's payoffs. -/
theorem payoffs_eq (p : Platform) (enforced : p.collected = p.terms.collateral) (P : ℝ) :
    p.walkAway = initiatorPayoff p.terms P abandoned ∧
      p.complete P = initiatorPayoff p.terms P completed :=
  ⟨(show p.terms.rate - p.collected = p.terms.rate - p.terms.collateral by
      rw [enforced]).trans (initiator_abandoned p.terms P).symm,
    (initiator_completed p.terms P).symm⟩

/-- With the collateral collected as posted, the initiator prefers completing
on every price path exactly when the posted collateral covers the lowest price. -/
theorem completes_iff (p : Platform) (enforced : p.collected = p.terms.collateral)
    (k : Market) :
    (∀ x, p.walkAway ≤ p.complete (price k x)) ↔
      p.terms.rate - (1 + p.terms.initiatorPremium) * (k.start * k.down * k.down) ≤
        p.terms.collateral := by
  show (∀ x, p.terms.rate - p.collected ≤ (1 + p.terms.initiatorPremium) * price k x) ↔ _
  rw [enforced]
  exact collateral_covers_iff k p.terms

end Platform

/-- The certified terms with a collateral of twenty: a rate of one hundred and
premiums of one quarter. -/
def securedTerms : Terms :=
  ⟨100, 20, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The sample locks, a participant whose candidate secret is zero, and the
collateral collected as posted. -/
def ideal : Platform := ⟨sampleLocks, 0, securedTerms, securedTerms.collateral⟩

/-- The same with nothing collected. -/
def unsecured : Platform := ⟨sampleLocks, 0, securedTerms, 0⟩

/-- On the market whose price moves by a fifth either way, the posted
collateral covers the lowest price, and with nothing collected walking away
after two falls beats completing. -/
theorem unsecured_walks :
    securedTerms.rate - (1 + securedTerms.initiatorPremium) *
        (volatileMarket.start * volatileMarket.down * volatileMarket.down) ≤
        securedTerms.collateral ∧
      unsecured.complete (price volatileMarket (false, false)) < unsecured.walkAway := by
  refine ⟨?_, ?_⟩
  · show (100 : ℝ) - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) ≤ 20
    norm_num
  · show (1 + 1 / 4 : ℝ) * (100 * (4 / 5) * (4 / 5)) < 100 - 0
    norm_num

def premises : List (Premise Platform) := [
  ⟨"locks/same-hash",
    "The two locks are under the same hash, so a secret that opens one opens the other.",
    fun p => p.locks.target Chain.a = p.locks.target Chain.b⟩,
  ⟨"deadlines/participants-lock-expires-first",
    "The participant's lock expires no later than the initiator's. The two locks share one clock here; on two chains this needs clocks that agree well enough and time for a transaction to confirm, neither of which is modelled.",
    fun p => p.locks.deadline Chain.b ≤ p.locks.deadline Chain.a⟩,
  ⟨"hash/no-secret-before-it-is-shown",
    "The secret the participant can put forward before it has been shown one does not hash to the target of the initiator's lock. This stands for a hash that cannot be inverted; no hash function is modelled and no computational claim is made.",
    fun p => p.locks.hash p.forged ≠ p.locks.target Chain.a⟩,
  ⟨"collateral/collected-as-posted",
    "A participant that locked and was never shown the secret receives exactly the collateral posted. That the collateral is collected is an obligation on the contract.",
    fun p => p.collected = p.terms.collateral⟩]

def initiatorArgument : Argument Platform premises where
  name := "deployment/no-claim-on-the-initiators-lock-with-a-secret-not-shown"
  description := "In every state of the locks, a claim of the initiator's lock with the secret the participant can put forward is refused. Nothing about the other lock, the deadlines or the collateral is needed."
  dependencies := ["hash/no-secret-before-it-is-shown"]
  known := by simp [premises]
  conclusion p := ∀ s : Escrow ℕ, (tryClaim p.locks s Chain.a p.forged).2 = false
  proof p evidence := by
    have closed : p.locks.hash p.forged ≠ p.locks.target Chain.a :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact fun s => forged_refused p.locks p.forged closed s

def publicArgument : Argument Platform premises where
  name := "deployment/the-secret-that-took-one-lock-is-public-and-opens-the-other"
  description := "After every client program, adaptive or randomised, if the participant's lock has been claimed then the secret that took it is public, and it claims the initiator's lock for as long as that lock is held and its deadline has not passed. The order of the deadlines is not needed."
  dependencies := ["locks/same-hash"]
  known := by simp [premises]
  conclusion p := ∀ (X : Type) (client : Protocol.Program (api ℕ) X),
    ∀ out ∈ (client.run (service p.locks)).support,
      out.1.status Chain.b = Status.claimed →
      ∃ x, out.1.opened Chain.b = some x ∧
        (out.1.status Chain.a = Status.held → out.1.clock < p.locks.deadline Chain.a →
          (tryClaim p.locks out.1 Chain.a x).1.status Chain.a = Status.claimed)
  proof p evidence := by
    have shared : p.locks.target Chain.a = p.locks.target Chain.b :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    exact fun X client => every_client_atomic p.locks client shared

def atomicArgument : Argument Platform premises where
  name := "deployment/the-initiators-claim-enables-the-participants-claim"
  description := "In every state in which the initiator's lock is held, if a claim of the participant's lock is accepted then a claim of the initiator's lock with the same secret is accepted in the state that results. The participant is never left without time to use the secret."
  dependencies := ["locks/same-hash", "deadlines/participants-lock-expires-first"]
  known := by simp [premises]
  conclusion p := ∀ (s : Escrow ℕ) (x : ℕ), s.status Chain.a = Status.held →
    (tryClaim p.locks s Chain.b x).2 = true →
    (tryClaim p.locks (tryClaim p.locks s Chain.b x).1 Chain.a x).2 = true
  proof p evidence := by
    have shared : p.locks.target Chain.a = p.locks.target Chain.b :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have ordered : p.locks.deadline Chain.b ≤ p.locks.deadline Chain.a :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact fun s x held accepted => claim_follows p.locks shared ordered s x held accepted

def collateralArgument : Argument Platform premises where
  name := "deployment/posted-collateral-keeps-the-initiator-from-walking-away"
  description := "For every market, the initiator does at least as well completing as walking away on every price path exactly when the collateral posted is at least the rate less its premium on the lowest price. Nothing about the locks is needed."
  dependencies := ["collateral/collected-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ k : Market, (∀ x, p.walkAway ≤ p.complete (price k x)) ↔
    p.terms.rate - (1 + p.terms.initiatorPremium) * (k.start * k.down * k.down) ≤
      p.terms.collateral
  proof p evidence := by
    have enforced : p.collected = p.terms.collateral :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    exact fun k => p.completes_iff enforced k

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/locks-under-different-hashes-leave-the-initiator-with-both-tokens",
      "With the initiator's lock under a different hash, the initiator takes the participant's token, the same secret is refused on the initiator's lock, and that lock is refunded after its deadline. The premise that the locks share a hash is not redundant.",
      standing mismatchedLocks keepBothRequests = (Status.refunded, Status.claimed),
      mismatched_keeps_both⟩,
    ⟨"boundary/an-initiators-lock-that-expires-first-leaves-the-initiator-with-both-tokens",
      "With the initiator's lock expiring first, the initiator has its own lock refunded and then takes the participant's token. The premise on the order of the deadlines is not redundant.",
      standing reversedLocks refundThenTakeRequests = (Status.refunded, Status.claimed),
      reversed_keeps_both⟩,
    ⟨"boundary/a-secret-the-participant-can-find-takes-the-initiators-tokens",
      "If the participant can put forward a secret that hashes to the target, it claims the initiator's lock having locked nothing. The premise on the hash is not redundant.",
      standing sampleLocks (forgeRequests 7) = (Status.claimed, Status.empty),
      found_secret_takes⟩,
    ⟨"boundary/collateral-that-is-not-collected-makes-walking-away-pay",
      "With a rate of one hundred, a posted collateral of twenty and a price that moves by a fifth either way, the posted collateral covers the lowest price; with nothing collected, walking away after two falls is strictly better for the initiator than completing. The premise on the collateral is not redundant.",
      securedTerms.rate - (1 + securedTerms.initiatorPremium) *
          (volatileMarket.start * volatileMarket.down * volatileMarket.down) ≤
          securedTerms.collateral ∧
        unsecured.complete (price volatileMarket (false, false)) < unsecured.walkAway,
      unsecured_walks⟩]
  arguments := [initiatorArgument, publicArgument, atomicArgument, collateralArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sample_shared
    · exact sample_ordered
    · exact sample_closed
    · rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def locksPackage : AssumptionPackage premises :=
  ⟨"sound-locks",
    "The two locks are under the same hash and the participant's expires first.",
    ["locks/same-hash", "deadlines/participants-lock-expires-first"], by decide,
    by simp [premises]⟩

def hashPackage : AssumptionPackage premises :=
  ⟨"one-way-hash", "Nobody produces the secret before it is shown.",
    ["hash/no-secret-before-it-is-shown"], by decide, by simp [premises]⟩

def collateralPackage : AssumptionPackage premises :=
  ⟨"enforced-collateral", "The collateral posted is collected when it is forfeited.",
    ["collateral/collected-as-posted"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [locksPackage, hashPackage, collateralPackage], by decide⟩

end
end Dovetail.Examples.TimelockSwap
