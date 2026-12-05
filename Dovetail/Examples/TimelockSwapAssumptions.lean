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

A fifth premise is about the terms with a pledge from the participant: what
the initiator receives of the pledge when the participant does not lock is the
pledge posted.

* With the pledge collected as posted, the participant does at least as well
  locking as not after either first price move, against an initiator that
  completes, exactly when the pledge posted covers the expected price after a
  rise less its premium rate.
* With the collateral and the pledge both collected as posted, and both at
  those levels, each decision of completing is right.

A fifth deployment shows that this premise is not redundant: at a rate of
ninety-two with a pledge of five posted and nothing taken, the participant
does better keeping its token after a rise.

The payoffs of two swaps are also given in rational numbers, for the demo to
run, with a proof that they are the model's payoffs.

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

/-- With the two locks under different hashes, the initiator takes the participant's token, the
participant's claim on the initiator's lock fails, and the initiator refunds its own lock after
the deadline: the initiator ends with both. -/
theorem mismatched_keeps_both :
    standing mismatchedLocks keepBothRequests = (Status.refunded, Status.claimed) := by
  decide +kernel

/-- With the initiator's lock expiring first, the initiator refunds its own lock after its
deadline and then claims the participant's token: the initiator ends with both. -/
theorem reversed_keeps_both :
    standing reversedLocks refundThenTakeRequests = (Status.refunded, Status.claimed) := by
  decide +kernel

/-- On the sample locks, a participant that has locked nothing and can put forward the secret
takes the initiator's tokens: the initiator's lock ends claimed and the participant's empty. -/
theorem found_secret_takes :
    standing sampleLocks (forgeRequests 7) = (Status.claimed, Status.empty) := by
  decide +kernel

/-- The two sample locks are under the same target. -/
theorem sample_shared : sampleLocks.target Chain.a = sampleLocks.target Chain.b := rfl

/-- On the sample locks the participant's lock expires no later than the initiator's. -/
theorem sample_ordered : sampleLocks.deadline Chain.b ≤ sampleLocks.deadline Chain.a := by
  decide +kernel

/-- On the sample locks the value zero does not hash to the target of the initiator's lock, so it
does not open that lock. -/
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

/-- The three ways a swap ends under the plans considered here. -/
inductive Ending where
  | completed
  | abandoned
  | declined

/-- A swap in rational numbers, for the demo: the rate, what is in fact
collected of the collateral and of the pledge, and the two premiums. -/
structure Deal where
  rate : ℚ
  collateral : ℚ
  pledge : ℚ
  initiatorPremium : ℚ
  participantPremium : ℚ

namespace Deal

/-- What the initiator ends with at a final price. -/
def initiator (d : Deal) (P : ℚ) : Ending → ℚ
  | Ending.completed => (1 + d.initiatorPremium) * P
  | Ending.abandoned => d.rate - d.collateral
  | Ending.declined => d.rate + d.pledge

/-- What the participant ends with at a final price. -/
def participant (d : Deal) (P : ℚ) : Ending → ℚ
  | Ending.completed => (1 + d.participantPremium) * d.rate
  | Ending.abandoned => P + d.collateral
  | Ending.declined => P - d.pledge

end Deal

/-- The second instance's terms. -/
def originalDeal : Deal := ⟨100, 0, 0, 1 / 4, 1 / 4⟩

/-- The terms at ninety-two, with the collateral and the pledge collected. -/
def settledDeal : Deal := ⟨92, 12, 5, 1 / 4, 1 / 4⟩

/-- The same with the pledge posted and not collected. -/
def unpledgedDeal : Deal := ⟨92, 12, 0, 1 / 4, 1 / 4⟩

/-- The final prices on the four price paths of the second instance's market,
each with chance one quarter, and how the plan with walking away ends on each. -/
def volatilePaths : List (ℚ × Ending) :=
  [(144, Ending.completed), (96, Ending.completed), (96, Ending.completed),
    (64, Ending.abandoned)]

/-- The same paths when the swap completes on each. -/
def completedPaths : List (ℚ × Ending) := volatilePaths.map fun x => (x.1, Ending.completed)

/-- The expectation of a quantity over four equally likely paths. -/
def expectedOver (f : ℚ → Ending → ℚ) (paths : List (ℚ × Ending)) : ℚ :=
  (paths.map fun x => f x.1 x.2 / 4).sum

/-- What keeping its token is worth to the participant after a first rise, in
expectation over the second move. -/
def keepAfterRise (d : Deal) : ℚ :=
  (d.participant 144 Ending.declined + d.participant 96 Ending.declined) / 2

/-- The figures the demo prints: under the plan with walking away the
initiator's gain is thirty and the participant ends with 109.75; completing on
every path at ninety-two gives thirty-three and one hundred and fifteen. -/
theorem demo_figures :
    expectedOver (fun P e => originalDeal.initiator P e - originalDeal.rate)
        volatilePaths = 30 ∧
      expectedOver originalDeal.participant volatilePaths = 439 / 4 ∧
      expectedOver (fun P e => settledDeal.initiator P e - settledDeal.rate)
        completedPaths = 33 ∧
      expectedOver settledDeal.participant completedPaths = 115 ∧
      keepAfterRise settledDeal = 115 ∧ keepAfterRise unpledgedDeal = 120 := by
  decide +kernel

/-- The second instance with a participant's premium of three tenths. -/
def keenDeal : Deal := ⟨100, 0, 0, 1 / 4, 3 / 10⟩

/-- A rate of ninety-four with a collateral of fourteen and no pledge. -/
def keenSecuredDeal : Deal := ⟨94, 14, 0, 1 / 4, 3 / 10⟩

/-- Further figures the demo prints. With a participant's premium of three
tenths, the plan with walking away gives a gain of thirty and a payoff of
113.5; completing on every path at ninety-four with a collateral alone gives
thirty-one and 122.2, and after a rise locking is worth more than the 120 of
keeping, with no pledge. -/
theorem keen_figures :
    expectedOver (fun P e => keenDeal.initiator P e - keenDeal.rate) volatilePaths = 30 ∧
      expectedOver keenDeal.participant volatilePaths = 227 / 2 ∧
      expectedOver (fun P e => keenSecuredDeal.initiator P e - keenSecuredDeal.rate)
        completedPaths = 31 ∧
      expectedOver keenSecuredDeal.participant completedPaths = 611 / 5 ∧
      keepAfterRise keenSecuredDeal = 120 ∧
      keepAfterRise keenSecuredDeal < keenSecuredDeal.participant 144 Ending.completed := by
  decide +kernel

noncomputable section

/-- The outcome of the model for an ending. -/
def Ending.outcome : Ending → Outcome
  | Ending.completed => Finance.Swap.completed
  | Ending.abandoned => Finance.Swap.abandoned
  | Ending.declined => Finance.Swap.declined

/-- The initiator's rational payoff is the model's, with no cost of waiting. -/
theorem Deal.initiator_cast (d : Deal) (t : Terms) (f : Frictions)
    (rate : (d.rate : ℝ) = t.rate) (collateral : (d.collateral : ℝ) = t.collateral)
    (pledge : (d.pledge : ℝ) = f.pledge)
    (premium : (d.initiatorPremium : ℝ) = t.initiatorPremium) (prompt : f.refund = 1)
    (P : ℚ) (e : Ending) :
    ((d.initiator P e : ℚ) : ℝ) = initiatorNet t f (P : ℝ) e.outcome := by
  cases e with
  | completed =>
    show (((1 + d.initiatorPremium) * P : ℚ) : ℝ) = initiatorNet t f (P : ℝ) completed
    rw [initiatorNet_completed, Rat.cast_mul, Rat.cast_add, Rat.cast_one, premium]
  | abandoned =>
    show ((d.rate - d.collateral : ℚ) : ℝ) = initiatorNet t f (P : ℝ) abandoned
    rw [initiatorNet_abandoned, prompt, one_mul, Rat.cast_sub, rate, collateral]
  | declined =>
    show ((d.rate + d.pledge : ℚ) : ℝ) = initiatorNet t f (P : ℝ) declined
    rw [initiatorNet_declined, prompt, one_mul, Rat.cast_add, rate, pledge]

/-- The participant's rational payoff is the model's, with no cost of waiting. -/
theorem Deal.participant_cast (d : Deal) (t : Terms) (f : Frictions)
    (rate : (d.rate : ℝ) = t.rate) (collateral : (d.collateral : ℝ) = t.collateral)
    (pledge : (d.pledge : ℝ) = f.pledge)
    (premium : (d.participantPremium : ℝ) = t.participantPremium) (prompt : f.refund = 1)
    (P : ℚ) (e : Ending) :
    ((d.participant P e : ℚ) : ℝ) = participantNet t f (P : ℝ) e.outcome := by
  cases e with
  | completed =>
    show (((1 + d.participantPremium) * d.rate : ℚ) : ℝ) =
      participantNet t f (P : ℝ) completed
    rw [participantNet_completed, Rat.cast_mul, Rat.cast_add, Rat.cast_one, premium, rate]
  | abandoned =>
    show ((P + d.collateral : ℚ) : ℝ) = participantNet t f (P : ℝ) abandoned
    rw [participantNet_abandoned, prompt, one_mul, Rat.cast_add, collateral]
  | declined =>
    show ((P - d.pledge : ℚ) : ℝ) = participantNet t f (P : ℝ) declined
    rw [participantNet_declined, Rat.cast_sub, pledge]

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
  /-- The pledge the participant posts. -/
  pledge : ℝ
  /-- What the initiator receives of the pledge when the participant does not lock. -/
  taken : ℝ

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

/-- What not locking is worth to the participant after a first price move, in
expectation over the second: the expected final price less what is taken of its
pledge. -/
def keeps (p : Platform) (k : Market) (rise : Bool) : ℝ :=
  k.start * factor k rise * drift k - p.taken

/-- What the participant ends with when the swap completes. -/
def locksFor (p : Platform) : ℝ := (1 + p.terms.participantPremium) * p.terms.rate

/-- With the pledge collected as posted these are the model's payoffs. -/
theorem keeps_eq (p : Platform) (enforced : p.taken = p.pledge) (nonneg : 0 ≤ p.pledge)
    (k : Market) (rise : Bool) :
    p.keeps k rise =
      k.chance * participantNet p.terms (pledged p.pledge nonneg) (price k (rise, true))
          declined +
        (1 - k.chance) * participantNet p.terms (pledged p.pledge nonneg)
          (price k (rise, false)) declined := by
  rw [declined_expected]
  show k.start * factor k rise * drift k - p.taken =
    k.start * factor k rise * drift k - p.pledge
  rw [enforced]

/-- With the pledge collected as posted, the participant does at least as well
locking as not after either first price move, against an initiator that
completes, exactly when the pledge posted covers the expected price after a
rise less its premium rate. -/
theorem locks_iff (p : Platform) (enforced : p.taken = p.pledge) (k : Market) :
    (∀ rise : Bool, p.keeps k rise ≤ p.locksFor) ↔
      k.start * k.up * drift k - (1 + p.terms.participantPremium) * p.terms.rate ≤
        p.pledge := by
  constructor
  · intro covers
    have highest : k.start * k.up * drift k - p.taken ≤
        (1 + p.terms.participantPremium) * p.terms.rate := covers true
    rw [enforced] at highest
    linarith [highest]
  · intro enough rise
    have lower : k.start * factor k rise ≤ k.start * k.up :=
      mul_le_mul_of_nonneg_left (factor_le k rise) k.start_pos.le
    have scaled := mul_le_mul_of_nonneg_right lower (drift_ge_zero k)
    show k.start * factor k rise * drift k - p.taken ≤
      (1 + p.terms.participantPremium) * p.terms.rate
    rw [enforced]
    linarith [scaled, enough]

/-- With the collateral and the pledge both collected as posted and both at
their least levels, each decision of completing is right. -/
theorem both_right (p : Platform) (collateralEnforced : p.collected = p.terms.collateral)
    (pledgeEnforced : p.taken = p.pledge) (k : Market)
    (collateral : p.terms.rate - (1 + p.terms.initiatorPremium) *
      (k.start * k.down * k.down) ≤ p.terms.collateral)
    (pledge : k.start * k.up * drift k - (1 + p.terms.participantPremium) * p.terms.rate ≤
      p.pledge) :
    (∀ x, p.walkAway ≤ p.complete (price k x)) ∧ ∀ rise : Bool, p.keeps k rise ≤ p.locksFor :=
  ⟨(p.completes_iff collateralEnforced k).mpr collateral,
    (p.locks_iff pledgeEnforced k).mpr pledge⟩

end Platform

/-- The certified terms with a collateral of twenty: a rate of one hundred and
premiums of one quarter. -/
def securedTerms : Terms :=
  ⟨100, 20, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The sample locks, a participant whose candidate secret is zero, and the
collateral collected as posted. -/
def ideal : Platform := ⟨sampleLocks, 0, securedTerms, securedTerms.collateral, 0, 0⟩

/-- The same with nothing collected. -/
def unsecured : Platform := ⟨sampleLocks, 0, securedTerms, 0, 0, 0⟩

/-- The terms at ninety-two with a pledge of five posted and nothing taken. -/
def unpledged : Platform := ⟨sampleLocks, 0, settledTerms, settledTerms.collateral, 5, 0⟩

/-- On the market whose price moves by a fifth either way, the posted pledge
covers the expected price after a rise, and with nothing taken the participant
does better keeping its token after a rise than locking. -/
theorem unpledged_keeps :
    volatileMarket.start * volatileMarket.up * drift volatileMarket -
        (1 + settledTerms.participantPremium) * settledTerms.rate ≤ unpledged.pledge ∧
      unpledged.locksFor < unpledged.keeps volatileMarket true := by
  refine ⟨?_, ?_⟩
  · show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) -
      (1 + 1 / 4) * 92 ≤ 5
    norm_num
  · show (1 + 1 / 4 : ℝ) * 92 <
      100 * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) - 0
    norm_num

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
    fun p => p.collected = p.terms.collateral⟩,
  ⟨"pledge/collected-as-posted",
    "A participant that does not lock gives up exactly the pledge it posted, to the initiator. That the pledge is held and paid over is an obligation on whoever holds it; in the published analysis of such a deposit the holder is a trusted contract watched by an oracle.",
    fun p => p.taken = p.pledge⟩]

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

def pledgeArgument : Argument Platform premises where
  name := "deployment/posted-pledge-keeps-the-participant-locking"
  description := "For every market, the participant does at least as well locking as not after either first price move, in expectation over the second and against an initiator that completes, exactly when the pledge posted is at least the expected price after a rise less its premium rate. Nothing about the locks or the collateral is needed."
  dependencies := ["pledge/collected-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ k : Market, (∀ rise : Bool, p.keeps k rise ≤ p.locksFor) ↔
    k.start * k.up * drift k - (1 + p.terms.participantPremium) * p.terms.rate ≤ p.pledge
  proof p evidence := by
    have enforced : p.taken = p.pledge :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact fun k => p.locks_iff enforced k

def completingArgument : Argument Platform premises where
  name := "deployment/posted-collateral-and-pledge-make-each-decision-of-completing-right"
  description := "For every market, if the collateral posted is at least the rate less the initiator's premium on the lowest price and the pledge posted is at least the expected price after a rise less the participant's premium rate, then the initiator does at least as well completing as walking away on every price path and the participant does at least as well locking as not after either first price move. Each decision is right given what is then known; this is not an equilibrium of an arena."
  dependencies := ["collateral/collected-as-posted", "pledge/collected-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ k : Market,
    p.terms.rate - (1 + p.terms.initiatorPremium) * (k.start * k.down * k.down) ≤
      p.terms.collateral →
    k.start * k.up * drift k - (1 + p.terms.participantPremium) * p.terms.rate ≤ p.pledge →
    (∀ x, p.walkAway ≤ p.complete (price k x)) ∧ ∀ rise : Bool, p.keeps k rise ≤ p.locksFor
  proof p evidence := by
    have collateralEnforced : p.collected = p.terms.collateral :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have pledgeEnforced : p.taken = p.pledge :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact fun k collateral pledge =>
      p.both_right collateralEnforced pledgeEnforced k collateral pledge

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
      unsecured_walks⟩,
    ⟨"boundary/a-pledge-that-is-not-collected-lets-the-participant-keep-its-token",
      "With a rate of ninety-two, a posted pledge of five and a price that moves by a fifth either way, the posted pledge covers the expected price after a rise; with nothing taken, the participant does strictly better keeping its token after a rise than locking. The premise on the pledge is not redundant.",
      volatileMarket.start * volatileMarket.up * drift volatileMarket -
          (1 + settledTerms.participantPremium) * settledTerms.rate ≤ unpledged.pledge ∧
        unpledged.locksFor < unpledged.keeps volatileMarket true,
      unpledged_keeps⟩]
  arguments := [initiatorArgument, publicArgument, atomicArgument, collateralArgument,
    pledgeArgument, completingArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact sample_shared
    · exact sample_ordered
    · exact sample_closed
    · rfl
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

def pledgePackage : AssumptionPackage premises :=
  ⟨"enforced-pledge", "The pledge posted is paid over when the participant does not lock.",
    ["pledge/collected-as-posted"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [locksPackage, hashPackage, collateralPackage, pledgePackage], by decide⟩

end
end Dovetail.Examples.TimelockSwap
