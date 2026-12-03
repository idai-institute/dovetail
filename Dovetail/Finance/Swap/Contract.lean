import Dovetail.Finance.Swap.Payoff
import Dovetail.Protocol.Invariant
import Mathlib.Tactic.SplitIfs

/-! The hashed timelock as a component.

`Payoff` and `Arena` take the contract's rules for granted: they are written
into the payoffs. Here the two locks of a swap are a service with an interface,
and a client program sees only replies. Lock `a` holds the initiator's tokens
and lock `b` the participant's. Each has a hash it is locked under and a
deadline. The calls are: fund a lock, claim it with a secret, refund it, let
time pass, and look at the public state.

* A lock can be funded while it is empty and its deadline has not passed.
* A claim succeeds while the lock is held, its deadline has not passed, and the
  secret hashes to the lock's target. The secret is then public.
* A refund succeeds while the lock is held and its deadline has passed.
* Anything else changes nothing.

`Safe` is the invariant, and it holds after every client program, however
adaptive or randomised: a claimed lock has a public secret that hashes to its
target, and a refunded lock is past its deadline. Consequences:

* if both locks have the same target and lock `b` has been claimed, the secret
  that took it is public and opens lock `a` for as long as that lock is held
  and its deadline has not passed;
* a lock that has been claimed or refunded stays so, whatever is called next,
  so the tokens leave a lock at most once;
* a claim never succeeds at or after the deadline, and a refund never before.

The outcomes of `Payoff` are recovered from runs of request lists on an
instance: funding both locks and claiming both gives the completed swap;
funding both and waiting gives two refunds; a claim after the deadline, or with
the wrong secret, changes nothing.

That nobody can produce a secret for a hash without having been told it is not
a property of this service. It is an assumption about the hash, as is the
ordering of the two deadlines, which a swap needs and the service does not
impose. Fees and the time a transaction takes to confirm are not modelled. -/
namespace Dovetail.Finance.Swap
open Dovetail.Protocol

/-- The two locks: `a` holds the initiator's tokens and `b` the participant's. -/
inductive Chain where
  | a
  | b
  deriving DecidableEq

/-- Where a lock stands. -/
inductive Status where
  | empty
  | held
  | claimed
  | refunded
  deriving DecidableEq

/-- The fixed terms of the two locks. -/
structure Locks (Secret Hash : Type) where
  hash : Secret → Hash
  target : Chain → Hash
  deadline : Chain → ℕ

/-- The public state: the time, where each lock stands, and the secret each was
claimed with. -/
structure Escrow (Secret : Type) where
  clock : ℕ
  status : Chain → Status
  opened : Chain → Option Secret

/-- Both locks empty at time zero. -/
def Escrow.start (Secret : Type) : Escrow Secret := ⟨0, fun _ => Status.empty, fun _ => none⟩

/-- The calls of the component. -/
inductive Ask (Secret : Type) where
  | fund (c : Chain)
  | claim (c : Chain) (secret : Secret)
  | refund (c : Chain)
  | wait
  | look

abbrev api (Secret : Type) : Interface where
  Call := Ask Secret
  Reply
    | .fund _ => Bool
    | .claim _ _ => Bool
    | .refund _ => Bool
    | .wait => Unit
    | .look => Escrow Secret

variable {Secret Hash : Type}

/-- Fund a lock that is empty and whose deadline has not passed. -/
def tryFund (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain) : Escrow Secret × Bool :=
  if s.status c = Status.empty ∧ s.clock < L.deadline c then
    ({ s with status := Function.update s.status c Status.held }, true)
  else (s, false)

/-- Claim a held lock before its deadline with a secret that hashes to its target. -/
def tryClaim [DecidableEq Hash] (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain)
    (x : Secret) :
    Escrow Secret × Bool :=
  if s.status c = Status.held ∧ s.clock < L.deadline c ∧ L.hash x = L.target c then
    ({ s with status := Function.update s.status c Status.claimed,
              opened := Function.update s.opened c (some x) }, true)
  else (s, false)

/-- Refund a held lock once its deadline has passed. -/
def tryRefund (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain) : Escrow Secret × Bool :=
  if s.status c = Status.held ∧ L.deadline c ≤ s.clock then
    ({ s with status := Function.update s.status c Status.refunded }, true)
  else (s, false)

/-- The handler. -/
def handle [DecidableEq Hash] (L : Locks Secret Hash) (r : Ask Secret) (s : Escrow Secret) :
    Escrow Secret × (api Secret).Reply r :=
  match r with
  | .fund c => tryFund L s c
  | .claim c x => tryClaim L s c x
  | .refund c => tryRefund L s c
  | .wait => ({ s with clock := s.clock + 1 }, ())
  | .look => (s, s)

noncomputable abbrev service [DecidableEq Hash] (L : Locks Secret Hash) : Service (api Secret) :=
  Service.deterministic (Escrow.start Secret) (handle L)

/-- The invariant: a claimed lock has a public secret that hashes to its
target, and a refunded lock is past its deadline. -/
structure Safe (L : Locks Secret Hash) (s : Escrow Secret) : Prop where
  opened : ∀ c, s.status c = Status.claimed →
    ∃ x, s.opened c = some x ∧ L.hash x = L.target c
  expired : ∀ c, s.status c = Status.refunded → L.deadline c ≤ s.clock

/-- For any pair of locks, the escrow with both locks empty satisfies the safety invariant. -/
theorem start_safe (L : Locks Secret Hash) : Safe L (Escrow.start Secret) := by
  refine ⟨?_, ?_⟩
  · intro c taken
    have clash : Status.empty = Status.claimed := taken
    exact absurd clash (by decide)
  · intro c back
    have clash : Status.empty = Status.refunded := back
    exact absurd clash (by decide)

/-- Funding either lock, whether or not the call succeeds, preserves the safety invariant. -/
theorem tryFund_safe (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain)
    (h : Safe L s) : Safe L (tryFund L s c).1 := by
  unfold tryFund
  split_ifs with accept
  · refine ⟨?_, ?_⟩
    · intro c' taken
      have moved : Function.update s.status c Status.held c' = Status.claimed := taken
      by_cases same : c' = c
      · rw [same, Function.update_self] at moved
        exact absurd moved (by decide)
      · rw [Function.update_of_ne same] at moved
        exact h.opened c' moved
    · intro c' back
      have moved : Function.update s.status c Status.held c' = Status.refunded := back
      by_cases same : c' = c
      · rw [same, Function.update_self] at moved
        exact absurd moved (by decide)
      · rw [Function.update_of_ne same] at moved
        exact h.expired c' moved
  · exact h

/-- A claim on either lock with any secret, whether or not the call succeeds, preserves the
safety invariant. -/
theorem tryClaim_safe [DecidableEq Hash] (L : Locks Secret Hash) (s : Escrow Secret)
    (c : Chain) (x : Secret)
    (h : Safe L s) : Safe L (tryClaim L s c x).1 := by
  unfold tryClaim
  split_ifs with accept
  · refine ⟨?_, ?_⟩
    · intro c' taken
      by_cases same : c' = c
      · refine ⟨x, ?_, ?_⟩
        · show Function.update s.opened c (some x) c' = some x
          rw [same, Function.update_self]
        · rw [same]
          exact accept.2.2
      · have moved : Function.update s.status c Status.claimed c' = Status.claimed := taken
        rw [Function.update_of_ne same] at moved
        obtain ⟨y, known, opens⟩ := h.opened c' moved
        refine ⟨y, ?_, opens⟩
        show Function.update s.opened c (some x) c' = some y
        rw [Function.update_of_ne same]
        exact known
    · intro c' back
      have moved : Function.update s.status c Status.claimed c' = Status.refunded := back
      by_cases same : c' = c
      · rw [same, Function.update_self] at moved
        exact absurd moved (by decide)
      · rw [Function.update_of_ne same] at moved
        exact h.expired c' moved
  · exact h

/-- A refund of either lock, whether or not the call succeeds, preserves the safety invariant. -/
theorem tryRefund_safe (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain)
    (h : Safe L s) : Safe L (tryRefund L s c).1 := by
  unfold tryRefund
  split_ifs with accept
  · refine ⟨?_, ?_⟩
    · intro c' taken
      have moved : Function.update s.status c Status.refunded c' = Status.claimed := taken
      by_cases same : c' = c
      · rw [same, Function.update_self] at moved
        exact absurd moved (by decide)
      · rw [Function.update_of_ne same] at moved
        exact h.opened c' moved
    · intro c' back
      have moved : Function.update s.status c Status.refunded c' = Status.refunded := back
      by_cases same : c' = c
      · show L.deadline c' ≤ s.clock
        rw [same]
        exact accept.2
      · rw [Function.update_of_ne same] at moved
        exact h.expired c' moved
  · exact h

/-- Every call preserves the invariant. -/
theorem handle_safe [DecidableEq Hash] (L : Locks Secret Hash) (r : Ask Secret) (s : Escrow Secret)
    (h : Safe L s) : Safe L (handle L r s).1 := by
  cases r with
  | fund c => exact tryFund_safe L s c h
  | claim c x => exact tryClaim_safe L s c x h
  | refund c => exact tryRefund_safe L s c h
  | wait =>
    refine ⟨?_, ?_⟩
    · intro c taken
      exact h.opened c taken
    · intro c back
      exact Nat.le_succ_of_le (h.expired c back)
  | look => exact h

/-- The invariant holds after every client program, however adaptive or randomised. -/
theorem every_client_safe [DecidableEq Hash] (L : Locks Secret Hash) {X : Type}
    (client : Program (api Secret) X) :
    ∀ out ∈ (client.run (service L)).support, Safe L out.1 := by
  refine Program.run_invariant (service L) (Safe L) ?_ ?_ client
  · intro s hs
    have eq : s = Escrow.start Secret := by simpa [service, Service.deterministic] using hs
    rw [eq]
    exact start_safe L
  · intro c s hs out ho
    have eq : out = handle L c s := by simpa [service, Service.deterministic] using ho
    rw [eq]
    exact handle_safe L c s hs

/-- A claim succeeds only on a held lock, before its deadline, with a secret
that hashes to its target. This holds in every state. -/
theorem claim_needs [DecidableEq Hash] (L : Locks Secret Hash) (s : Escrow Secret)
    (c : Chain) (x : Secret)
    (accepted : (tryClaim L s c x).2 = true) :
    s.status c = Status.held ∧ s.clock < L.deadline c ∧ L.hash x = L.target c := by
  unfold tryClaim at accepted
  split_ifs at accepted with accept
  exact accept

/-- A refund succeeds only on a held lock whose deadline has passed. -/
theorem refund_needs (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain)
    (accepted : (tryRefund L s c).2 = true) :
    s.status c = Status.held ∧ L.deadline c ≤ s.clock := by
  unfold tryRefund at accepted
  split_ifs at accepted with accept
  exact accept

/-- A held lock can be claimed before its deadline by anyone who has a secret
that hashes to its target. -/
theorem claim_enabled [DecidableEq Hash] (L : Locks Secret Hash) (s : Escrow Secret)
    (c : Chain) (x : Secret)
    (held : s.status c = Status.held) (early : s.clock < L.deadline c)
    (opens : L.hash x = L.target c) :
    (tryClaim L s c x).1.status c = Status.claimed ∧ (tryClaim L s c x).2 = true := by
  have accept : s.status c = Status.held ∧ s.clock < L.deadline c ∧
      L.hash x = L.target c := ⟨held, early, opens⟩
  unfold tryClaim
  split_ifs
  exact ⟨Function.update_self c Status.claimed s.status, rfl⟩

/-- A held lock can be refunded once its deadline has passed. -/
theorem refund_enabled (L : Locks Secret Hash) (s : Escrow Secret) (c : Chain)
    (held : s.status c = Status.held) (late : L.deadline c ≤ s.clock) :
    (tryRefund L s c).1.status c = Status.refunded ∧ (tryRefund L s c).2 = true := by
  have accept : s.status c = Status.held ∧ L.deadline c ≤ s.clock := ⟨held, late⟩
  unfold tryRefund
  split_ifs
  exact ⟨Function.update_self c Status.refunded s.status, rfl⟩

/-- A lock that has been claimed or refunded stays as it is, whatever is called
next: the tokens leave a lock at most once. -/
theorem settled_stays [DecidableEq Hash] (L : Locks Secret Hash) (r : Ask Secret)
    (s : Escrow Secret) (c : Chain)
    (settled : s.status c = Status.claimed ∨ s.status c = Status.refunded) :
    (handle L r s).1.status c = s.status c := by
  cases r with
  | fund c' =>
    show (tryFund L s c').1.status c = s.status c
    unfold tryFund
    split_ifs with accept
    · have apart : c ≠ c' := by
        intro same
        rw [same] at settled
        rcases settled with h | h
        · rw [accept.1] at h
          exact absurd h (by decide)
        · rw [accept.1] at h
          exact absurd h (by decide)
      show Function.update s.status c' Status.held c = s.status c
      rw [Function.update_of_ne apart]
    · rfl
  | claim c' x =>
    show (tryClaim L s c' x).1.status c = s.status c
    unfold tryClaim
    split_ifs with accept
    · have apart : c ≠ c' := by
        intro same
        rw [same] at settled
        rcases settled with h | h
        · rw [accept.1] at h
          exact absurd h (by decide)
        · rw [accept.1] at h
          exact absurd h (by decide)
      show Function.update s.status c' Status.claimed c = s.status c
      rw [Function.update_of_ne apart]
    · rfl
  | refund c' =>
    show (tryRefund L s c').1.status c = s.status c
    unfold tryRefund
    split_ifs with accept
    · have apart : c ≠ c' := by
        intro same
        rw [same] at settled
        rcases settled with h | h
        · rw [accept.1] at h
          exact absurd h (by decide)
        · rw [accept.1] at h
          exact absurd h (by decide)
      show Function.update s.status c' Status.refunded c = s.status c
      rw [Function.update_of_ne apart]
    · rfl
  | wait => rfl
  | look => rfl

/-- If both locks have the same target, the secret that took lock `b` hashes
to the target of lock `a`. -/
theorem secret_travels (L : Locks Secret Hash) (s : Escrow Secret) (h : Safe L s)
    (shared : L.target Chain.a = L.target Chain.b)
    (taken : s.status Chain.b = Status.claimed) :
    ∃ x, s.opened Chain.b = some x ∧ L.hash x = L.target Chain.a := by
  obtain ⟨x, known, opens⟩ := h.opened Chain.b taken
  exact ⟨x, known, opens.trans shared.symm⟩

/-- Atomicity for every client program. Whatever a client has done, if both
locks have the same target and lock `b` has been claimed, then a secret is
public with which lock `a` can be claimed for as long as it is held and its
deadline has not passed. -/
theorem every_client_atomic [DecidableEq Hash] (L : Locks Secret Hash) {X : Type}
    (client : Program (api Secret) X)
    (shared : L.target Chain.a = L.target Chain.b) :
    ∀ out ∈ (client.run (service L)).support,
      out.1.status Chain.b = Status.claimed →
      ∃ x, out.1.opened Chain.b = some x ∧
        (out.1.status Chain.a = Status.held → out.1.clock < L.deadline Chain.a →
          (tryClaim L out.1 Chain.a x).1.status Chain.a = Status.claimed) := by
  intro out possible taken
  obtain ⟨x, known, opens⟩ :=
    secret_travels L out.1 (every_client_safe L client out possible) shared taken
  exact ⟨x, known, fun held early => (claim_enabled L out.1 Chain.a x held early opens).1⟩

/-- The state after a list of requests. -/
def afterRequests [DecidableEq Hash] (L : Locks Secret Hash) (requests : List (Ask Secret)) :
    Escrow Secret :=
  requests.foldl (fun s r => (handle L r s).1) (Escrow.start Secret)

/-- Running a list of requests as a client program gives that state. -/
theorem requests_run [DecidableEq Hash] (L : Locks Secret Hash) (requests : List (Ask Secret)) :
    (Program.requests (I := api Secret) requests).run (service L) =
      PMF.pure (afterRequests L requests, ()) := by
  show (PMF.pure (Escrow.start Secret)).bind
    (fun s => (Program.requests (I := api Secret) requests).eval (service L) s) = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := api Secret) (Escrow.start Secret) (handle L) requests
    (Escrow.start Secret)

/-- The outcome of a swap read off the locks: whether the participant's lock
was funded, whether it was claimed, and whether the initiator's was claimed. -/
def outcomeOfEscrow (s : Escrow Secret) : Outcome :=
  ⟨decide (s.status Chain.b ≠ Status.empty), decide (s.status Chain.b = Status.claimed),
    decide (s.status Chain.a = Status.claimed)⟩

/-- The three facts of an outcome. -/
def phases (o : Outcome) : Bool × Bool × Bool := (o.locked, o.revealed, o.claimed)

/-- An instance: secrets and hashes are numbers, the hash is the identity, both
locks have target seven, and the deadlines are two for lock `b` and four for
lock `a`. -/
def sampleLocks : Locks ℕ ℕ :=
  ⟨id, fun _ => 7, fun c => match c with
    | Chain.a => 4
    | Chain.b => 2⟩

/-- Both locks funded, then both claimed with the secret. -/
def completeRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.claim Chain.b 7, Ask.claim Chain.a 7]

/-- Both locks funded, and nothing but refunds after the deadlines. -/
def abandonRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.wait, Ask.wait, Ask.refund Chain.b, Ask.wait,
    Ask.wait, Ask.refund Chain.a]

/-- Only the initiator's lock funded, and refunded after its deadline. -/
def declineRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.wait, Ask.wait, Ask.wait, Ask.wait, Ask.refund Chain.a]

/-- A claim of the participant's lock at its deadline. -/
def lateRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.wait, Ask.wait, Ask.claim Chain.b 7]

/-- A claim of the participant's lock with the wrong secret. -/
def wrongRequests : List (Ask ℕ) :=
  [Ask.fund Chain.a, Ask.fund Chain.b, Ask.claim Chain.b 5]

/-- The outcomes of `Payoff` recovered from the component, on the instance. -/
theorem request_outcomes :
    phases (outcomeOfEscrow (afterRequests sampleLocks completeRequests)) = phases completed ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks abandonRequests)) = phases abandoned ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks declineRequests)) = phases declined ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks lateRequests)) = phases abandoned ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks wrongRequests)) = phases abandoned := by
  decide +kernel

/-- On the instance, walking away ends with both locks refunded, and a late or
wrong claim leaves the participant's lock held. -/
theorem request_statuses :
    ((afterRequests sampleLocks abandonRequests).status Chain.a,
        (afterRequests sampleLocks abandonRequests).status Chain.b) =
        (Status.refunded, Status.refunded) ∧
      (afterRequests sampleLocks lateRequests).status Chain.b = Status.held ∧
      (afterRequests sampleLocks wrongRequests).status Chain.b = Status.held := by
  decide +kernel

end Dovetail.Finance.Swap
