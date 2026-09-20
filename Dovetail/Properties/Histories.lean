import Dovetail.Prelude

/-! Relational history properties. A history is normalized into operation records
    with unique identifiers, invocation times, and optional responses. -/
namespace Dovetail.Properties

structure Operation (Id Client Input Output : Type*) where
  id : Id
  client : Client
  input : Input
  invoked : ℕ
  response : Option (ℕ × Output)

structure Completed (Id Client Input Output : Type*) where
  id : Id
  client : Client
  input : Input
  output : Output
  invoked : ℕ
  returned : ℕ

variable {Id Client Input Output : Type*}
abbrev Op := Operation Id Client Input Output
abbrev Done := Completed Id Client Input Output

/-- Timestamps are unique positions in an invocation/response event sequence, not
    coarse clock readings. Records are listed in invocation order. A sequential
    client must receive a response before issuing its next call. -/
def EventPositions (h : List (Op (Id := Id) (Client := Client) (Input := Input) (Output := Output))) : List ℕ :=
  h.flatMap fun o => o.invoked :: (o.response.toList.map Prod.fst)

def WellFormed (h : List (Op (Id := Id) (Client := Client) (Input := Input) (Output := Output))) : Prop :=
  (h.map Operation.id).Nodup ∧
  (∀ o ∈ h, ∀ t v, o.response = some (t, v) → o.invoked < t) ∧
  (EventPositions h).Nodup ∧
  h.Pairwise (fun a b => a.invoked < b.invoked ∧
    (a.client = b.client → ∃ t v, a.response = some (t, v) ∧ t < b.invoked))

/-- A completion retains every completed call and may complete or discard pending calls.
    New returns for pending calls occur after the observed prefix's end `endTime`. -/
def IsCompletion (endTime : ℕ)
    (h : List (Op (Id := Id) (Client := Client) (Input := Input) (Output := Output)))
    (c : List (Done (Id := Id) (Client := Client) (Input := Input) (Output := Output))) : Prop :=
  (c.map Completed.id).Nodup ∧
  (∀ o ∈ h, o.invoked ≤ endTime ∧ ∀ t v, o.response = some (t, v) → t ≤ endTime) ∧
  (∀ d ∈ c, ∃ o ∈ h, d.id = o.id ∧ d.client = o.client ∧
    d.input = o.input ∧ d.invoked = o.invoked ∧ d.invoked < d.returned ∧
    match o.response with
    | some (t, v) => d.returned = t ∧ d.output = v
    | none => endTime < d.returned) ∧
  (∀ o ∈ h, ∀ t v, o.response = some (t, v) → ∃ d ∈ c, d.id = o.id)

/-- Index-based ordering avoids assuming that identifiers have an arbitrary ordering. -/
def Before (xs : List Id) (a b : Id) : Prop :=
  ∃ p q : Fin xs.length, p < q ∧ xs[p] = a ∧ xs[q] = b

def RespectsRealTime
    (c : List (Done (Id := Id) (Client := Client) (Input := Input) (Output := Output)))
    (order : List Id) : Prop :=
  ∀ a ∈ c, ∀ b ∈ c, a.returned < b.invoked → Before order a.id b.id

/-- `legal` is the sequential object's input/output specification. It must constrain
    outputs as well as operation names. Permutation retains every chosen operation once. -/
def Linearizable (endTime : ℕ)
    (legal : List (Client × Input × Output) → Prop)
    (h : List (Op (Id := Id) (Client := Client) (Input := Input) (Output := Output))) : Prop :=
  WellFormed h ∧ ∃ c order,
    IsCompletion endTime h c ∧ List.Perm order c ∧
    legal (order.map fun d => (d.client, d.input, d.output)) ∧
    RespectsRealTime c (order.map Completed.id)

/-- Serializability of a committed transaction history relative to an explicit
    observable-equivalence relation (e.g. reads-from/final-state or view equivalence). -/
def Serializable {History Tx : Type*} (committed : History → List Tx)
    (legalSerial : List Tx → Prop) (equivalent : History → List Tx → Prop)
    (h : History) : Prop :=
  ∃ serial, List.Perm serial (committed h) ∧ legalSerial serial ∧ equivalent h serial

/-- Fork consistency uses unique operation IDs. A common operation must have exactly
    the same preceding history in both client views, preventing a silent rejoin. -/
def NoJoin (views : Client → List Id) : Prop :=
  ∀ i j (p : Fin (views i).length) (q : Fin (views j).length),
    (views i)[p] = (views j)[q] → (views i).take (p.val + 1) = (views j).take (q.val + 1)

/-- `extendsLocal` connects each witness view to that client's actual completed
    operations and program order; without it, empty views would satisfy the property. -/
def ForkConsistent (legal : List Id → Prop)
    (extendsLocal : Client → List Id → Prop) : Prop :=
  ∃ views : Client → List Id,
    (∀ i, (views i).Nodup ∧ legal (views i) ∧ extendsLocal i (views i)) ∧ NoJoin views

end Dovetail.Properties
