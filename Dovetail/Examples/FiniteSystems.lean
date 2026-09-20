import Dovetail.Certificates

namespace Dovetail.Examples.FiniteSystems

def getNat (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0
def atInt (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0
def row (xs : List (List ℕ)) (i : ℕ) : List ℕ := xs[i]?.getD []

structure RingState where
  token : List ℕ
  inside : List ℕ
  done : List ℕ
  deriving DecidableEq, Repr, Inhabited

def ringAction (s : RingState) (i : ℕ) : RingState :=
  if getNat s.token i = 0 then s
  else if getNat s.inside i ≠ 0 then {s with inside := s.inside.set i 0, done := s.done.set i 1}
  else if getNat s.done i = 0 then {s with inside := s.inside.set i 1}
  else {s with token := (s.token.set i 0).set ((i + 1) % 4) 1}
def ringNext (s : RingState) : List RingState := (List.range 4).map (ringAction s)
def ringSafe (s : RingState) : Bool :=
  s.token.sum == 1 && decide (s.inside.sum ≤ 1) &&
  (List.range 4).all (fun i => getNat s.inside i == 0 || getNat s.token i != 0)

structure CounterState where
  mem : ℕ
  pc : List ℕ
  read : List ℤ
  ret : List ℤ
  deriving DecidableEq, Repr, Inhabited

def counterAction (atomic : Bool) (s : CounterState) (i : ℕ) : List CounterState :=
  if getNat s.pc i = 2 then []
  else if getNat s.pc i = 0 then
    [{s with read := s.read.set i (s.mem : ℤ), pc := s.pc.set i 1}]
  else if atomic && decide ((s.mem : ℤ) ≠ atInt s.read i) then
    [{s with pc := s.pc.set i 0}]
  else [{s with
    mem := (atInt s.read i + 1).toNat
    pc := s.pc.set i 2
    ret := s.ret.set i (atInt s.read i)}]
def counterNext (atomic : Bool) (s : CounterState) : List CounterState :=
  (List.range 2).flatMap (counterAction atomic s)
def counterSafe (s : CounterState) : Bool :=
  s.mem == (s.pc.filter (· == 2)).length &&
  (!(s.pc.all (· == 2)) || s.ret == [0, 1] || s.ret == [1, 0])

structure CommitState where
  participants : List ℕ
  decision : String
  crashed : Bool
  deriving DecidableEq, Repr, Inhabited

def coordinatorNext (s : CommitState) : List CommitState :=
  if s.crashed then [] else
  [{s with crashed := true}] ++
  if s.decision = "" then
    (List.range 2).flatMap (fun i => if getNat s.participants i = 0 then
      [{s with participants := s.participants.set i 1}] else []) ++
    [{s with decision := "A"}] ++
    (if s.participants.all (· == 1) then [{s with decision := "C"}] else [])
  else (List.range 2).flatMap (fun i => if getNat s.participants i < 2 then
    [{s with participants := s.participants.set i (if s.decision = "C" then 2 else 3)}] else [])
def commitNext (timeout : Bool) (s : CommitState) : List CommitState :=
  coordinatorNext s ++ if timeout then
    (List.range 2).flatMap (fun i => if getNat s.participants i = 1 then
      [{s with participants := s.participants.set i 3}] else []) else []
def commitSafe (s : CommitState) : Bool :=
  !(s.participants.contains 2 && s.participants.contains 3)

structure RPCState where
  seen : List ℕ
  effects : List ℕ
  pending : ℤ
  deriving DecidableEq, Repr, Inhabited

def rpcNext (atomic : Bool) (s : RPCState) : List RPCState :=
  if s.effects.any (fun x => decide (1 < x)) then [] else
  [{s with pending := -1}] ++
  if 0 ≤ s.pending then
    [{s with seen := s.seen.set s.pending.toNat 1, pending := -1}]
  else (List.range 2).map (fun i =>
    if getNat s.seen i ≠ 0 then s
    else if atomic then {s with effects := s.effects.set i (getNat s.effects i + 1), seen := s.seen.set i 1}
    else {s with effects := s.effects.set i (getNat s.effects i + 1), pending := (i : ℤ)})
def rpcSafe (s : RPCState) : Bool := s.effects.all (fun x => decide (x ≤ 1))

structure GCounterState where
  values : List (List ℕ)
  incremented : List ℕ
  deriving DecidableEq, Repr, Inhabited

def join (a b : List ℕ) : List ℕ := List.zipWith max a b
def gCounterNext (s : GCounterState) : List GCounterState :=
  (List.range 2).flatMap (fun i =>
    (if getNat s.incremented i = 0 then
      [{values := s.values.set i ((row s.values i).set i (getNat (row s.values i) i + 1)),
        incremented := s.incremented.set i 1}] else []) ++
    [{s with values := s.values.set (1 - i) (join (row s.values (1 - i)) (row s.values i))}])
def gCounterSafe (s : GCounterState) : Bool :=
  s.values.all (fun r => (List.range 2).all (fun i => decide (getNat r i ≤ getNat s.incremented i)))

structure RecordState where
  next : ℕ
  closed : Bool
  accepted : List ℕ
  deriving DecidableEq, Repr, Inhabited
structure Packet where
  session : ℕ
  direction : ℕ
  epoch : ℕ
  sequence : ℕ
  valid : Bool
  deriving DecidableEq, Repr, Inhabited

def packets : List Packet :=
  (List.range 2).flatMap (fun session =>
    (List.range 2).flatMap (fun direction =>
      (List.range 2).flatMap (fun epoch =>
        (List.range 2).map (fun sequence => ⟨session, direction, epoch, sequence, true⟩)))) ++
    [⟨0, 0, 0, 0, false⟩]
def recordAction (s : RecordState) (p : Packet) : RecordState :=
  if p.valid && p.session == 0 && p.direction == 0 && p.epoch == 0 && p.sequence == s.next then
    {s with next := s.next + 1, accepted := s.accepted ++ [p.sequence]}
  else {s with closed := true}
def recordNext (s : RecordState) : List RecordState :=
  if s.closed then [] else packets.map (recordAction s)
def recordSafe (s : RecordState) : Bool := s.accepted == List.range s.next

structure EarlyState where
  seen : List ℕ
  effects : ℕ
  deriving DecidableEq, Repr, Inhabited
def earlyNext (shared : Bool) (s : EarlyState) : List EarlyState :=
  (List.range 2).map (fun i =>
    if (if shared then s.seen.any (· != 0) else getNat s.seen i != 0) then s
    else {seen := s.seen.set i 1, effects := s.effects + 1})
def earlySafe (s : EarlyState) : Bool := decide (s.effects ≤ 1)

structure WalletState where
  balance : ℕ
  version : ℕ
  external : ℕ
  receipts : ℕ
  deriving DecidableEq, Repr, Inhabited
def walletNext (protectedStore : Bool) (s : WalletState) : List WalletState :=
  if 1 < s.receipts then [] else
  [{s with balance := 1, version := 0}] ++
  if s.balance ≠ 0 ∧ (protectedStore = false ∨ s.version = s.external) then
    [{balance := 0, version := s.version + 1,
      external := if protectedStore then s.version + 1 else s.external, receipts := s.receipts + 1}]
  else []
def walletSafe (s : WalletState) : Bool := decide (s.receipts ≤ 1)

end Dovetail.Examples.FiniteSystems
