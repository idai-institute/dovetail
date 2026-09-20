import Dovetail.Core

namespace Dovetail.Resources

abbrev Bits := List Bool

/-- Finite code for a bit-tape machine. The same code is used at every security
    parameter; arbitrary Lean functions are not admitted as adversary programs. -/
inductive Instruction where
  | halt (answer : Bool)
  | write (bit : Bool) (next : ℕ)
  | left (next : ℕ)
  | right (next : ℕ)
  | branch (ifZero ifOne : ℕ)
  | query (port next : ℕ)
  | queryWrite (bit : Bool) (next : ℕ)
  | queryLeft (next : ℕ)
  | queryRight (next : ℕ)
  | copyToQuery (next : ℕ)
  | readReply (next : ℕ)
  | replyLeft (next : ℕ)
  | replyRight (next : ℕ)
  deriving DecidableEq, Repr

abbrev Program := List Instruction

structure Tape where
  leftBits : Bits := []
  rightBits : Bits := []
  deriving DecidableEq, Repr

def Tape.read (t : Tape) : Bool := t.rightBits.headD false
def Tape.write (t : Tape) (b : Bool) : Tape :=
  {t with rightBits := b :: t.rightBits.drop 1}
def Tape.left (t : Tape) : Tape :=
  ⟨t.leftBits.drop 1, t.leftBits.headD false :: t.rightBits⟩
def Tape.right (t : Tape) : Tape :=
  ⟨t.read :: t.leftBits, t.rightBits.drop 1⟩
def Tape.serialize (t : Tape) : Bits := t.leftBits.reverse ++ t.rightBits

structure Config where
  pc : ℕ := 0
  tape : Tape := {}
  work : ℕ := 0
  queries : ℕ := 0
  result : Option Bool := none
  faulted : Bool := false
  queryTape : Tape := {}
  replyTape : Tape := {}
  deriving DecidableEq, Repr

def stopped (c : Config) : Bool := c.result.isSome || c.faulted

def initialConfig (input : Bits) : Config := { tape := ⟨[], input⟩ }

/-- `reply` is consumed only by a query instruction. Queries charge serialization
    and reply size; oracle implementation work is charged separately by its contract. -/
def transition (code : Program) (c : Config) (reply : Bits) : Config :=
  if stopped c then c else
  match code[c.pc]? with
  | none => {c with work := c.work + 1, faulted := true}
  | some (.halt b) => {c with work := c.work + 1, result := some b}
  | some (.write b next) => {c with work := c.work + 1, pc := next, tape := c.tape.write b}
  | some (.left next) => {c with work := c.work + 1, pc := next, tape := c.tape.left}
  | some (.right next) => {c with work := c.work + 1, pc := next, tape := c.tape.right}
  | some (.branch ifZero ifOne) =>
    {c with work := c.work + 1, pc := if c.tape.read then ifOne else ifZero}
  | some (.queryWrite b next) =>
    {c with work := c.work + 1, pc := next, queryTape := c.queryTape.write b}
  | some (.queryLeft next) =>
    {c with work := c.work + 1, pc := next, queryTape := c.queryTape.left}
  | some (.queryRight next) =>
    {c with work := c.work + 1, pc := next, queryTape := c.queryTape.right}
  | some (.copyToQuery next) =>
    {c with work := c.work + 1, pc := next, queryTape := c.queryTape.write c.tape.read}
  | some (.readReply next) =>
    {c with work := c.work + 1, pc := next, tape := c.tape.write c.replyTape.read}
  | some (.replyLeft next) =>
    {c with work := c.work + 1, pc := next, replyTape := c.replyTape.left}
  | some (.replyRight next) =>
    {c with work := c.work + 1, pc := next, replyTape := c.replyTape.right}
  | some (.query _ next) =>
    {c with
      work := c.work + 1 + c.queryTape.serialize.length + reply.length
      queries := c.queries + 1
      pc := next
      replyTape := ⟨[], reply⟩}

theorem transition_work_monotone (code : Program) (c : Config) (reply : Bits) :
    c.work ≤ (transition code c reply).work := by
  unfold transition
  split
  · exact le_rfl
  · split <;> simp_all <;> omega

theorem transition_query_budget (code : Program) (c : Config) (reply : Bits)
    (h : c.queries ≤ c.work) :
    (transition code c reply).queries ≤ (transition code c reply).work := by
  unfold transition
  split
  · exact h
  · split <;> simp_all <;> omega

abbrev Oracle := ℕ → Bits → PMF Bits

noncomputable def step (code : Program) (oracle : Oracle) (c : Config) : PMF Config :=
  if stopped c then PMF.pure c else
  match code[c.pc]? with
  | some (.query port _) =>
    (oracle port c.queryTape.serialize).map (transition code c)
  | _ => PMF.pure (transition code c [])

noncomputable def execute (code : Program) (oracle : Oracle) : ℕ → Config → PMF Config
  | 0, c => PMF.pure c
  | fuel + 1, c => (step code oracle c).bind (execute code oracle fuel)

structure PolynomialBudget where
  coefficient : ℕ
  degree : ℕ
  deriving DecidableEq, Repr

def PolynomialBudget.bound (b : PolynomialBudget) (security : ℕ) : ℕ :=
  b.coefficient * (security + 1) ^ b.degree

/-- Worst-case polynomial time relative to the specified oracle class and input
    encoding. Both finite code and polynomial witness are uniform in `security`.
    Successful termination is required: a fuel cutoff is not a termination proof. -/
def PolynomialTime (code : Program) (allowedOracle : Oracle → Prop)
    (inputBound : ℕ → ℕ) : Prop :=
  ∃ budget : PolynomialBudget, ∀ (security : ℕ) (input : Bits),
    input.length ≤ inputBound security → ∀ oracle, allowedOracle oracle →
    ∀ c ∈ (execute code oracle (budget.bound security) (initialConfig input)).support,
      c.result.isSome = true ∧ c.faulted = false ∧ c.work ≤ budget.bound security

structure Adversary (allowedOracle : Oracle → Prop) (inputBound : ℕ → ℕ) where
  code : Program
  polynomial : PolynomialTime code allowedOracle inputBound

/-- A concrete query/step/session budget indexes finite-security error claims. -/
structure SecurityBudget where
  security : ℕ
  steps : ℕ
  queries : ℕ
  sessions : ℕ
  deriving DecidableEq, Repr

def boundedError (perQuery : ℕ → ℝ) (b : SecurityBudget) : ℝ :=
  b.queries * perQuery b.security

/-- Query input is the public query tape; private work survives every response. -/
theorem query_preserves_private_tape (code : Program) (c : Config) (port next : ℕ)
    (running : stopped c = false) (instruction : code[c.pc]? = some (.query port next))
    (reply : Bits) : (transition code c reply).tape = c.tape := by
  simp [transition, running, instruction]

end Dovetail.Resources
