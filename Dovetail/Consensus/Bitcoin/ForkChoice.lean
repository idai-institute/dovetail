import Dovetail.Consensus.Bitcoin.Chain
import Dovetail.Protocol.Language

namespace Dovetail.Consensus.Bitcoin

structure Node where
  chain : List Block
  state : ChainState
  deriving Repr, DecidableEq

def initialNode : Node := ⟨[], initialState⟩
def Validated (p : Primitives) (now : ℕ) (n : Node) : Prop := replay p now n.chain = some n.state

inductive Admission where
  | invalid | retained | adopted
  deriving Repr, DecidableEq

/-- Validate the entire candidate branch before comparing work. Equal work keeps
the current branch, an explicit local tie policy, not a claim of global ties. -/
def submit (p : Primitives) (now : ℕ) (candidate : List Block) (n : Node) : Node × Admission :=
  match replay p now candidate with
  | none => (n, .invalid)
  | some state => if n.state.work < state.work then (⟨candidate, state⟩, .adopted) else (n, .retained)

theorem submit_validated (p : Primitives) (now : ℕ) (candidate : List Block) (n : Node)
    (hn : Validated p now n) : Validated p now (submit p now candidate n).1 := by
  unfold submit
  split
  · exact hn
  · rename_i state e
    split
    · exact e
    · exact hn

theorem submit_work_monotone (p : Primitives) (now : ℕ) (candidate : List Block) (n : Node) :
    n.state.work ≤ (submit p now candidate n).1.state.work := by
  unfold submit
  split
  · exact le_rfl
  · split
    · exact Nat.le_of_lt (by assumption)
    · exact le_rfl

theorem submit_dominates_candidate (p : Primitives) (now : ℕ) (candidate : List Block)
    (n : Node) (s : ChainState) (h : replay p now candidate = some s) :
    s.work ≤ (submit p now candidate n).1.state.work := by
  simp only [submit, h]
  split
  · exact le_rfl
  · exact Nat.le_of_not_gt (by assumption)

theorem invalid_cannot_replace (p : Primitives) (now : ℕ) (candidate : List Block)
    (n : Node) (h : replay p now candidate = none) : submit p now candidate n = (n, .invalid) := by
  simp [submit, h]

def receiveAll (p : Primitives) (now : ℕ) : List (List Block) → Node → Node
  | [], n => n
  | c :: cs, n => receiveAll p now cs (submit p now c n).1

theorem receiveAll_monotone (p : Primitives) (now : ℕ) (cs : List (List Block)) (n : Node) :
    n.state.work ≤ (receiveAll p now cs n).state.work := by
  induction cs generalizing n with
  | nil => exact le_rfl
  | cons c cs ih => exact (submit_work_monotone p now c n).trans (ih _)

theorem receiveAll_validated (p : Primitives) (now : ℕ) (cs : List (List Block)) (n : Node)
    (hn : Validated p now n) : Validated p now (receiveAll p now cs n) := by
  induction cs generalizing n with
  | nil => exact hn
  | cons c cs ih => exact ih _ (submit_validated p now c n hn)

theorem maximum_valid_work (p : Primitives) (now : ℕ) (cs : List (List Block)) (n : Node)
    (c : List Block) (hc : c ∈ cs) (s : ChainState) (hs : replay p now c = some s) :
    s.work ≤ (receiveAll p now cs n).state.work := by
  induction cs generalizing n with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (submit_dominates_candidate p now c n s hs).trans (receiveAll_monotone p now cs _)
    · exact ih _ hc

theorem receiveAll_upper_bound (p : Primitives) (now : ℕ) (cs : List (List Block)) (n : Node)
    (bound : ℕ) (hn : n.state.work ≤ bound)
    (hc : ∀ c ∈ cs, ∀ s, replay p now c = some s → s.work ≤ bound) :
    (receiveAll p now cs n).state.work ≤ bound := by
  induction cs generalizing n with
  | nil => exact hn
  | cons c cs ih =>
    apply ih
    · unfold submit
      split
      · exact hn
      · rename_i s h
        split
        · exact hc c (by simp) s h
        · exact hn
    · intro c' h s e
      exact hc c' (List.mem_cons_of_mem _ h) s e

/-- Two nodes starting from the same incumbent and receiving the same candidate
multiset attain the same maximum valid WORK, regardless of delivery order.
Their selected branches may still differ when the maximum is tied. -/
theorem delivery_order_work_agreement (p : Primitives) (now : ℕ) (cs ds : List (List Block))
    (n : Node) (same : cs.Perm ds) :
    (receiveAll p now cs n).state.work = (receiveAll p now ds n).state.work := by
  apply Nat.le_antisymm
  · apply receiveAll_upper_bound p now cs n _ (receiveAll_monotone p now ds n)
    intro c hc s hs
    exact maximum_valid_work p now ds n c (same.mem_iff.mp hc) s hs
  · apply receiveAll_upper_bound p now ds n _ (receiveAll_monotone p now cs n)
    intro c hc s hs
    exact maximum_valid_work p now cs n c (same.mem_iff.mpr hc) s hs

inductive Request where
  | submit (candidate : List Block)
  | tip

abbrev api : Protocol.Interface where
  Call := Request
  Reply
    | .submit _ => Admission
    | .tip => Header × ℕ × UTXO

def handle (p : Primitives) (now : ℕ) (c : Request) (n : Node) : Node × api.Reply c :=
  match c with
  | .submit candidate => submit p now candidate n
  | .tip => (n, (tip n.state, n.state.work, n.state.utxo))

noncomputable abbrev service (p : Primitives) (now : ℕ) : Protocol.Service api where
  State := Node
  initial := PMF.pure initialNode
  invoke c n := PMF.pure (handle p now c n)

theorem handle_validated (p : Primitives) (now : ℕ) (c : Request) (n : Node)
    (hn : Validated p now n) : Validated p now (handle p now c n).1 := by
  cases c with
  | submit candidate => exact submit_validated p now candidate n hn
  | tip => exact hn

/-- Covers all adaptive service clients, arbitrary reply-dependent branches and
finite-support randomization, rather than only a recommended honest script. -/
theorem every_program_validated (p : Primitives) (now : ℕ) {X : Type}
    (program : Protocol.Program api X) (n : Node) (hn : Validated p now n) :
    ∀ out ∈ (program.eval (service p now) n).support, Validated p now out.1 := by
  induction program generalizing n with
  | pure x => intro out h; have eq : out = (n, x) := (PMF.mem_support_pure_iff _ _).mp h
              simpa [eq] using hn
  | call c next ih =>
    intro out h
    exact ih (handle p now c n).2 (handle p now c n).1 (handle_validated p now c n hn) out
      (by simpa [Protocol.Program.eval, service] using h)
  | sample count law next ih =>
    intro out h
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih x n hn out hx

theorem every_program_monetary (p : Primitives) (now : ℕ) {X : Type}
    (program : Protocol.Program api X) :
    ∀ out ∈ (program.run (service p now)).support, Monetary out.1.state := by
  intro out h
  have hv := every_program_validated p now program initialNode (by rfl) out
    (by simpa [Protocol.Program.run, service] using h)
  exact replay_monetary p now out.1.chain out.1.state hv

theorem every_program_supply_cap (p : Primitives) (now : ℕ) {X : Type}
    (program : Protocol.Program api X) :
    ∀ out ∈ (program.run (service p now)).support,
      balance out.1.state.utxo + initialSubsidy ≤ scheduledSupply := by
  intro out h
  have hv := every_program_validated p now program initialNode (by rfl) out
    (by simpa [Protocol.Program.run, service] using h)
  exact replay_supply_cap p now out.1.chain out.1.state hv

end Dovetail.Consensus.Bitcoin
