import Dovetail.Consensus.Bitcoin.Network

/-! A bridge from actual block-validation attempts to delivered chain work.
Mining candidates pass `connect`; publication executes the existing per-node
`Network.deliver` transition. Successful publication improves every recipient's
work even if recipients initially disagree or adopt competing branches. -/
namespace Dovetail.Consensus.Bitcoin

theorem connect_work (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) :
    next.work = s.work + blockWork (decodeCompact b.header.bits).value := by
  unfold connect at h
  split at h
  · contradiction
  · cases e : seedCoinbase p s b with
    | none => simp [e] at h
    | some base =>
        simp only [e, bind, Option.bind] at h
        cases f : executeTransactions p s b.header.time.toNat (p.headerHash b.header)
            b.transactions base with
        | none => simp [f] at h
        | some out =>
            simp only [f, bind, Option.bind] at h
            split at h
            · cases h
              rfl
            · contradiction

/-- Every accepted mainnet-shaped target gives at least this much chain work. -/
def minimumBlockWork : ℕ := blockWork powLimit

theorem minimumBlockWork_positive : 0 < minimumBlockWork :=
  blockWork_positive powLimit (by decide)

theorem connect_work_lower (p : Primitives) (now : ℕ) (s next : ChainState) (b : Block)
    (h : connect p now s b = some next) : s.work + minimumBlockWork ≤ next.work := by
  have hh := connect_header p now s next b h
  simp only [headerValid, Bool.and_eq_true] at hh
  have ht := (checked_pow powLimit b.header.bits (p.headerHash b.header) hh.1.1.2).2.1
  rw [connect_work p now s next b h]
  exact Nat.add_le_add_left (blockWork_antitone ht) _

theorem replayFrom_append (p : Primitives) (now : ℕ) (s : ChainState)
    (xs ys : List Block) :
    replayFrom p now s (xs ++ ys) =
      (replayFrom p now s xs).bind (fun next => replayFrom p now next ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.cons_append, replayFrom]
      cases h : connect p now s b <;> simp [h, ih]

theorem replay_append_block (p : Primitives) (now : ℕ) (n : Node) (b : Block)
    (next : ChainState) (hn : Validated p now n) (h : connect p now n.state b = some next) :
    replay p now (n.chain ++ [b]) = some next := by
  unfold Validated replay at hn
  simp [replay, replayFrom_append, hn, replayFrom, h, Option.bind]

namespace Mining

abbrev Nodes (nodes : ℕ) := Fin nodes → Node
abbrev Message (nodes : ℕ) := Fin nodes × List Block

/-- One candidate trial. No success bit is supplied by the environment. -/
def discover (p : Primitives) (now : ℕ) (parent : Node) (candidate : Block) : Option Node :=
  (connect p now parent.state candidate).map fun next => ⟨parent.chain ++ [candidate], next⟩

theorem discover_validated (p : Primitives) (now : ℕ) (parent : Node) (candidate : Block)
    (child : Node) (hp : Validated p now parent) (h : discover p now parent candidate = some child) :
    Validated p now child := by
  unfold discover at h
  cases e : connect p now parent.state candidate with
  | none => simp [e] at h
  | some next =>
      rw [e] at h
      change some (⟨parent.chain ++ [candidate], next⟩ : Node) = some child at h
      cases h
      exact replay_append_block p now parent candidate next hp e

theorem discover_work (p : Primitives) (now : ℕ) (parent : Node) (candidate : Block)
    (child : Node) (h : discover p now parent candidate = some child) :
    parent.state.work + minimumBlockWork ≤ child.state.work := by
  unfold discover at h
  cases e : connect p now parent.state candidate with
  | none => simp [e] at h
  | some next =>
      rw [e] at h
      change some (⟨parent.chain ++ [candidate], next⟩ : Node) = some child at h
      cases h
      exact connect_work_lower p now parent.state next candidate e

/-- A concrete schedule of existing delivery steps, including duplicate and
invalid candidate submissions. The order is not assumed to agree at all nodes. -/
def deliveries {nodes : ℕ} (p : Primitives) (now : ℕ) :
    List (Message nodes) → Nodes nodes → Nodes nodes
  | [], s => s
  | message :: rest, s => deliveries p now rest (Network.deliver p now (some message) s)

theorem delivery_work_monotone {nodes : ℕ} (p : Primitives) (now : ℕ)
    (message : Message nodes) (s : Nodes nodes) (i : Fin nodes) :
    (s i).state.work ≤ (Network.deliver p now (some message) s i).state.work := by
  by_cases hi : i = message.1
  · subst i
    simpa [Network.deliver] using submit_work_monotone p now message.2 (s message.1)
  · simp [Network.deliver, hi]

theorem deliveries_work_monotone {nodes : ℕ} (p : Primitives) (now : ℕ)
    (messages : List (Message nodes)) (s : Nodes nodes) (i : Fin nodes) :
    (s i).state.work ≤ (deliveries p now messages s i).state.work := by
  induction messages generalizing s with
  | nil => exact le_rfl
  | cons message rest ih =>
      exact (delivery_work_monotone p now message s i).trans (ih _)

theorem deliveries_validated {nodes : ℕ} (p : Primitives) (now : ℕ)
    (messages : List (Message nodes)) (s : Nodes nodes) (hs : ∀ i, Validated p now (s i)) :
    ∀ i, Validated p now (deliveries p now messages s i) := by
  induction messages generalizing s with
  | nil => exact hs
  | cons message rest ih =>
      exact ih _ (Network.deliver_validated p now (some message) s hs)

theorem delivered_candidate_work {nodes : ℕ} (p : Primitives) (now : ℕ)
    (messages : List (Message nodes)) (s : Nodes nodes) (i : Fin nodes)
    (candidate : List Block) (state : ChainState)
    (hm : (i, candidate) ∈ messages) (hc : replay p now candidate = some state) :
    state.work ≤ (deliveries p now messages s i).state.work := by
  induction messages generalizing s with
  | nil => simp at hm
  | cons message rest ih =>
      rcases List.mem_cons.mp hm with hm | hm
      · subst message
        have h := submit_dominates_candidate p now candidate (s i) state hc
        have hd := deliveries_work_monotone p now rest (Network.deliver p now (some (i, candidate)) s) i
        have hd' : (submit p now candidate (s i)).1.state.work ≤
            (deliveries p now rest (Network.deliver p now (some (i, candidate)) s) i).state.work := by
          simpa [Network.deliver] using hd
        exact h.trans hd'
      · exact ih _ hm

/-- Complete dissemination is an explicit delivery condition, not a work-growth
assumption. The schedule can contain arbitrary intervening hostile messages. -/
theorem disseminated_work {nodes : ℕ} (p : Primitives) (now : ℕ)
    (messages : List (Message nodes)) (s : Nodes nodes) (candidate : Node)
    (hc : Validated p now candidate) (delivered : ∀ i, (i, candidate.chain) ∈ messages) :
    ∀ i, candidate.state.work ≤ (deliveries p now messages s i).state.work := by
  intro i
  exact delivered_candidate_work p now messages s i candidate.chain candidate.state (delivered i) hc

/-- A mined extension of any honest node raises the common lower bound on
delivered work by one minimum block contribution. Agreement on a branch is
not required; heavier hostile branches cannot invalidate this progress bound. -/
theorem discovered_disseminated_growth {nodes : ℕ} (p : Primitives) (now : ℕ)
    (s : Nodes nodes) (miner : Fin nodes) (candidate : Block) (child : Node)
    (messages : List (Message nodes)) (base : ℕ)
    (hs : ∀ i, Validated p now (s i)) (hb : ∀ i, base ≤ (s i).state.work)
    (found : discover p now (s miner) candidate = some child)
    (delivered : ∀ i, (i, child.chain) ∈ messages) :
    ∀ i, base + minimumBlockWork ≤ (deliveries p now messages s i).state.work := by
  intro i
  have hc := discover_validated p now (s miner) candidate child (hs miner) found
  exact (Nat.add_le_add_right (hb miner) _).trans
    ((discover_work p now (s miner) candidate child found).trans
      (disseminated_work p now messages s child hc delivered i))

end Mining
end Dovetail.Consensus.Bitcoin
