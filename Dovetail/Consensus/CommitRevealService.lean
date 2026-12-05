import Dovetail.Consensus.CommitRevealConsumer
import Dovetail.Protocol.Refinement

/-! The commit-and-reveal beacon as a component.

A randomness source has one call, which returns a value. The ideal source
replies with a uniform value on every call. The beacon runs one round per call:
the other values sum to a uniform value, and the last revealer has committed a
value and follows a withholding rule. Its committed value and rule may differ
from round to round; they are fixed in advance and do not depend on earlier
outputs.

If the last value is always revealed, the beacon refines the ideal source, so
every client program, with any number of calls, has the same law of results
against either. Under any rule, each reply is at most twice as likely to land in
any set as a uniform value.

Whether revealing is in the last revealer's interest is a separate question,
answered for one round in `Examples.CommitReveal`. Incentives across several
rounds are not analysed. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open Dovetail.Protocol

/-- The interface of a randomness source: one call, which returns a value. -/
abbrev source (G : Type) : Interface where
  Call := Unit
  Reply := fun _ => G

/-- The ideal source: every reply is uniform and independent of everything else. -/
abbrev ideal (G : Type) [Fintype G] [Nonempty G] : Service (source G) where
  State := Unit
  initial := PMF.pure ()
  invoke := fun _ _ => (PMF.uniformOfFintype G).map (fun g => ((), g))

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The beacon as a service. The state counts the rounds; in each round the
last revealer has committed `value round` and follows `rule round`. -/
abbrev beacon (value : ℕ → G) (rule : ℕ → G → Bool) : Service (source G) where
  State := ℕ
  initial := PMF.pure 0
  invoke := fun _ round =>
    (outputLaw (value round) (rule round)).map (fun g => (round + 1, g))

/-- If the last value is always revealed, the beacon refines the ideal source,
whatever values the last revealer commits. -/
def revealRefines (value : ℕ → G) :
    ServiceRefinement (beacon value (fun _ _ => false)) (ideal G) where
  project := fun _ => ()
  initial := by
    show (PMF.pure (0 : ℕ)).map (fun _ => ()) = PMF.pure ()
    rw [PMF.pure_map]
  invoke := by
    intro c round
    show ((outputLaw (value round) (fun _ => false)).map (fun g => (round + 1, g))).map
        (fun out => ((), out.2)) = (PMF.uniformOfFintype G).map (fun g => ((), g))
    rw [reveal_law, PMF.map_comp] <;> rfl

/-- Every client program has the same law of results against the beacon under
revealing as against the ideal source. -/
theorem reveal_client {Result : Type} (value : ℕ → G) (p : Program (source G) Result) :
    (p.run (beacon value (fun _ _ => false))).map (fun out => out.2) =
      (p.run (ideal G)).map (fun out => out.2) :=
  (revealRefines value).observed p (fun out : Unit × Result => out.2)

/-- The reply in a round has the output law of that round's value and rule. -/
theorem beacon_reply (value : ℕ → G) (rule : ℕ → G → Bool) (round : ℕ) :
    ((beacon value rule).invoke () round).map (fun out => out.2) =
      outputLaw (value round) (rule round) := by
  show ((outputLaw (value round) (rule round)).map (fun g => (round + 1, g))).map
      (fun out : ℕ × G => out.2) = outputLaw (value round) (rule round)
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Under any rule, each reply is at most twice as likely to land in any set as
a uniform value. -/
theorem beacon_reply_bound (value : ℕ → G) (rule : ℕ → G → Bool) (round : ℕ) (B : Set G) :
    (((beacon value rule).invoke () round).map (fun out => out.2)).toOuterMeasure B ≤
      2 * (PMF.uniformOfFintype G).toOuterMeasure B := by
  have same := congrArg (fun law : PMF G => law.toOuterMeasure B)
    (beacon_reply value rule round)
  exact same.le.trans (event_at_most_doubles (value round) (rule round) B)

end Dovetail.Consensus.CommitReveal
