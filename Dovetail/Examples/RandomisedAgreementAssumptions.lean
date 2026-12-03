import Dovetail.Examples.RandomisedAgreement
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of randomised agreement.

The certificate is about a model: every message sent is received in the same
step, all but at most `f` of the processes follow, and the coin is fair. Here
those are premises about a deployment, and each deployment-level conclusion
names the premises it uses.

A deployment is one round of four processes with a bound of one. It consists
of the set of processes that follow, the bits held, the reports and the
proposals as sent and as received, and the law of the coin. The followers
conform if they report the bits they hold and propose what the reports they
received give them. Decisions and the bits held after the round are read off
the proposals received.

* If every message is received as sent and at most one process deviates, no
  two processes decide different bits in the round, and if the followers all
  hold one bit every process decides it. The coin is not needed.
* If, besides, each value of the coin has probability at least a half, the
  round ends with all processes holding the same bit with probability at least
  a half.

Three tables of messages show that the premises are not redundant: a process
that receives none of the proposals of a unanimous round does not decide and
falls back on the coin; with two processes that do not follow, two followers
decide different bits; with a coin that is always false, the one process that
does not follow keeps the three followers split.

The premises are obligations on a deployment. Nothing here shows that a
network or a coin meets them. A coin whose tosses are known a round ahead is
the subject of a requirement of the certificate and has no premise here: a
deployment is one round, in which the messages do not depend on the toss. -/
namespace Dovetail.Examples.RandomisedAgreement
open Verification
open Consensus.Randomised
set_option maxRecDepth 16384

/-- Every process sends the bit true to every process. -/
def allTrue : Table 4 := fun _ _ => some true

/-- The proposals of a unanimous round as received when every proposal to the
first process is lost. -/
def lostToFirst : Table 4 := fun _ j => if j = 0 then none else some true

/-- Two followers among four processes. -/
def pair : Finset (Fin 4) := {0, 1}

/-- The first process holds true and the second false. -/
def pairHeld : Fin 4 → Bool := ![true, false, true, false]

/-- What a process that does not follow sends: true to the first process and
false to the second. -/
def twoFaced : Fin 4 → Option Bool := ![some true, some false, none, none]

/-- Reports with two processes that do not follow. -/
def dividedReports : Table 4 :=
  ![fun _ => some true, fun _ => some false, twoFaced, twoFaced]

/-- Proposals with two processes that do not follow. -/
def dividedProposals : Table 4 :=
  ![fun _ => some true, fun _ => some false, twoFaced, twoFaced]

/-- A process that receives none of the proposals of a unanimous round does not
decide and, with the coin at false, ends holding false; the others decide true. -/
theorem lost_falls_back :
    majority 1 lostToFirst 0 = none ∧ adopt 1 lostToFirst 0 false = false ∧
      ∀ k : Fin 4, k ≠ 0 → majority 1 lostToFirst k = some true := by
  decide +kernel

/-- With two processes that do not follow, the two followers conform and decide
different bits. -/
theorem two_deviators_divide :
    (∀ i ∈ pair, ∀ j, dividedReports i j = some (pairHeld i)) ∧
      (∀ i ∈ pair, ∀ j, dividedProposals i j = majority 1 dividedReports i) ∧
      majority 1 dividedProposals 0 = some true ∧
      majority 1 dividedProposals 1 = some false := by
  decide +kernel

/-- With the coin at false, the three followers conform, nothing is decided and
they end split as they began. -/
theorem constant_coin_splits :
    (∀ i ∈ trio, ∀ j, foreseenReports true i j = some (splitHeld true i)) ∧
      (∀ i ∈ trio, ∀ j,
        foreseenProposals true true i j = majority 1 (foreseenReports true) i) ∧
      (∀ k ∈ trio, adopt 1 (foreseenProposals true true) k false = splitHeld true k) ∧
      splitHeld true 0 ≠ splitHeld true 2 := by
  decide +kernel

noncomputable section

/-- A deployment: one round of four processes. -/
structure Platform where
  /-- The processes that follow. -/
  followers : Finset (Fin 4)
  /-- The bit each process holds. -/
  held : Fin 4 → Bool
  /-- The reports as sent and as received. -/
  reportsSent : Table 4
  reportsGot : Table 4
  /-- The proposals as sent and as received. -/
  proposalsSent : Table 4
  proposalsGot : Table 4
  /-- The law of the coin. -/
  coin : PMF Bool

namespace Platform

/-- The followers report the bits they hold and propose what the reports they
received give them. -/
def Conforms (p : Platform) : Prop :=
  Reports p.followers p.held p.reportsSent ∧
    Proposes 1 p.followers p.reportsGot p.proposalsSent

/-- With every message received as sent and at most one process deviating, no
two processes decide different bits. -/
theorem no_two_decisions (p : Platform)
    (delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent)
    (few : 4 ≤ p.followers.card + 1) (conforms : p.Conforms) (j j' : Fin 4) (v v' : Bool)
    (decided : majority 1 p.proposalsGot j = some v)
    (decided' : majority 1 p.proposalsGot j' = some v') : v = v' := by
  have both : Reports p.followers p.held p.reportsSent ∧
      Proposes 1 p.followers p.reportsGot p.proposalsSent := conforms
  have act : Proposes 1 p.followers p.reportsGot p.proposalsSent := both.2
  have third : 3 * 1 < 4 := by decide
  rw [delivered.1] at act
  rw [delivered.2] at decided decided'
  exact decisions_agree 1 p.followers few third p.held p.reportsSent p.proposalsSent both.1
    act j j' v v' decided decided'

/-- With every message received as sent and at most one process deviating, if
the followers all hold one bit every process decides it and holds it after the
round, whatever the coin. -/
theorem unanimous_decides (p : Platform)
    (delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent)
    (few : 4 ≤ p.followers.card + 1) (conforms : p.Conforms) (v : Bool)
    (all : ∀ i ∈ p.followers, p.held i = v) (j : Fin 4) (toss : Bool) :
    majority 1 p.proposalsGot j = some v ∧ adopt 1 p.proposalsGot j toss = v := by
  have both : Reports p.followers p.held p.reportsSent ∧
      Proposes 1 p.followers p.reportsGot p.proposalsSent := conforms
  have act : Proposes 1 p.followers p.reportsGot p.proposalsSent := both.2
  have third : 3 * 1 < 4 := by decide
  rw [delivered.1] at act
  rw [delivered.2]
  exact unanimous_round 1 p.followers few third p.held p.reportsSent p.proposalsSent both.1
    act v all j toss

/-- With, besides, a coin whose values each have probability at least a half,
the round ends with all processes holding the same bit with probability at
least a half. -/
theorem coin_agrees (p : Platform)
    (delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent)
    (few : 4 ≤ p.followers.card + 1) (fair : ∀ b, (2⁻¹ : ENNReal) ≤ p.coin b)
    (conforms : p.Conforms) :
    (2⁻¹ : ENNReal) ≤
      (p.coin.map (fun toss => fun k => adopt 1 p.proposalsGot k toss)).toOuterMeasure
        {after : Fin 4 → Bool | ∃ v : Bool, ∀ k, after k = v} := by
  have both : Reports p.followers p.held p.reportsSent ∧
      Proposes 1 p.followers p.reportsGot p.proposalsSent := conforms
  have act : Proposes 1 p.followers p.reportsGot p.proposalsSent := both.2
  rw [delivered.1] at act
  rw [delivered.2]
  exact biased_coin_agrees 1 p.followers few p.held p.reportsSent p.proposalsSent both.1 act
    p.coin 2⁻¹ fair

end Platform

/-- Four processes that all follow and hold true, every message received as
sent, and a fair coin. -/
def ideal : Platform :=
  ⟨Finset.univ, fun _ => true, allTrue, allTrue, allTrue, allTrue,
    PMF.uniformOfFintype Bool⟩

/-- On the ideal deployment every report and every proposal is received as it was sent. -/
theorem ideal_delivered :
    ideal.reportsGot = ideal.reportsSent ∧ ideal.proposalsGot = ideal.proposalsSent :=
  ⟨rfl, rfl⟩

/-- On the ideal deployment all four processes follow, so all but at most one do. -/
theorem ideal_few : 4 ≤ (Finset.univ : Finset (Fin 4)).card + 1 := by
  decide +kernel

/-- On the ideal deployment the coin shows each side with probability at least one half. -/
theorem ideal_fair : ∀ b, (2⁻¹ : ENNReal) ≤ ideal.coin b :=
  fun b => le_of_eq (coin_half b).symm

def premises : List (Premise Platform) := [
  ⟨"network/every-message-is-received-in-its-step",
    "The reports and the proposals are received as they were sent, in the step in which they were sent. Delayed or lost messages break this.",
    fun p => p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent⟩,
  ⟨"faults/at-most-one-process-deviates",
    "All but at most one of the four processes follow. Which processes follow does not change during the round.",
    fun p => 4 ≤ p.followers.card + 1⟩,
  ⟨"coin/each-value-at-least-a-half",
    "Each value of the coin has probability at least a half, so the coin is fair. The coin is one toss for all processes; how it is produced is not modelled.",
    fun p => ∀ b, (2⁻¹ : ENNReal) ≤ p.coin b⟩]

def agreementArgument : Argument Platform premises where
  name := "deployment/no-two-processes-decide-differently-in-the-round"
  description := "If the followers conform, any two processes that decide in the round decide the same bit, whatever the process that does not follow sends. The coin is not needed."
  dependencies := ["network/every-message-is-received-in-its-step",
    "faults/at-most-one-process-deviates"]
  known := by simp [premises]
  conclusion p := p.Conforms → ∀ (j j' : Fin 4) (v v' : Bool),
    majority 1 p.proposalsGot j = some v → majority 1 p.proposalsGot j' = some v' → v = v'
  proof p evidence := by
    have delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have few : 4 ≤ p.followers.card + 1 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact fun conforms j j' v v' decided decided' =>
      p.no_two_decisions delivered few conforms j j' v v' decided decided'

def validityArgument : Argument Platform premises where
  name := "deployment/followers-that-hold-one-bit-have-it-decided-in-the-round"
  description := "If the followers conform and all hold the same bit, every process decides that bit in the round and holds it afterwards, whatever the coin and whatever the process that does not follow sends."
  dependencies := ["network/every-message-is-received-in-its-step",
    "faults/at-most-one-process-deviates"]
  known := by simp [premises]
  conclusion p := p.Conforms → ∀ v : Bool, (∀ i ∈ p.followers, p.held i = v) →
    ∀ (j : Fin 4) (toss : Bool),
      majority 1 p.proposalsGot j = some v ∧ adopt 1 p.proposalsGot j toss = v
  proof p evidence := by
    have delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have few : 4 ≤ p.followers.card + 1 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact fun conforms v all j toss => p.unanimous_decides delivered few conforms v all j toss

def coinArgument : Argument Platform premises where
  name := "deployment/the-round-ends-in-agreement-with-probability-a-half"
  description := "If the followers conform, the round ends with all four processes holding the same bit with probability at least a half, whatever bits were held and whatever the process that does not follow sends. The messages do not depend on the toss."
  dependencies := ["network/every-message-is-received-in-its-step",
    "faults/at-most-one-process-deviates", "coin/each-value-at-least-a-half"]
  known := by simp [premises]
  conclusion p := p.Conforms → (2⁻¹ : ENNReal) ≤
    (p.coin.map (fun toss => fun k => adopt 1 p.proposalsGot k toss)).toOuterMeasure
      {after : Fin 4 → Bool | ∃ v : Bool, ∀ k, after k = v}
  proof p evidence := by
    have delivered : p.reportsGot = p.reportsSent ∧ p.proposalsGot = p.proposalsSent :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have few : 4 ≤ p.followers.card + 1 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have fair : ∀ b, (2⁻¹ : ENNReal) ≤ p.coin b :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact fun conforms => p.coin_agrees delivered few fair conforms

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/a-process-that-receives-no-proposals-falls-back-on-the-coin",
      "In a round in which every process holds true and proposes true, a process that receives none of the proposals does not decide and, with the coin at false, ends holding false, while the others decide true. The premise that every message is received is not redundant.",
      majority 1 lostToFirst 0 = none ∧ adopt 1 lostToFirst 0 false = false ∧
        ∀ k : Fin 4, k ≠ 0 → majority 1 lostToFirst k = some true,
      lost_falls_back⟩,
    ⟨"boundary/two-processes-that-do-not-follow-make-two-followers-decide-differently",
      "With two followers that hold different bits and two processes that send true to the first and false to the second, the followers conform, the first decides true and the second decides false. The premise that at most one process deviates is not redundant.",
      (∀ i ∈ pair, ∀ j, dividedReports i j = some (pairHeld i)) ∧
        (∀ i ∈ pair, ∀ j, dividedProposals i j = majority 1 dividedReports i) ∧
        majority 1 dividedProposals 0 = some true ∧
        majority 1 dividedProposals 1 = some false,
      two_deviators_divide⟩,
    ⟨"boundary/a-coin-that-is-always-false-leaves-the-followers-split",
      "With three followers holding two of true and one of false, the fourth process has reports and proposals under which the followers conform and, with the coin at false, each ends holding the bit it began with. A coin that always lands on false then never brings agreement. The premise on the coin is not redundant.",
      (∀ i ∈ trio, ∀ j, foreseenReports true i j = some (splitHeld true i)) ∧
        (∀ i ∈ trio, ∀ j,
          foreseenProposals true true i j = majority 1 (foreseenReports true) i) ∧
        (∀ k ∈ trio, adopt 1 (foreseenProposals true true) k false = splitHeld true k) ∧
        splitHeld true 0 ≠ splitHeld true 2,
      constant_coin_splits⟩]
  arguments := [agreementArgument, validityArgument, coinArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ideal_delivered
    · exact ideal_few
    · exact ideal_fair
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def networkPackage : AssumptionPackage premises :=
  ⟨"synchronous-network", "Every message sent is received in the step in which it is sent.",
    ["network/every-message-is-received-in-its-step"], by decide, by simp [premises]⟩

def faultPackage : AssumptionPackage premises :=
  ⟨"bounded-faults", "At most one of the four processes does not follow.",
    ["faults/at-most-one-process-deviates"], by decide, by simp [premises]⟩

def coinPackage : AssumptionPackage premises :=
  ⟨"fair-coin", "Each value of the common coin has probability at least a half.",
    ["coin/each-value-at-least-a-half"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [networkPackage, faultPackage, coinPackage], by decide⟩

end
end Dovetail.Examples.RandomisedAgreement
