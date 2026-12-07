import Dovetail.Examples.DiningCryptographersCertificate
import Dovetail.Protocol.Assumptions

/-! Deployment obligations for the three-party dining cryptographers, as typed
premises instead of prose.

An `Installation` is what actually runs: what each party's code can read of each
coin, the code each party runs, and the transcript each party receives. The
parties speak in turn and each party's code is handed the announcements already
made, so that an installation is free to violate simultaneity. A `Platform` adds
the law of the coins actually dealt.

Five premises say that a platform matches the model: fair coins, each party
reading only its own two coins, no announcement depending on another, code
conformance, and transcript agreement. Three arguments state what follows and
from which premises:

* the table has the law of the arena's execution (no broadcast premise);
* every party learns whether someone paid (no premise on the coin law);
* a cryptographer who did not pay cannot tell which of the other two did (all five).

Two established boundaries show that the simultaneity premise and the
coin-secrecy premise are not redundant. The installations are executable; the
demo runs them. -/
namespace Dovetail.Examples.DiningCryptographers
open Verification
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

/-- What party `i` is meant to be able to read: the coin it shares with each
neighbour, and nothing of the coin opposite. -/
def visible (i : Fin 3) (coins : Coins) : Fin 3 → Option Bool :=
  fun j => if j = i + 1 then none else some (coins j)

/-- The specified program of party `i`: `speak` applied to its payer bit and its
two coins. A coin that could not be read counts as `false`. -/
def decided (i : Fin 3) (bit : Bool) (seen : Fin 3 → Option Bool) : Bool :=
  speak bit ((seen i).getD false, (seen (i + 2)).getD false)

/-- The public result: whether an odd number of announcements are `true`. -/
def parity (said : Fin 3 → Bool) : Bool := Bool.xor (Bool.xor (said 0) (said 1)) (said 2)

/-- What is installed at the table. -/
structure Installation where
  /-- What the code of each party can read of each coin. -/
  reads : Fin 3 → Coins → Fin 3 → Option Bool
  /-- The code of each party: its payer bit, what it read, and the
  announcements already made when its turn comes. -/
  program : Fin 3 → Bool → (Fin 3 → Option Bool) → List Bool → Bool
  /-- The transcript each party receives, given the announcements made. -/
  delivered : Fin 3 → (Fin 3 → Bool) → Fin 3 → Bool

namespace Installation

/-- The announcements already made when each party's turn comes. -/
def heard (s : Installation) (θ : Fin 3 → Bool) (coins : Coins) : Fin 3 → List Bool :=
  let first := s.program 0 (θ 0) (s.reads 0 coins) []
  let second := s.program 1 (θ 1) (s.reads 1 coins) [first]
  ![([] : List Bool), [first], [first, second]]

/-- The announcements made in one round with payer bits `θ` and the given coins. -/
def announced (s : Installation) (θ : Fin 3 → Bool) (coins : Coins) : Fin 3 → Bool :=
  fun i => s.program i (θ i) (s.reads i coins) (s.heard θ coins i)

/-- Everything party `i` observes: what it read, its payer bit, and the
transcript it received. -/
def observes (s : Installation) (i : Fin 3) (θ : Fin 3 → Bool) (coins : Coins) :
    (Fin 3 → Option Bool) × Bool × (Fin 3 → Bool) :=
  (s.reads i coins, θ i, s.delivered i (s.announced θ coins))

end Installation

/-- The installation the model describes. -/
def specified : Installation where
  reads := visible
  program := fun i bit seen _ => decided i bit seen
  delivered := fun _ said => said

/-- The third party speaks last and announces the exclusive-or of what it heard. -/
def rushing : Installation where
  reads := visible
  program := fun i bit seen heard =>
    if i = 2 then heard.foldl Bool.xor false else decided i bit seen
  delivered := fun _ said => said

/-- Every party can read all three coins; the code is the specified one. -/
def exposed : Installation where
  reads := fun _ coins j => some (coins j)
  program := fun i bit seen _ => decided i bit seen
  delivered := fun _ said => said

/-- What party `i` reads, rebuilt from its two coins. -/
def hold (i : Fin 3) (left right : Bool) : Fin 3 → Option Bool :=
  fun j => if j = i + 1 then none else if j = i then some left else some right

/-- The observation on a conforming installation, as a relabelling of `transcriptState`. -/
def shape (i : Fin 3) (state : Bool × Bool × Bool × (Fin 3 → Bool)) :
    (Fin 3 → Option Bool) × Bool × (Fin 3 → Bool) :=
  (hold i state.1 state.2.1, state.2.2.1, state.2.2.2)

set_option maxHeartbeats 0 in
/-- On what a party is meant to read, the specified program announces `speak` of its payer bit
and its two coins. -/
theorem decided_visible : ∀ (i : Fin 3) (bit : Bool) (coins : Coins),
    decided i bit (visible i coins) = speak bit (coins i, coins (i + 2)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- What a party is meant to read is fixed by its own two coins. -/
theorem visible_hold : ∀ (i : Fin 3) (coins : Coins) (j : Fin 3),
    visible i coins j = hold i (coins i) (coins (i + 2)) j := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Without simultaneity the last speaker controls the result: on the `rushing`
installation the parity is even whoever paid. -/
theorem rushing_cancels : ∀ (a : Payer) (coins : Coins),
    parity (rushing.announced (paid a) coins) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Without coin secrecy there is no anonymity: a party that reads all three
coins observes something different for each payer. -/
theorem exposed_identifies : ∀ (i : Fin 3) (a b : Payer) (coins coins' : Coins),
    exposed.observes i (paid a) coins = exposed.observes i (paid b) coins' → a = b := by
  decide +kernel

/-- On an installation that reads the right coins, ignores what was heard and
runs the specified code, the announcements are those of the protocol. -/
theorem Installation.announced_eq (s : Installation)
    (reads : ∀ i coins, s.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard, s.program i bit seen heard = s.program i bit seen [])
    (code : ∀ i bit seen, s.program i bit seen [] = decided i bit seen)
    (θ : Fin 3 → Bool) (coins : Coins) :
    s.announced θ coins = fun i => speak (θ i) (coins i, coins (i + 2)) := by
  funext i
  show s.program i (θ i) (s.reads i coins) (s.heard θ coins i) =
    speak (θ i) (coins i, coins (i + 2))
  rw [alone i (θ i) (s.reads i coins) (s.heard θ coins i), code, reads, decided_visible]

/-- With transcript agreement as well, every party computes the right result,
whatever coins were dealt. -/
theorem Installation.parity_received (s : Installation)
    (reads : ∀ i coins, s.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard, s.program i bit seen heard = s.program i bit seen [])
    (code : ∀ i bit seen, s.program i bit seen [] = decided i bit seen)
    (agree : ∀ i said, s.delivered i said = said)
    (a : Payer) (coins : Coins) (i : Fin 3) :
    parity (s.delivered i (s.announced (paid a) coins)) = decide (a ≠ Payer.nobody) := by
  have said : s.announced (paid a) coins = declares a coins :=
    s.announced_eq reads alone code (paid a) coins
  rw [agree, said]
  exact odd_iff_paid a coins

/-- With transcript agreement as well, what party `i` observes is a relabelling
of the observation used by `transcript_anonymity`. -/
theorem Installation.observes_eq (s : Installation)
    (reads : ∀ i coins, s.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard, s.program i bit seen heard = s.program i bit seen [])
    (code : ∀ i bit seen, s.program i bit seen [] = decided i bit seen)
    (agree : ∀ i said, s.delivered i said = said)
    (i : Fin 3) (a : Payer) :
    s.observes i (paid a) = fun coins => shape i (transcriptState i a coins) := by
  funext coins
  have said : s.announced (paid a) coins = declares a coins :=
    s.announced_eq reads alone code (paid a) coins
  have seen : s.reads i coins = hold i (coins i) (coins (i + 2)) :=
    (reads i coins).trans (funext (visible_hold i coins))
  show (s.reads i coins, paid a i, s.delivered i (s.announced (paid a) coins)) =
    (hold i (coins i) (coins (i + 2)), paid a i, declares a coins)
  rw [agree, said, seen]

noncomputable section

/-- A deployment: the law of the coins actually dealt, and what is installed. -/
structure Platform where
  coins : PMF Coins
  installed : Installation

/-- Fair coins and the specified installation. -/
def ideal : Platform := ⟨PMF.uniformOfFintype Coins, specified⟩

/-- Law of the table after the round: the coins dealt and the announcements made. -/
def Platform.table (p : Platform) (θ : Fin 3 → Bool) : PMF Table :=
  p.coins.map (fun coins => ((coins, some (p.installed.announced θ coins)) : Table))

/-- Law of everything party `i` observes in the round. -/
def Platform.observation (p : Platform) (i : Fin 3) (θ : Fin 3 → Bool) :
    PMF ((Fin 3 → Option Bool) × Bool × (Fin 3 → Bool)) :=
  p.coins.map (p.installed.observes i θ)

/-- Under the four premises that do not concern the broadcast, the table of the
platform has the law of the arena's execution, for every vector of payer bits. -/
theorem Platform.table_eq (p : Platform)
    (uniform : p.coins = PMF.uniformOfFintype Coins)
    (reads : ∀ i coins, p.installed.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard,
      p.installed.program i bit seen heard = p.installed.program i bit seen [])
    (code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen)
    (θ : arena.Types) :
    p.table θ = (arena.run θ honest environment 1).map History.current := by
  have said : p.installed.announced θ = fun coins i => speak (θ i) (coins i, coins (i + 2)) :=
    funext (p.installed.announced_eq reads alone code θ)
  show p.coins.map (fun coins => ((coins, some (p.installed.announced θ coins)) : Table)) = _
  rw [uniform, said]
  exact (actual_arena θ).symm

/-- On a deployment with uniform coins, in which each party reads only what it is meant to, runs
the specified program whatever it hears, and hears the announcements as they were made, each
party's observation for a given payer has the law of the model's transcript state, relabelled. -/
theorem Platform.observation_eq (p : Platform)
    (uniform : p.coins = PMF.uniformOfFintype Coins)
    (reads : ∀ i coins, p.installed.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard,
      p.installed.program i bit seen heard = p.installed.program i bit seen [])
    (code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen)
    (agree : ∀ i said, p.installed.delivered i said = said)
    (i : Fin 3) (a : Payer) :
    p.observation i (paid a) = (Sampling.law (transcriptState i a)).map (shape i) := by
  show p.coins.map (p.installed.observes i (paid a)) =
    ((PMF.uniformOfFintype Coins).map (transcriptState i a)).map (shape i)
  rw [uniform, p.installed.observes_eq reads alone code agree i a, PMF.map_comp,
    Function.comp_def]

/-- Under all five premises, a cryptographer who did not pay observes the same
law whichever of the other two paid. -/
theorem Platform.observer_anonymity (p : Platform)
    (uniform : p.coins = PMF.uniformOfFintype Coins)
    (reads : ∀ i coins, p.installed.reads i coins = visible i coins)
    (alone : ∀ i bit seen heard,
      p.installed.program i bit seen heard = p.installed.program i bit seen [])
    (code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen)
    (agree : ∀ i said, p.installed.delivered i said = said)
    (i : Fin 3) (a b : Payer) (ha : a ≠ Payer.nobody) (hb : b ≠ Payer.nobody)
    (nota : a ≠ payerOf i) (notb : b ≠ payerOf i) :
    p.observation i (paid a) = p.observation i (paid b) := by
  rw [p.observation_eq uniform reads alone code agree i a,
    p.observation_eq uniform reads alone code agree i b,
    transcript_anonymity i a b ha hb nota notb]

def premises : List (Premise Platform) := [
  ⟨"coins/uniform-and-independent",
    "The three coins actually dealt are uniform and independent. Coin generation is not modelled; a biased or correlated source falsifies this premise, and the certificate's biased-coin boundary shows what is then lost.",
    fun p => p.coins = PMF.uniformOfFintype Coins⟩,
  ⟨"coins/each-party-reads-only-its-two",
    "The code of each party can read the coin it shares with each neighbour and nothing of the third coin. This is the secrecy of the key material against the other party at the table.",
    fun p => ∀ i coins, p.installed.reads i coins = visible i coins⟩,
  ⟨"round/no-announcement-depends-on-another",
    "No party's announcement depends on announcements already made in the round. A commit-then-reveal round is the intended means and is not modelled.",
    fun p => ∀ i bit seen heard,
      p.installed.program i bit seen heard = p.installed.program i bit seen []⟩,
  ⟨"party/code-conformance",
    "Having heard nothing, the code of each party announces the exclusive-or of the two coins it read and its payer bit. This is conformance of the code that runs, not a claim that a party supplies its true payer bit.",
    fun p => ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen⟩,
  ⟨"broadcast/transcript-agreement",
    "Every party receives exactly the announcements made. Reliable broadcast is the intended means and is not composed here.",
    fun p => ∀ i said, p.installed.delivered i said = said⟩]

def transcriptArgument : Argument Platform premises where
  name := "deployment/table-has-the-arena-law"
  description := "For every vector of payer bits, the coins dealt and the announcements made on the platform have the law of the arena's execution. Transcript agreement is not needed."
  dependencies := ["coins/uniform-and-independent", "coins/each-party-reads-only-its-two",
    "round/no-announcement-depends-on-another", "party/code-conformance"]
  known := by simp [premises]
  conclusion p := ∀ θ : arena.Types,
    p.table θ = (arena.run θ honest environment 1).map History.current
  proof p evidence := by
    have uniform : p.coins = PMF.uniformOfFintype Coins :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have reads : ∀ i coins, p.installed.reads i coins = visible i coins :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have alone : ∀ i bit seen heard,
        p.installed.program i bit seen heard = p.installed.program i bit seen [] :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    exact p.table_eq uniform reads alone code

def resultArgument : Argument Platform premises where
  name := "deployment/every-party-learns-whether-someone-paid"
  description := "Whatever coins are dealt, the parity of the transcript each party receives is odd exactly when one of the three paid. No premise on the coin law is needed."
  dependencies := ["coins/each-party-reads-only-its-two",
    "round/no-announcement-depends-on-another", "party/code-conformance",
    "broadcast/transcript-agreement"]
  known := by simp [premises]
  conclusion p := ∀ (a : Payer) (coins : Coins) (i : Fin 3),
    parity (p.installed.delivered i (p.installed.announced (paid a) coins)) =
      decide (a ≠ Payer.nobody)
  proof p evidence := by
    have reads : ∀ i coins, p.installed.reads i coins = visible i coins :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have alone : ∀ i bit seen heard,
        p.installed.program i bit seen heard = p.installed.program i bit seen [] :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have agree : ∀ i said, p.installed.delivered i said = said :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact p.installed.parity_received reads alone code agree

def anonymityArgument : Argument Platform premises where
  name := "deployment/non-payer-cannot-tell-which-other-paid"
  description := "A cryptographer who did not pay observes the same law, over what it read, its payer bit and the transcript it received, whichever of the other two paid. All five premises are used."
  dependencies := ["coins/uniform-and-independent", "coins/each-party-reads-only-its-two",
    "round/no-announcement-depends-on-another", "party/code-conformance",
    "broadcast/transcript-agreement"]
  known := by simp [premises]
  conclusion p := ∀ (i : Fin 3) (a b : Payer), a ≠ Payer.nobody → b ≠ Payer.nobody →
    a ≠ payerOf i → b ≠ payerOf i → p.observation i (paid a) = p.observation i (paid b)
  proof p evidence := by
    have uniform : p.coins = PMF.uniformOfFintype Coins :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have reads : ∀ i coins, p.installed.reads i coins = visible i coins :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have alone : ∀ i bit seen heard,
        p.installed.program i bit seen heard = p.installed.program i bit seen [] :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have code : ∀ i bit seen, p.installed.program i bit seen [] = decided i bit seen :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have agree : ∀ i said, p.installed.delivered i said = said :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact p.observer_anonymity uniform reads alone code agree

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/last-speaker-can-cancel-the-result",
      "On an installation whose third party speaks last and announces the exclusive-or of what it heard, the parity is even whoever paid. The simultaneity premise is not redundant.",
      ∀ (a : Payer) (coins : Coins), parity (rushing.announced (paid a) coins) = false,
      rushing_cancels⟩,
    ⟨"boundary/reading-the-third-coin-identifies-the-payer",
      "On an installation whose parties can read all three coins, a party's observation differs for any two payers. The coin-secrecy premise is not redundant.",
      ∀ (i : Fin 3) (a b : Payer) (coins coins' : Coins),
        exposed.observes i (paid a) coins = exposed.observes i (paid b) coins' → a = b,
      exposed_identifies⟩]
  arguments := [transcriptArgument, resultArgument, anonymityArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact fun _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ => rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def installationPackage : AssumptionPackage premises :=
  ⟨"conforming-installation",
    "What is installed matches the model: each party reads only its two coins, no announcement depends on another, and the code is the specified one. Nothing is assumed about the coin law or the broadcast.",
    ["coins/each-party-reads-only-its-two", "round/no-announcement-depends-on-another",
      "party/code-conformance"], by decide, by simp [premises]⟩

def coinPackage : AssumptionPackage premises :=
  ⟨"fair-coins", "The coins dealt are uniform and independent.",
    ["coins/uniform-and-independent"], by decide, by simp [premises]⟩

def broadcastPackage : AssumptionPackage premises :=
  ⟨"agreed-broadcast", "Every party receives exactly the announcements made.",
    ["broadcast/transcript-agreement"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [installationPackage, coinPackage, broadcastPackage], by decide⟩

end
end Dovetail.Examples.DiningCryptographers
