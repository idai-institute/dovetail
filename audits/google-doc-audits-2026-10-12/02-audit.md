# Audit

Source: [dovetail Audit — Audit](https://docs.google.com/document/d/1uk2WMSEpfVpD5-vPNAhM0_Ysl10aCc7IOltbfnXBrcU/edit?tab=t.5diw8tt5nr5f)  
Imported: 2026-10-12T14:16:11Z  
Source last modified: 2026-10-12T10:06:30.961Z  
Status: imported source audit; findings have not been revalidated by this import.

---

This colour is Angelo.

🟩looks good
🟨 some risks
🟥 there are clear problems.



## Safety \[Angelo, Ema\]

#### Angelo report + Ema report

My personal take is that most of this property depends:

1. On the ARENA FOrmulation (the history state change can be *load-bearing*)

2. The security property. The user needs to know the exact security property, and it needs to be close to the formalization of the arena! I think this is the difficult part. We would need to audit also what security property is present.





The part in ` Trace.lean ` is a simplification of a pretty standard safety issue.



Claude says:

Lamport (1977), who described safety as "nothing bad ever happens," and Alpern & Schneider, Defining Liveness (1985):



▎ A trace property P is a safety property if every trace that violates P has a finite prefix after which no continuation can satisfy P.



So the general version is about a bad finite prefix, not a bad single state. The relationship is:

Always safe  ⊊  Alpern–Schneider safety



But personal take (validated with claude) if we set the state to be the history of the other states, then this works. and no problem we have.

But the real safety statement is the one in the arena that actually protocols implement.



I HAVE CHECKED THAT NO CASE STUDY USES THIS DEFINITION OF SAFETY. ITS LESS CLEAR WHY WE NEED TWO DEFS, I SUGGEST REMOVING THIS EASIER DEFINITION OF SAFETY, IT’S TOO GENERAL.



True, but that’s because that is the “catalogue” version of the prop (to match the doc P1-20) and targets traces.
On the other hand, ` Verification.lean ` targets a protocol model and all the runs it can produce.
I think both are useful and should stay: suppose a protocol does not satisfy the latter. We can still verify for what traces the former holds (we cannot if we do not have this distinction).

 RE: Sam has verified a lot of protocols, and didn’t use this, why so? My guess was that it was too general and detached from the arena to be used.





The ` Verification.lean ` also has the above problem of considering one state instead of the history. So it’s a minor problem.

It could be still messy, because it ultimately depends wheter the Arena formalism has such state or not. And it could be possible that the formalism doesn’t have such state.



A similar problem is present when we rely on the outputs, which are completely out of scope with the current model. For example in ` /InvisibleOutputs.lean: ` in branch [https://github.com/idai-institute/dovetail/tree/angelo-audit](https://github.com/idai-institute/dovetail/tree/angelo-audit) , knowing full state history should be enough.



Codex suggests:

&gt;

def HistorySafety (M : Model n)

    (good : M.arena.Types → M.arena.Hist → Prop) : Prop :=

  ∀ θ σ η, η ∈ M.context.environments →

    ∀ t, ∀ h ∈ (M.arena.run θ σ η t).support, good θ h



Claude suggests:

&gt;

def Safety (P : M.arena.Types → M.arena.Hist → Prop) : Prop :=

  ∀ θ σ η, η ∈ M.context.environments → ∀ t,

    ∀ h ∈ (M.arena.run θ σ η t).support, P θ h

Separating the threat model



P describes what counts as bad. Which runs are checked is a separate parameter, so it's cleaner to pull it out:



lean

def SafetyUnder (Adm : A.Types → A.Profile → A.Environment → Prop)

    (P : A.Types → A.Hist → Prop) : Prop :=

  ∀ θ σ η, Adm θ σ η → ∀ t, ∀ h ∈ (A.run θ σ η t).support, P θ h



Adm is the admissibility condition, i.e. which runs are considered. Examples:

- all σ and allowed environments, as Model.Safety does now;

- honest players run M.honest and only a coalition deviates, as Byzantine does;

- only θ in the prior's support.





Another solution is to propose a lifted history state that has every single state within it. But this is quite hacky.

Yes, I think this is how the property is supposed to be used; you just carry the past into the current state and verify the prop holds; in this sense, this property as so defined is elegant and minimal.

I asked Fable 5.1 to review all the cases where ` Verification.lean ` targets a protocol.
=== Fable’s review ===
 I checked all 7 places where Model.Safety is used: one is a real problem, one is a structural limit of the definition, and the other five are fine.

**1. Real problem: the sealed auction's conservation can't fail**



Dovetail/Examples/SealedAuction.lean:59:



lean

⟨"conservation/all-behavioral-executions", verificationModel.Safety (fun s =&gt; ledgerTotal s = 12)⟩



The label suggests "money is conserved in every execution." But look at how the money is defined (Auction.lean):



lean

def wallet (s) (i) := if settled ∧ i is winner then 3 - price else 3

def seller (s)     := if settled ∧ someone won then price else 0

def ledgerTotal s  := seller s + ∑ i, wallet s i



Balances aren't stored in the state. They're recomputed from the bids every time. The total is always 12 because of the arithmetic: 3 × 4 wallets, with the price moved from one wallet to the seller.



The proof confirms it. The invariant is proved like this:



lean

theorem funds\_invariant ... :=

  ⟨fun s \_ =&gt; conservation s, fun \_ s \_ \_ =&gt; conservation s⟩

--                                ^ ignores the step completely

theorem conservation (s : State) : ledgerTotal s = 12      -- true for EVERY state



Domino 2 never looks at the transition. conservation holds for every possible state, reachable or not. You could replace the auction's transition with anything, even a buggy one, and this requirement would still be certified.



So the safety claim is true, but it says nothing about the protocol's behaviour. It is really a fact about the payment formula: the settlement arithmetic balances. It can't catch double settlement or wrong charging, because there's no stored balance to get wrong.



Fix: keep the wallets in the state, have the transition update them, then prove conservation. Then the proof would depend on what the protocol actually does.



**2. Structural limit: agreement is only checked at one moment**



This affects Reliable Broadcast, Quorum Commit and Committee Handover:



lean

⟨"safety/actual-arena-agreement", model.Safety Agreement⟩

-- Agreement s := ∀ i j v w, decided i = some v → decided j = some w → v = w



Model.Safety can only check one state at a time, so this means "at any single moment, no two nodes disagree." It doesn't rule out "A decides 7 now, then later everyone switches to 8." The document warns about exactly this on p. 16 (P04: "a same-time condition can miss a protocol that switches everyone's decision together").



Not wrong overall: each of those bundles also proves the stronger across-time version separately (cross-time-agreement…, AllCoalitionPathsAgree, AllGuardedPathsAgree) plus finality. But the Model.Safety line on its own is weaker than its name suggests, and Model.Safety can't express the stronger version.

**Bottom line**



- The sealed auction is a real misspecification: a safety requirement that passes for any protocol, so it certifies nothing about execution.

- Agreement is a definition limit: Model.Safety only sees single states, so "agreement" through it is the weak, same-moment version. The bundles cover this with separate across-time theorems.







## 2. Agreement \[Ang, Sam\]





Looks broken, it seems like it strictly assumes that honest nodes are known. So should work when that assumption is ok. But this modelling seems to be valid only for that case!



====

I found one real gap in Agreement. It's written up in audit/02-agreement/Agreement.lean, which compiles under the resource limiter with no sorry and uses at most the three standard axioms. The README has a new code 2 row and section, and the file is marked "not checked by Angelo".



The property is correct when the faulty nodes are fixed in advance. It compares decisions across times, it's restricted to honest nodes, and it's used that way everywhere in the repo: ReliableBroadcast, the quorum protocols and CommitteeHandover all pass a fixed honest set.



The gap: adaptive corruption



The repo also models adaptive corruption (Protocol/AdaptiveThreat.lean), where an attacker corrupts nodes during the run. A node can then decide while honest, act on that decision, and be corrupted later. A fixed honest set can't handle this.





The fix: honesty that depends on time, counting only decisions made while the node was honest (AgreementWhileHonest honestAt). It rejects the first run and accepts the second. The repo's adaptive safety notion can't express this either: AdaptiveThreat.Request.Safety gives its invariant only w.state, not the corrupted set or the history

===.



## 3. Liveness, termination and response \[Ema, ?\]

### Termination promises more than it delivers. The word suggests "reaches done and stops there." The definition only says "reaches done at least once." When an alias's name suggests a stronger claim than its formula, readers will believe the stronger claim, so that's the real problem here. Nothing guarantees that after reaching “done”, it stays there, while “done”, which is a test on states, suggests that it will remain there.<br>
<br>
In fact, liveness and termination just re-use the def of eventually:<br>
def Eventually (P : S → Prop) (ρ : Trace S) : Prop := ∃ t, P (ρ t)<br>
def Liveness (good : S → Prop) : TraceProperty S := Eventually good<br>
def Termination (done : S → Prop) : TraceProperty S := Eventually done<br>
<br>
I would rather implement termination as a state after which nothing can happen. After asking Claude, it recommends defining something like:<br>
==== Fable 5.1 ====<br>
I'd keep Termination generic and make Quiescent one choice of done, not the definition itself.

### The definitions

### Dovetail/Properties/Trace.lean, next to WeakFairness, which also uses an enabled relation:

### *lean*

### */-- Reaches \`done\` and stays there forever. \`done\` is chosen per protocol:*

### *a recorded outcome, or \`Quiescent enabled\` when nothing is left to do. -/*

### *def Termination (done : S → Prop) : TraceProperty S := EventuallyAlways done*

### */-- No action is enabled: the system has nothing left to do. -/*

### *def Quiescent {Action : Type\*} (enabled : S → Action → Prop) (s : S) : Prop :=*

### *∀ a, ¬ enabled s a*

### Then "terminates" in the textbook sense is written:

### *lean*

### *Termination (Quiescent enabled) ρ*

### *-- "from some step on, no action is ever enabled again"*

### Why not define Termination directly as quiescence:

### - Some protocols never go quiet but still finish. A faulty node in broadcast can keep sending messages forever. Honest nodes have still finished once they've delivered. For those, done := all honest delivered is the right choice, and quiescence never happens.

### - Protocols with a done field already have persistence proved. Auction settlement and budgeting's outcome are examples. Forcing quiescence on them would add work for nothing.

### Where Quiescent goes

### In Properties/Trace.lean, for three reasons:

### - It's a predicate on states, like the other catalogue ingredients, and it sits next to WeakFairness, which takes the same enabled argument.

### - Temporal.lean is the wrong place. It only contains operators over time (Always, Eventually, …) and knows nothing about actions.

### - It's the catalogue file the documentation points to, so Quiescent becomes part of the shared vocabulary.



## 4. Finality and persistence \[Ang, Ema\]



Reading this, looks good to me. The problem is that it’s very general and NOT USED IN ANY CASE STUDY. So, we should look at the statement in the case study.



I think the most important pitfall here is avoided: if nothing is ever finalized, Finality is trivially true. It never promises that anything gets finalized. 
I agree with Angelo that the prop is never used, but it is implemented correctly. On the other hand, a similar property is used in Protocol.CoalitionSafety.lean:11, which states that if nodes agree at every single moment and decisions persist, then they agree across time.

Claude recommendations:
======
1. Add the missing step lemma. Every protocol proves persistence one step at a time (decision\_final). Nothing turns "one step can't undo it" into Finality, so agreement\_of\_persistence re-proves it by hand. A lemma for this:



lean

*/-- One step never removes a finalized value ⇒ Finality on the whole run. -/*

*theorem finality\_of\_step {finalized : S → Key → Value → Prop} {ρ : Trace S}*

    *(step : ∀ t k v, finalized (ρ t) k v → finalized (ρ (t + 1)) k v) :*

    *Finality finalized ρ := by*

  *intro t u le k v old*

  *induction u, le using Nat.le\_induction with*

  *| base =&gt; exact old*

  *| succ u \_ ih =&gt; exact step u k v ih*



2. Add uniqueness. The document says a useful settlement needs persistence and uniqueness (p. 25), but the catalogue only has the first. Proposed:



lean

*/-- At most one finalized value per key at any time. -/*

*def FinalUnique (finalized : S → Key → Value → Prop) : TraceProperty S :=*

  *Always (fun s =&gt; ∀ k v w, finalized s k v → finalized s k w → v = w)*



Finality plus FinalUnique gives "settled and unambiguous."



3. Make agreement\_of\_persistence take Finality. Its persistent premise is a hand-written copy of the step version. Rewriting it to use finality\_of\_step connects the catalogue name to the one place where persistence actually does work in a proof.



4. Restate broadcast's finality with the catalogue name. The broadcast requirement is already the exact formula, so this needs no proof work, just rfl:



lean

*⟨"finality/accepted-value-persists",*

  *∀ run : Run config, Properties.Finality (fun s i v =&gt; s.delivered i = some v) run.state⟩*



5. Add a lemma for frozen states. The auction, sealed mechanism and assurance prove "the whole state freezes." A lemma that a frozen state gives Finality for any finalized test would let those results count as finality too.

=====





## 6. Authentication, integrity and no fabrication \[Ema, ?\]<br>
<br>
Makes sense to me, especially the InjectiveAuthentication, which forces an event/commit to be bound with a unique witness. In this sense, I am not entirely sure why Authentication exists, as it allows, if used improperly (e.g., a payment system), to drain the sender’s account by accepting the transaction multiple times.<br>
<br>
With that being said, both properties look correct to me.



## 7. Atomicity and transaction resolution \[Ang, Ema\]



It ultimately depends on whether the Arena formalism has such a state or not. With the current take, we can have clearly broken proofs:

Ok, this one is more complex than the previous ones.



  *def Atomicity … (ρ : Trace S) : Prop :=*

    *AllOrNoneEffects participants effect ρ ∧*

    *(∀ t tx i, i ∈ participants tx → effect (ρ t) tx i → committed tx (ρ t)) ∧*

    *(∀ t tx, committed tx (ρ t) → ∀ i ∈ participants tx, effect (ρ t) tx i) ∧*

    *(∀ t tx, aborted tx (ρ t) → ¬ committed tx (ρ t) ∧ ∀ i ∈ participants tx, ¬ effect (ρ t) tx i)*



  *def TransactionResolution … := ∀ tx, LeadsTo (started tx) (fun s =&gt; committed tx s ∨ aborted tx s) ρ*

  *def ExclusiveResolution … := ∀ t tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ t))*

Just to be sure I understand so you can take my comments seriously, here’s a breakdown of the lean prop:

*1* The AllOrNoneEffects acts as a classical transactional-db operation: either all the ops are executed, or nothing is committed and so the original state is preserved/reverted.

2 if something takes “effect”, then the “commit” follows.
3 if something is committed for all players, then it takes effect (for all of them), so with the one above, it states that effect iff commit
4 if anything (for a player) is aborted, then it is not committed for that player AND it has no effect for **any** player.

**Claude tells me that 2 and 3 together make 1 redundant.**
**It suggests this more compact formula**
*∀ t, x:   (∀ i ∈ Nₓ,  Eᵢ(ρ(t), x)  ⇔  Cₓ(ρ(t)))   ∧   ¬(Cₓ(ρ(t)) ∧ Aₓ(ρ(t)))*
In words: at every step, each participant has the effect exactly when the transaction is committed, and an aborted transaction is not committed.

=== Claude inspection ===

  1. No link between steps. Each state is judged alone, so a commit that is later reversed, or an abort followed by a commit,

     passes.

  2. Too strict inside a state. Effect ⇔ committed at every step rejects a correct two-phase commit while the decision is being

     applied.

  3. One-moment resolution. A transaction only needs to be decided at a single step.

  4. Abort-all allowed. Nothing ever requires a commit.

  5. Vacuity. Everything holds if no transaction ever starts.

  6. Free predicates. The meaning depends on what the caller plugs in. That is by design and stays.

A formula that fixes the issues:

  *import Dovetail.Properties.Trace*



  *namespace Dovetail.Properties*

  *open Temporal*

  *variable {S Player Tx : Type\*}*



  */-- (S1) A decision, once made, stays. -/*

  *def StableDecision (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=*

    *∀ tx t u, t ≤ u →*

      *(committed tx (ρ t) → committed tx (ρ u)) ∧ (aborted tx (ρ t) → aborted tx (ρ u))*



  */-- (S3) No participant has the effect of an uncommitted transaction. -/*

  *def NoEffectWithoutCommit (participants : Tx → Set Player)*

      *(effect : S → Tx → Player → Prop) (committed : Tx → S → Prop) (ρ : Trace S) : Prop :=*

    *∀ t tx, ∀ i ∈ participants tx, effect (ρ t) tx i → committed tx (ρ t)*



  */-- (S4) An effect, once applied, stays. -/*

  *def DurableEffects (participants : Tx → Set Player)*

      *(effect : S → Tx → Player → Prop) (ρ : Trace S) : Prop :=*

    *∀ tx t u, t ≤ u → ∀ i ∈ participants tx, effect (ρ t) tx i → effect (ρ u) tx i*



  */-- Safety half: S1 to S4. Permits a commit that is still being applied. -/*

  *structure AtomicSafety (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)*

      *(committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop where*

    *stable : StableDecision committed aborted ρ*

    *exclusive : ExclusiveResolution committed aborted ρ                       -- (S2)*

    *justified : NoEffectWithoutCommit participants effect committed ρ*

    *durable : DurableEffects participants effect ρ*



  */-- (L1) A commit eventually reaches every participant. -/*

  *def CommitCompletion (participants : Tx → Set Player)*

      *(effect : S → Tx → Player → Prop) (committed : Tx → S → Prop) (ρ : Trace S) : Prop :=*

    *∀ tx, LeadsTo (committed tx) (fun s =&gt; ∀ i ∈ participants tx, effect s tx i) ρ*



  */-- (V1) An abort needs an earlier recorded cause. -/*

  *def JustifiedAbort (reason aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=*

    *∀ t tx, aborted tx (ρ t) → ∃ u ≤ t, reason tx (ρ u)*



  */-- (V2) Every transaction is started in some admitted run. -/*

  *def Startable (runs : Set (Trace S)) (started : Tx → S → Prop) : Prop :=*

    *∀ tx, ∃ ρ ∈ runs, ∃ t, started tx (ρ t)*



=== End of Claude ===



### ExclusiveResolution is Broken



It looks like the exclusivity part is completely broken. We should try to fix this with a stronger interface for that.



We have examples of cases breaking here: [https://github.com/idai-institute/dovetail/blob/angelo-audit/audit/07-atomicity-transaction-resolution/ExclusiveResolution.lean](https://github.com/idai-institute/dovetail/blob/angelo-audit/audit/07-atomicity-transaction-resolution/ExclusiveResolution.lean)





Claude suggests this change:



===



What's wrong



lean

def ExclusiveResolution (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=

  ∀ t tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ t))      -- same t on both sides



"Committed" and "aborted" are evaluated at the same time t. Exclusivity is really about the whole run: a transaction should have one outcome, ever. A run that aborts at t = 1 and commits at t = 3 never has both at once, so it passes.



The fix: one more time variable



lean

def ExclusiveOutcome (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=

  ∀ t u tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ u))



===



### TransactionResolution looks correct to Angelo







## 10

The property looks like it’s reused multiple times. I don’t think there is a meaning of stating one generally, if then it’s not usable for the specific instance check!

The main problem with the dominance





| **Definition** | **Location** | **What it ranges over** | **Used by** |
| --- | --- | --- | --- |
| StrategicGame.Dominant / DominantProfile | GameTheory.lean:24-26 | The game's Strategy type, against every profile of the others | Finance/Stablecoin/Run.lean (exit\_dominant) |
| Sealed.Dominant | Mechanisms/Sealed.lean:98 | Every report including abstention, for every valuation profile | The mechanism case studies (HousingCore, FacilityLocation, PublicProjectCore, SponsoredSearchCore, Procurement, BilateralTrade, Combinatorial, CostSharing, …) |
| MultiUnit.DSIC | Mechanisms/MultiUnit/Model.lean:47 | Every normalized monotone valuation as both truth and lie | The multi-unit auctions |



mina There is a similar problem with just restatement of the definitions, and usage of those definitions. The following is for ExPostIC





| **Definition** | **Location** | **Relation to ExPostIC** | **Used by** |
| --- | --- | --- | --- |
| Sealed.ReportNash | Mechanisms/Equilibrium.lean:11 | The same idea for sealed mechanisms: honest reports are a Nash equilibrium at every valuation profile | PeerPrediction, CongestionRouting, BandwidthMarket, tests/UseCaseRegressions.lean |
| Sealed.ReportNashAt | Mechanisms/Supported.lean:11 | The same check at one valuation profile | Mechanisms/Supported.lean |
| Bayesian.BayesianIC | Bayesian.lean:42 | Weaker: truth optimal in expectation over a prior, ε-approximate, only for types the prior supports | Bayesian examples |
| ContinuousBayesian.BayesianIC | ContinuousBayesian.lean:60 | The same, for continuous priors | Continuous examples |
| InterimIncentiveInequality | GameTheory.lean:122 | Interim (Bayesian) version, with expectations supplied separately | — |
| StrategicGame.Dominant, Sealed.Dominant, MultiUnit.DSIC | *See earlier* | Stronger: truth optimal against any reports | As listed earlier |
| Model.Incentive / ViewIncentive, OperationalContext.RobustNash / MemoryNash, ThreatContext.Incentive | Verification, OperationalContext, ThreatContext | Nash on actual protocol executions | Case-study certificates |





## 11. Nash and epsilon-Nash incentive compatibility

FullImplementation

The notion of equilibrium is too general in full implementation, and that should be further checked! Currently it is not, and this is risky.



 RobustNash only sees up to the horizon. This might be some assumption we need to know. But ok for verification purposes.

TODO: We should try to understand what to make of all the definitions that are unused. Full and Weak Implementation are both unused.





## 12. Coalition resistance

The CoalitionModel and all the related properties seem to be correct, but it is so broad that the modelling is likely to be wrong.
