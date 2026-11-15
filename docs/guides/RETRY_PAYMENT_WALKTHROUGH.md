# Worked protocol: atomic transfers with duplicate suppression

This is the end-to-end example in the [technical presentation](../../presentations/dovetail-introduction.pdf).
The complete definitions, properties and proofs are in
[RetryPayment.lean](../examples/RetryPayment.lean). Check them with:

```sh
lake env lean docs/examples/RetryPayment.lean
```

The example uses the real `Protocol.Service` and `Protocol.Program` interpreter.
It is checked directly as a service development; it does not add a production
arena, verification manifest or claim about an external payment implementation.

## Problem and state

A fixed payer transfers natural-number amounts to a fixed payee. A payment request
contains a key and an amount. A repeated key must not cause an additional transfer
after an earlier successful request recorded that key.

The state is $s=(b_p,b_q,H)$, where $b_p,b_q\in\mathbb N$ are the balances and
$H\subseteq\mathbb N$ is the finite set of successful request keys. With initial
funding $F$, the initial state is $(F,0,\varnothing)$.

The API has two request forms:

| Request | Reply | Effect |
| --- | --- | --- |
| `pay key amount` | `Bool` | Attempt a transfer; `true` means a new transfer occurred |
| `balances` | `Nat × Nat` | Return the current balances without changing state |

A `false` payment reply means no new transfer occurred. It does not distinguish
a duplicate from insufficient funds or deny that an earlier request succeeded.
Clients must interpret that reply according to this interface, rather than as an
unqualified statement that a payment failed.

## Mathematical transition and DSL implementation

For key $k$ and amount $a$, the state transition is

$$T_{k,a}(b_p,b_q,H)=
\begin{cases}
(b_p-a,b_q+a,H\cup\{k\}) & k\notin H\ \land\ a\le b_p,\\
(b_p,b_q,H) & \text{otherwise}.
\end{cases}$$

The successful branch returns `true`; the other branches return `false`.
`transfer` implements these cases directly. A successful zero-amount request also
records its key. A rejected request does not record a new key. Reusing a recorded
key with a different amount is still ignored.

`State` represents the triple with named fields; `Request` is an inductive type.
The `api` interface assigns a reply type to each request. `handle` dispatches the
request to either `transfer` or a balance query. `service funds` supplies the initial
state and wraps the deterministic handler result in `PMF.pure`.

The client `retry key amount` submits the same request twice, ignores the Boolean
replies, and queries the balances. From funding 10, a request with key 7 and amount
3 produces states $(10,0,\varnothing)$, $(7,3,\{7\})$, $(7,3,\{7\})$.
`retry_balances` proves that the client's returned balance law is the point mass
at $(7,3)$. This is a theorem about one concrete client; the conservation theorem
below quantifies over all clients.

## What the evaluator returns

For a `Program api X`, evaluation from state $s$ returns a `PMF (State × X)`.
Write this law as $\llbracket P\rrbracket_s$. In particular:

$$\llbracket\operatorname{call}(c,k)\rrbracket_s
=\operatorname{invoke}(c,s).\operatorname{bind}
  ((s',r)\mapsto\llbracket k(r)\rrbracket_{s'}).$$

The continuation $k$ receives the typed reply $r$ and executes against the new
state $s'$. It does not receive unrestricted access to the service state.
`Program.run` additionally samples the service's initial state.

The full law retains the final state. The concrete balance theorem uses `.map
Prod.snd` to select the client return value. A privacy theorem would need to make
the observer similarly explicit; this example proves no privacy result.

## Property: conservation of the total

Let $\operatorname{tot}(s)=b_p+b_q$. For a fixed client $P$, conservation means

$$\forall F,s,\ \forall(s',x)\in
\operatorname{supp}(\operatorname{eval}(\operatorname{service}(F),P,s)),
\qquad\operatorname{tot}(s')=\operatorname{tot}(s).$$

Support is the set of outcomes having nonzero probability mass. The property is
pointwise over possible outcomes, not merely an expected-value equality. $F$
chooses the initial distribution of the service; this particular `eval` call uses
the explicitly supplied state $s$, so its transitions do not depend on $F$.

The specification DSL here is Lean `Prop`:

```lean
def total (s : State) : Nat := s.payer + s.payee

def Conserves {X : Type} (p : Program api X) : Prop :=
  ∀ (funds : Nat) (s : State),
    ∀ out ∈ (p.eval (service funds) s).support,
      total out.1 = total s
```

`out.1` selects the final state and `out.2` the return value. The theorem
`every_client_conserves` proves this proposition for every program and every
return type `X`.

## Proof: one operation, then induction on programs

`transfer_conserves` splits the duplicate test and the sufficient-funds test.
The rejection cases are reflexive after unfolding the definition. In the
successful case, the guard supplies $a\le b_p$, so natural-number subtraction
satisfies

$$(b_p-a)+(b_q+a)=b_p+b_q.$$

Lean's `omega` tactic proves this arithmetic fact from the guard. The guard is
essential because natural-number subtraction truncates at zero.
`handle_conserves` then checks the two request forms: the payment case invokes
that lemma; the balance-query case is equality by definition.

The complete proof of `every_client_conserves` performs structural induction on
the `Program` syntax:

| Constructor | Inductive argument |
| --- | --- |
| `pure x` | The only supported result is `(s, x)`, so the total is unchanged |
| `call c next` | The handler preserves the total; the continuation's induction hypothesis preserves it from the handler's resulting state; compose those equalities |
| `sample count law next` | A supported final result must come from one supported sampled branch; use that branch's induction hypothesis |

The induction hypothesis covers every starting state of the continuation. This
is why it applies after the handler changes the balances. Randomized and adaptive
clients are included: branch choices and future requests are not assumed honest.
The presentation shows the complete Lean proof, imported from the source file.

Finally, `run_conserves` specializes the arbitrary starting state to
$(F,0,\varnothing)$ and unfolds the initial-state sampling:

$$\forall P,F,\ \forall(s',x)\in
\operatorname{supp}(\operatorname{run}(\operatorname{service}(F),P)),
\qquad\operatorname{tot}(s')=F.$$

## Property: duplicate requests have no new effect

`replay_ignored` proves that if $k\in H$, the complete handler result for that
payment is `(s, false)`, regardless of the supplied amount.
`transfer_idempotent` proves the immediate repetition property:

$$T_{k,a}(T_{k,a}(s))=T_{k,a}(s).$$

The return value is not asserted to repeat: the first payment may return `true`
and the repeated payment `false`. The idempotence equation concerns the state.

`handle_remembers` proves that every call preserves the old recorded-key set as
a subset of the new set. `every_client_remembers` lifts that fact to arbitrary
DSL clients. `delayed_replay_ignored` combines it with `replay_ignored`, so a
recorded key remains protected after any intervening client execution. The
intervening client may use randomness, query replies and other payment requests.

## Assumptions and scope

All service calls are atomic transitions of a trusted ledger. Calls carry no
authenticated identity; the API is the chosen interface for this fixed payer.
The theorem makes no claim about who is entitled to use it. Balances are public
through the balance query. The example has no explicit message loss, crash,
durable storage, network scheduler, transfer fee or concurrent non-atomic write.

Consequently, conservation and duplicate suppression do not establish payment
authorization, network liveness, crash durability, privacy or economic incentives.
The repeated-call client exercises a retry pattern; it is not a proof about a
particular unreliable transport. Such extensions need additional modeled
operations and their own preservation or refinement proofs.

The file prints the axiom dependencies of the displayed and top-level theorems.
They use only permitted standard Lean axioms, with no `sorryAx` or added logical
axiom. This teaching file is outside the production umbrella and has a separate
check command. The production module and certificate counts remain unchanged.
