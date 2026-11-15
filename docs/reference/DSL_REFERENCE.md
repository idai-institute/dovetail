# DSL reference

Dovetail has several related semantic languages. Each addresses a different
level of protocol description; the shared host language is Lean. See the
[runnable tutorial](../guides/GETTING_STARTED.md) before using the reference below.

## Typed clients and services

Source: [`Protocol.Language`](../../Dovetail/Protocol/Language.lean).

```lean
structure Interface where
  Call : Type
  Reply : Call → Type
```

`Reply` may depend on the request: a bid submission can return an admission result
while a balance query returns a number. A `Service I` supplies a state type,
initial `PMF` and `invoke c : State → PMF (State × I.Reply c)`.

| `Program I X` constructor | Meaning |
| --- | --- |
| `pure x` | Return a result without changing service state |
| `call c next` | Invoke request `c`, then continue with its typed reply |
| `sample n law next` | Sample from `PMF (Fin n)`, then continue |

Programs are terminating interaction trees with arbitrary Lean data and
continuations. Infinite reply domains mean termination does not by itself give
a uniform finite bound on the number of calls. The semantic language admits
noncomputable laws; an executable sampler needs its own implementation.
[`Protocol.Executable`](../../Dovetail/Protocol/Executable.lean) now provides a
checked finite bit-tape fragment with explicit random tapes and table queries.
Its native interpreter and DSL lowering agree with the costed machine on the
complete result configuration. [Work bounds](../../Dovetail/Protocol/Executable/Cost.lean)
include serialization/reply bytes; successful termination remains a separate
obligation. This does not extract arbitrary shallow-DSL continuations. See the
[runnable example](../examples/ExecutableFragment.lean).

The interpreter retains service state across calls:

$$\begin{aligned}
\llbracket\operatorname{pure}(x)\rrbracket_s&=\delta_{(s,x)},\\
\llbracket\operatorname{call}(c,k)\rrbracket_s
&=\operatorname{invoke}(c,s).\operatorname{bind}
  ((s',r)\mapsto\llbracket k(r)\rrbracket_{s'}),\\
\llbracket\operatorname{sample}(p,k)\rrbracket_s
&=p.\operatorname{bind}(z\mapsto\llbracket k(z)\rrbracket_s).
\end{aligned}$$

`Program.run` first samples the service's initial state. It returns a law on
**state × result**, not just the client result. `Program.observe` explicitly maps
that law to a chosen observation. Privacy depends on that chosen projection.

The request type describes syntax. Authentication, permissions, insufficient
funds, exhausted budgets and malformed requests must be handled by the service;
honest client code alone cannot enforce them against arbitrary callers.

## Composition and refinement

| API | Guarantee or role |
| --- | --- |
| `Program.bind`, `eval_bind` | Sequential composition agrees with probabilistic sequencing |
| `Program.link` | Replace each high-level request by a lower-level program |
| `Program.implemented` | Service defined by those lower-level implementations |
| `eval_link`, `run_link` | Exact equality of full state/result laws, for every client |
| `Interface.sum` | Disjoint typed request ports |
| `Service.parallel`, `parallel_preserves` | Product state, independent initialization, preservation under interleaved calls |
| [`Protocol.Refinement`](../../Dovetail/Protocol/Refinement.lean) | Relational proof rules for relating different services |
| [`Protocol.OpenRefinement`](../../Dovetail/Protocol/OpenRefinement.lean) | Simulate every concrete port across different interfaces; preserve full concrete call/reply traces and independently supplied observers |
| [`Refinement.Stuttering`](../../Dovetail/Refinement/Stuttering.lean) | Safety under internal steps; ranked progress produces infinite abstract executions |
| [`Refinement.FairService`](../../Dovetail/Refinement/FairService.lean) | Ranked service interspersed with unbounded finite fair pauses |
| [`Refinement.PathLaw`](../../Dovetail/Refinement/PathLaw.lean) | Infinite probability-law correspondence derived from local Markov simulations |
| [`Protocol.Script`](../../Dovetail/Protocol/Script.lean) | Deterministic command lists interpreted by the same `Program` semantics |
| [`Protocol.Cost`](../../Dovetail/Protocol/Cost.lean) | Explicit cost accounting and program bounds |

`run_link` proves
$\operatorname{run}(S,\operatorname{link}(p,c))=
\operatorname{run}(\operatorname{implemented}(S,c),p)$.
The state on both sides is the lower service's state. Disjoint service composition
does not model shared storage unless that sharing is represented explicitly.

The [threat/refinement guide](../theory/THREAT_PRIVACY_REFINEMENT.md) gives the precise
contracts, counterexamples and measure/cost boundaries. Shared static threat
contexts and the adaptive corruption/rushing runtime are separate explicit
execution adapters; existing certificates keep their original stated scope.

## Local processes and private memory

Source: [`Protocol.Process`](../../Dovetail/Protocol/Process.lean).

`Local View Action Memory` describes one activation:

| Constructor | Meaning |
| --- | --- |
| `emit action memory` | Emit an action and retain the next private memory |
| `wait memory` | Emit the specified idle action and retain memory |
| `observe next` | Read the activation's supplied view |
| `random n law next` | Finite-support random choice |
| `sample law next` | Semantic sampling on `Action × Memory` |

A `Process Private View Action Memory` has an initial memory law and a `resume`
function. Repeated activation represents continuing protocols. Within one
activation, repeated `observe` operations read the same supplied view.

`Process.compile` yields a private-memory controller. `Processes.run` executes
activated local programs and retains inactive participants' memory. The theorem
`Processes.execution_agreement` identifies its full law with `runControllers`.
`Process.ofController` represents arbitrary semantic controllers; this is an
expressiveness theorem, not compilation of every Lean function to machine code.
`CoalitionProcess` supports pooled views, joint actions and shared private memory.

## Concurrent tasks and capabilities

Source: [`Protocol.Concurrent`](../../Dovetail/Protocol/Concurrent.lean), with
invariants in [`ConcurrentSafety`](../../Dovetail/Protocol/ConcurrentSafety.lean).

| `Concurrent.Code` operation | Operational behavior |
| --- | --- |
| `done`, `call`, `random`, `yield` | Finish, invoke service, sample, or yield |
| `spawn` | Allocate a fresh child task with inherited owner and capabilities |
| `join` | Collect an owned child's result; an unfinished child blocks the step |
| `newChannel`, `grant` | Allocate a capability; share one with an allocated task |
| `send`, `receive` | Capability-checked FIFO queue operations |
| `iterate` | Repeated loop body, allowing unbounded step sequences |

Explicit schedules choose task steps. Principal-restricted execution checks task
ownership; knowing a numeric task or channel identifier gives no authorization.
Unauthorized or missing-child joins return `none`; an empty authorized receive
also returns `none` rather than blocking. `grant` checks allocation and the
sender's capability; the recipient need not still be running.

Tasks and channels can be allocated dynamically. Economic principals remain the
arena's fixed `Fin n`; dynamic tasks do not establish false-name resistance or
dynamic membership. The mailbox example proves specific concurrent behaviors.
There is no single end-to-end compiler theorem connecting every concurrent
program to every process or distributed implementation.

## Asynchronous protocols and reusable substrates

[`Protocol.Async`](../../Dovetail/Protocol/Async/Execution.lean) supplies labeled asynchronous
transitions, full-history scheduling and fair-run reasoning. The
[broadcast integration](../guides/RELIABLE_BROADCAST.md) additionally proves concrete local
process, session routing and durable crash/restart results.

[`Mechanisms.Sealed`](../../Dovetail/Mechanisms/Sealed.lean) supports authenticated sealed
admission and settlement with operational payoff and coalition bridges. Other
protocol modules provide network adapters, durable state, timed operation,
observation and assurance. See the [module index](MODULE_INDEX.md) for all modules.

These are mathematical substrates with explicit contracts. A primitive named
“sealed” does not by itself supply a cryptographic implementation; physical
storage and money movement require realization proofs or declared external
premises. [Assumption packages](ASSUMPTIONS.md) document those boundaries.

## Which level should I use?

- Use `Program` for an adaptive client interacting with a stateful API.
- Use `Process` for independently activated parties with private memory.
- Use `Concurrent.Code` when task allocation, ownership, channels or scheduling
  are part of the property.
- Use `Async` for distributed traces with delivery and processing fairness.
- Use an arena directly for a new interaction model, then prove any adapter or
  refinement needed to reuse existing results.

The [authoring guide](PROTOCOL_PIPELINE.md) explains how to attach requirements
and certificates to these semantics.

## Invariants and typed request scripts

[`Protocol.Invariant`](../../Dovetail/Protocol/Invariant.lean) provides
`Program.eval_invariant` and `Program.run_invariant`: an initial invariant and a
proof that every supported service reply preserves it imply the invariant for
every supported outcome of every adaptive randomized terminating program.
These are safety rules, not scheduler fairness or infinite-run progress rules.

`Service.deterministic` embeds an actual deterministic handler into the service
semantics. `Program.requests` sequences calls and discards their dependent replies.
`eval_requests` equates its execution to the handler's state fold;
`eval_requests_metered` additionally proves the exact number of unit-cost calls.
The [budgeting protocol](../research/PARTICIPATORY_BUDGETING.md) uses both bridges to
prove actual final settlement and distinguish call count from internal search cost.
