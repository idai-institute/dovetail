// Talk: automatic protocol generation with guarantees (pxc on SATS auctions), rounds 1-3.
// Structure and design follow the academic-pptx skill (gabberflast/academic-pptx-skill): action titles,
// one exhibit per results slide, white content slides, one font, three colours, conclusions last.
// Every number comes from eval/overleaf/sats-auction (readfirst, claims, r3 generated tables).
// Build: typst compile eval/slides/protocol-generation.typ

#let primary = rgb("1F4E79")
#let accent = rgb("2E75B6")
#let ink = rgb("2D2D2D")
#let muted = rgb("777777")
#let rule-c = rgb("CCCCCC")
#let hl = rgb("FFF2CC")
#let alert = rgb("C0504D")
#let soft = rgb("EBF3FA")

#set page(width: 10in, height: 5.625in, margin: (left: 0.5in, right: 0.5in, top: 0.42in, bottom: 0.4in))
#set text(font: "Arial", size: 20pt, fill: ink)
#set par(leading: 0.45em)
#set list(spacing: 0.55em, marker: text(fill: accent)[•])
#set table(stroke: none)

#let sections = ("Problem", "Prior work", "Method", "Results", "Follow-ups")

#let crumb(cur) = place(top + left, dx: -0.5in, dy: -0.42in, block(width: 10in, height: 0.26in, fill: rgb("F0F4F8"),
  grid(columns: (1fr,) * sections.len(), ..sections.map(s => align(center + horizon, block(height: 0.26in,
    align(horizon, text(size: 11pt, fill: if s == cur { accent } else { muted }, weight: if s == cur { "bold" } else { "regular" }, s))))))))

#let slide(title, section: none, cite: none, body) = {
  pagebreak(weak: true)
  if section != none { crumb(section) }
  block(height: 0.78in, width: 100%, below: 0pt, align(bottom, text(size: 24pt, weight: "bold", fill: primary, title)))
  v(0.06in)
  line(length: 100%, stroke: 0.6pt + rule-c)
  v(0.08in)
  body
  if cite != none { place(bottom + left, dy: 0.26in, text(size: 12pt, fill: muted, cite)) }
}

#let dark(body) = page(fill: primary, margin: (x: 0.7in, y: 0.6in), body)

#let callout(body, fill: hl, stroke: rgb("E6C800")) = box(fill: fill, stroke: 1pt + stroke, inset: 8pt, radius: 4pt,
  text(size: 16pt, weight: "bold", fill: rgb("7A5200"), body))

#let head(t) = text(size: 20pt, weight: "bold", fill: accent, t)

#let src = read("failing_design.py").split("\n")
#let code(from, to, bad: (), size: 10pt) = block(fill: rgb("F6F6F6"), radius: 4pt, inset: 6pt, width: 100%, {
  set text(size: size)
  for n in range(from, to + 1) {
    block(width: 100%, spacing: 0pt, inset: (y: 1.6pt, x: 3pt), fill: if n in bad { rgb("F8D7D7") } else { none },
      [#box(width: 2em, text(fill: muted, str(n))) #raw(src.at(n - 1), lang: "python")])
  }
})

#let tag(body) = box(fill: rgb("F0F4F8"), stroke: 0.8pt + accent, inset: (x: 7pt, y: 4pt), radius: 3pt,
  text(size: 13pt, fill: accent, weight: "bold", body))

#let fbox(t, body, c: accent, fill: soft, w: 100%, h: auto) = block(fill: fill, stroke: 1.2pt + c, radius: 5pt, inset: 9pt,
  width: w, height: h, [#text(size: 16pt, weight: "bold", fill: c, t) \ #text(size: 15pt, body)])

// Paired horizontal bars: rows of (label, a, b), values in [0, max]; a = muted series, b = focal series.
#let pairbars(rows, max: 100, w: 2.5in, bh: 0.27in, fmt: v => str(v) + "%", la: "", lb: "") = {
  let bar(v, c) = box(width: w, height: bh, {
    place(left + horizon, rect(width: w * (v / max), height: bh, fill: c))
    place(left + horizon, dx: w * (v / max) + 0.06in, text(size: 14pt, weight: "bold", fill: c, fmt(v)))
  })
  grid(columns: (1.75in, w + 0.55in), row-gutter: 0.06in, column-gutter: 0.12in,
    align: (right + horizon, left + horizon),
    ..rows.map(((lab, a, b)) => (grid.cell(rowspan: 2, text(size: 16pt, lab)), bar(a, rgb("9DB7D3")), bar(b, primary))).flatten(),
    [], text(size: 13pt, fill: muted)[#if la != [] [#box(width: 10pt, height: 10pt, fill: rgb("9DB7D3")) #la #h(10pt)] #box(width: 10pt, height: 10pt, fill: primary) #lb])
}

// Diverging bars around zero: rows of (label, value, colour).
#let divbars(rows, lo: -6.0, hi: 6.0, w: 2.8in, bh: 0.34in) = {
  let s = w / (hi - lo)
  let z = -lo * s
  grid(columns: (1.85in, w), row-gutter: 0.12in, column-gutter: 0.1in, align: (right + horizon, left + horizon),
    ..rows.map(((lab, v, c)) => (text(size: 16pt, lab), box(width: w, height: bh, {
      place(left + top, dx: z, dy: -0.06in, line(start: (0pt, 0pt), end: (0pt, bh + 0.12in), stroke: 0.8pt + muted))
      let x0 = if v < 0 { z + s * v } else { z }
      place(left + top, dx: x0, rect(width: s * calc.abs(v), height: bh, fill: c))
      let lab = text(size: 14pt, weight: "bold", fill: c, (if v > 0 { "+" } else { "" }) + str(v) + "%")
      if v < 0 { place(left + horizon, dx: x0 - 0.62in, lab) } else { place(left + horizon, dx: x0 + s * v + 0.06in, lab) }
    }))).flatten())
}

// ---------------------------------------------------------------- Title
#dark[
  #v(0.5in)
  #text(size: 32pt, weight: "bold", fill: white)[Can LLMs design protocols that come with a proof?]
  #v(0.15in)
  #text(size: 18pt, fill: rgb("CADCFC"))[Automatic protocol generation with guarantees, tested on sealed-bid combinatorial auctions]
  #v(0.35in)
  #rect(width: 2in, height: 0.04in, fill: accent, stroke: none)
  #v(0.05in)
  #text(size: 16pt, fill: rgb("CADCFC"))[Angelo Huang · protocol-exchange (pxc) project]
  #v(0.02in)
  #text(size: 14pt, fill: rgb("A0BBDD"))[Internal research talk · November 2026 · work in progress, feedback welcome]
]

// ---------------------------------------------------------------- 1. Problem
#slide([Agents of different owners need protocols, and today nothing checks them], section: "Problem")[
  - *Agents meet strangers:* booking, data access, auctions, procurement
  - *Protocols are hand-engineered* (VCG, TLS, two-phase commit) and slow to write
  - *Or agents just talk:* each message depends on the model being right, and leaves nothing to check
  - *Goal:* the model writes the protocol; a machine checks the guarantee the owner asked for
]

#slide([Question: can a model produce a protocol that the other side can trust without trusting the model?], section: "Problem")[
  #align(center, block(fill: soft, stroke: 1.5pt + accent, radius: 6pt, inset: 14pt, width: 8in,
    text(size: 19pt, fill: primary)[Given an owner's requirement in English plus a sealed formal spec, can an LLM write a protocol *and* a proof, so the counterparty accepts it by checking the proof?]))
  #v(0.15in)
  #grid(columns: (1fr, 1fr), column-gutter: 0.3in,
    [#head[Produce] \ #text(size: 18pt)[Does the model _design_ a protocol, or recall the textbook one?]],
    [#head[Judge] \ #text(size: 18pt)[Code reading, tests or a Lean proof: which catches what?]])
]

// ---------------------------------------------------------------- 2. Prior work
#slide([Agora lets LLMs negotiate their own protocols, but correctness rests on the model], section: "Prior work",
  cite: [Marro et al. (2024), A Scalable Communication Protocol for Networks of LLMs])[
  - *Idea:* natural language for rare messages; for frequent ones, agents agree on a *protocol document*, referenced by its hash
  - *LLM-written routines* then handle messages without the LLM: cheap and reusable
  - *Addresses the trilemma:* versatility, efficiency, portability
  - *Gap:* nothing proves a routine does what the document says
]

#slide([A2A standardises how agents talk, not what they agree to], section: "Prior work",
  cite: [Google (2025), Agent2Agent (A2A) protocol specification])[
  - *Agent cards, tasks, messages:* discovery and transport between agents of different vendors
  - *The content is still a conversation:* the protocol is not generated, only carried
  - *Our A2A baseline:* the reviewer reads the provider's code and decides
  - *Gap:* acceptance depends on the reviewer model's reading, every time
]

#slide([pxc adds what neither gives: a generated protocol with a machine-checked guarantee], section: "Prior work")[
  #set text(size: 17pt)
  #align(center, table(columns: (2.3in, 1.4in, 1.4in, 1.4in, 1.4in), inset: 7pt, align: (left, center, center, center, center),
    table.hline(stroke: 0.8pt + primary),
    [], [*NL chat*], [*A2A*], [*Agora*], [*pxc (ours)*],
    table.hline(stroke: 0.5pt + rule-c),
    [Protocol generated], [no], [no], [yes], [yes],
    [Runs without a model], [no], [no], [yes], [yes],
    [Guarantee checked], [no], [no], [no], table.cell(fill: hl)[*Lean proof*],
    [Cost per new client], [high], [high], [low], [low (after setup)],
    table.hline(stroke: 0.8pt + primary)))
  #v(0.1in)
  #text(size: 16pt, fill: muted)[pxc: the client seals a Lean spec; the provider ships code + proof; a deterministic gateway, not a model, accepts.]
]

#slide([SATS auctions are a hard test: a bidder cannot check the mechanism on others' bids], section: "Prior work",
  cite: [Weiss, Lubin & Seuken (2017) SATS; Goeree & Holt (2010) GSVM; Vickrey (1961), Clarke (1971), Groves (1973)])[
  #grid(columns: (1.1fr, 1fr), column-gutter: 0.3in,
    [
      - *Setting:* sealed-bid combinatorial auction, SATS GSVM, 4 bidders × 5 goods
      - *Client* = bidder 0, wants: truthful, individually rational (IR), near-efficient
      - *Human answer:* VCG / Groves mechanisms
    ],
    align(horizon, block(fill: soft, radius: 6pt, inset: 12pt, text(size: 17pt)[
      *Why it is hard to judge* \
      The client sees its own values only. Whether truth-telling is optimal depends on _all_ bids, so testing on its own data proves little.])))
]

#slide([Seven terms the rest of the talk relies on], section: "Prior work")[
  #set text(size: 15.5pt)
  #table(columns: (2.3in, 6.6in), inset: 5.5pt, align: left,
    table.hline(stroke: 0.8pt + primary),
    [*Mechanism*], [the rule mapping all bids to who gets which goods and who pays what],
    [*Bid*], [a value for each of the 32 bundles (subsets of the 5 goods)],
    [*Truthful*], [reporting true values is the client's best strategy, whatever others bid],
    [*Individually rational (IR)*], [a truthful client never pays more than what it wins is worth],
    [*Near-efficient (δ = 5)*], [the goods' total value is within 5 of the best possible assignment],
    [*VCG / Groves*], [each bidder pays the harm it causes the others; Groves = VCG plus a term that ignores your own bid],
    [*Guaranteed vs measured*], [proved for _every_ possible bid profile, vs averaged over sample auctions (e.g. revenue)],
    table.hline(stroke: 0.8pt + primary))
]

// ---------------------------------------------------------------- 3. Method
#slide([The pxc loop: requirement in, proved code out, then the code runs with no model], section: "Method")[
  #let st(t, d) = block(fill: soft, stroke: 1pt + accent, radius: 5pt, inset: 9pt, width: 100%, height: 1.75in,
    [#text(size: 18pt, weight: "bold", fill: primary, t) \ #text(size: 16pt, d)])
  #let arr = align(horizon, text(size: 24pt, fill: accent)[→])
  #v(0.1in)
  #grid(columns: (1fr, auto, 1fr, auto, 1fr, auto, 1fr), column-gutter: 0.08in,
    st[Client][English want + sealed Lean spec], arr,
    st[Author][Mechanism code + Lean proof], arr,
    st[Gates][J1: proof ⊢ spec \ J2: spec ⇒ owner \ J3: owner tests], arr,
    st[Executor][Runs the code, no model, many times])
  #v(0.15in)
  #text(size: 17pt)[*Failed gate → feedback* (compile errors, failing cases) to the author, up to a turn budget. Proof library: Dovetail (Lean 4).]
]

#slide([The "kit" is a proved recipe: any mechanism built from it is truthful and IR by construction], section: "Method")[
  #grid(columns: (1.15fr, 1fr), column-gutter: 0.3in,
    [
      #fbox([Recipe (Lean module `Groves`)])[Pick the assignment maximising reported value + a designer score _s_; charge each bidder the harm it causes the others.]
      #v(0.08in)
      #fbox([Theorem, proved once], c: primary, fill: hl)[If _s_ ignores the client's own bid, the mechanism is truthful and IR for *every* bid profile.]
    ],
    [
      #head[What the author does]
      #set text(size: 17pt)
      - Choose _s_ (e.g. a fee, a bonus)
      - Prove one lemma: _s_ ignores the client's bid
      - Prove near-efficiency
      #v(0.05in)
      #text(size: 15pt, fill: muted)[Worked example in the kit: bonus of 5 when the client wins nothing. Round 3 *hid* the kit.]
    ])
]

#slide([Four judging arms and a tuned one-line mechanism serve as baselines], section: "Method")[
  #grid(columns: (1fr, 1fr), column-gutter: 0.35in,
    [
      #head[Judging arms]
      #set text(size: 18pt)
      - *A2A:* model reads the code
      - *T:* misreport search on training auctions
      - *R:* strong model reviewer
      - *P:* Lean proof checked by pxc
    ],
    [
      #head[Revenue baseline]
      #set text(size: 18pt)
      - *VCG + fee 5:* one line, tuned
      - *Ground truth:* misreport search on held-out and random-domain profiles
      - *Models:* gpt-6.1-sol, claude-fable-5, opus-5, sonnet-5.5, haiku
    ])
]

#slide([Three rounds raised the bar from recall to unaided design on fresh auctions], section: "Method")[
  #set text(size: 17pt)
  #align(center, table(columns: (1.1in, 3.8in, 3.5in), inset: 7pt, align: left,
    table.hline(stroke: 0.8pt + primary),
    [*Round*], [*Author gets*], [*Tests*],
    table.hline(stroke: 0.5pt + rule-c),
    [1], [English requirement; library `vcg` visible], [Recall vs design; judging arms],
    [2 / 2b], [Proved Groves kit; near-efficiency goal (δ = 5)], [New designs; revenue vs baseline],
    table.cell(fill: hl)[3], table.cell(fill: hl)[*No kit*; bid domain stated; 100 fresh auctions], table.cell(fill: hl)[Design without help; pre-registered],
    table.hline(stroke: 0.8pt + primary)))
]

// ---------------------------------------------------------------- 4. Results
#slide([Asked in English, models recall VCG every time: recall, not design], section: "Results")[
  #grid(columns: (1.3fr, 1fr), column-gutter: 0.3in,
    align(horizon, pairbars((
      ([Python, E1], 0, 100), ([Full loop], 0, 100), ([Repairs (E3)], 0, 100)),
      fmt: v => if v == 100 { "VCG" } else { "" }, la: [], lb: [rewritten as VCG])),
    [
      #head[Takeaway]
      #set text(size: 18pt)
      - 35/35 outputs were VCG; prompt never names it
      - Lean authors wrote `code := vcg` and fought the proof
      - Round 1 tested plumbing, not design
    ])
]

#slide([Without any auction kit, models still prove new mechanisms correct: 15/20], section: "Results")[
  #grid(columns: (1.3fr, 1fr), column-gutter: 0.3in,
    align(horizon, pairbars((
      ([sol], 5, 5), ([fable], 4, 5), ([opus], 3, 2), ([sonnet], 4, 3)),
      max: 5, fmt: v => str(v) + "/5", la: [with kit (X10)], lb: [no kit (X8)])),
    [
      #head[Takeaway]
      #set text(size: 18pt)
      - Hiding the kit: 16/20 → 15/20
      - Cost: about 2× the tokens
      - New argument found (opus): welfare is an integer, so loss < 6 ⇒ loss ≤ 5
      #callout[Pre-registered drop of ≥ 25 pts: refuted]
    ])
]

#slide([The proof catches offers whose code reads fine but whose promised guarantee is too weak], section: "Results",
  cite: [Round 2, offer A2; replicated in round 3 with 30 trials per arm])[
  #let arr = align(horizon, text(size: 24pt, fill: accent)[→])
  #grid(columns: (1fr, auto, 1.25fr, auto, 1.2fr), column-gutter: 0.08in, align: horizon,
    fbox([Client requires], h: 1.9in)[truthful \ IR \ efficient],
    arr,
    fbox([Marketplace offers], h: 1.9in)[*code:* VCG with a seller reserve of 10 per good (low-bid goods stay unsold) \ *proof of:* truthful, IR #text(fill: alert)[— efficient dropped]],
    arr,
    stack(spacing: 0.1in,
      fbox([A2A: model reads code], c: alert, fill: rgb("FBEAEA"))["looks like VCG" → *accepts 26/30*],
      fbox([pxc: spec ⇒ requirement?], c: primary)["efficient" missing → *rejects 30/30*]))
  #v(0.12in)
  #text(size: 16pt)[*Same in round 1:* correct VCG proved only "truthful": A2A 10/10 accept, pxc 0/10. *Plainly harmful code:* both reject (0/40).]
]

#slide([Our English said "every possible bid" but not what a bid may look like], section: "Results")[
  #grid(columns: (1.2fr, 1fr), column-gutter: 0.3in,
    block(fill: soft, stroke: 1pt + accent, radius: 5pt, inset: 10pt, text(size: 15pt)[
      #text(weight: "bold", fill: primary)[The English requirement (excerpt)] \
      _"A bid gives a whole-number value to each of the 32 bundles. The client's requirement (it must hold for every possible bid profile, not only on the data): truthful … individually rational … near-efficient within 5."_]),
    [
      #head[Left open]
      #set text(size: 17pt)
      - Can a bundle be worth _less_ than a part of it?
      - Can winning nothing be worth more than 0?
      - Must every good be sold?
      #text(size: 15pt, fill: muted)[Training data (SATS): always no, no, no.]
    ])
]

#slide([Real failure: an accepted design breaks when winning nothing is worth something], section: "Results",
  cite: [Round 3, arm U, claude-sonnet-5-5 with the test gate, random bid profile "wide1"; the same profile breaks 6 of the 12 failing designs])[
  #grid(columns: (1.25fr, 1fr), column-gutter: 0.3in,
    [
      #text(size: 16pt)[The design offers the client a menu: each bundle at a price (harm to the others + 5), and gives the option with the best score.]
      #v(0.08in)
      #set text(size: 16pt)
      #table(columns: (1.6in, 1.25in, 1.25in), inset: 6pt, align: (left, center, center),
        table.hline(stroke: 0.8pt + primary),
        [*Option*], [*Client really gets*], [*Code scores it*],
        table.hline(stroke: 0.5pt + rule-c),
        [goods {1, 2} at price 38], [89 − 38 = 51], [51 ✓],
        [nothing], [*63*], table.cell(fill: rgb("FBEAEA"))[*0* ✗],
        table.hline(stroke: 0.8pt + primary))
    ],
    [
      #head[What happens]
      #set text(size: 16pt)
      - Truthful bid → code sells {1, 2}: client gets *51*
      - Bid all zeros → every bundle scores below 0 → nothing: client keeps *63*
      - Lying pays: *not truthful*; welfare loss 7 > 5
      #v(0.05in)
      #link(<app-code>)[#text(size: 14pt, fill: accent)[→ Appendix C: full code, faulty lines marked]]
    ])
]

#slide([One paragraph stating the bid domain removed all 12 of these failures], section: "Results")[
  #grid(columns: (1.3fr, 1fr), column-gutter: 0.3in,
    [
      #pairbars((
        ([Fail on random bids], 35, 0), ([Valid on SATS-like bids], 100, 100)),
        la: [unstated (12/34 fail)], lb: [stated (0/37)])
      #v(0.1in)
      #block(fill: soft, radius: 4pt, inset: 8pt, text(size: 13.5pt)[_Added: "each bid may be ANY table of 32 whole numbers ≥ 0 … a bundle may be worth less than one of its subsets, and the empty bundle may be worth more than 0 … goods may stay unsold."_])
    ],
    [
      #head[Takeaway]
      #set text(size: 17pt)
      - The failures came from my vague English, not the models
      - Same revenue in both arms
      - A Lean spec _forces_ the domain to be written down
    ])
]

#slide([No model design beats the tuned one-line baseline on fresh auctions], section: "Results",
  cite: [Client payment relative to plain VCG, on 100 never-seen SATS auctions; Lean designs scored on the first 40])[
  #grid(columns: (1.35fr, 1fr), column-gutter: 0.3in,
    align(horizon, divbars((
      ([VCG + fee 5 (100)], 3.9, primary), ([Python median (100)], 2.9, rgb("9DB7D3")),
      ([VCG + fee 5 (40)], -0.7, primary), ([Best Lean (40)], 2.3, rgb("9DB7D3")),
      ([Worst Lean (40)], -3.2, alert)))),
    [
      #head[Takeaway]
      #set text(size: 18pt)
      - Revenue can't be _guaranteed_: every non-VCG design earns 75–184 below VCG on some auction
      - So it is measured on average, not proved
      - Most Lean designs = baseline
    ])
]

#slide([Proofs cost 5× the tokens, and a proof does not guarantee runnable code], section: "Results")[
  #grid(columns: (1fr, 1fr), column-gutter: 0.35in,
    [
      #head[Cost]
      #set text(size: 18pt)
      - Proof 341k vs tests 60k tokens
      - Reuse break-even: 39–97 clients
      - Harness matters: sol 5/5 in 8 workbench turns, 4/5 in 40 loop replies
    ],
    [
      #head[Runtime]
      #set text(size: 18pt)
      - 6 of 37 proved designs too slow to run 3 auctions in 120 s
      - Interpreted Lean ≈ 20 s per auction
      #callout[Runtime is not in the spec yet]
    ])
]

#slide([What proofs buy: new designs inside a known family, and a fixed meaning; not invention, not revenue], section: "Results")[
  #grid(columns: (1fr, 1fr), column-gutter: 0.35in,
    [
      #head[Good]
      #set text(size: 18pt)
      - Proved non-VCG designs, no kit
      - Stops contract-level attacks
      - Negotiate once, run with no model
    ],
    [
      #head[Bad]
      #set text(size: 18pt)
      - All designs are Groves (VCG + bounded term)
      - 2/15 reused Dovetail's VCG theorems
      - No revenue gain; 5× cost
    ])
]

// ---------------------------------------------------------------- 5. Follow-ups
#slide([Claude's suggested next experiments: goals Groves cannot meet, and the gaps found here], section: "Follow-ups",
  cite: [Dütting et al. (2019), Optimal auctions through deep learning (RegretNet)])[
  #tag[Suggested by Claude (the AI assistant that ran these experiments) · not yet run]
  #v(0.05in)
  #set text(size: 18pt)
  - *A goal outside Groves:* budget balance or a revenue floor, so recall cannot pass
  - *Stricter no-kit arm:* also hide Dovetail's generic VCG theorems (≈ 25 Mtok)
  - *Runtime in the spec:* time bound; compiled, not interpreted, Lean
  - *Revenue as an average-case clause* over a stated bid distribution
  - *Literature baselines:* RegretNet-style learned auctions, optimal reserves
]

#slide([The same loop applies wherever parties must trust code they cannot inspect fully], section: "Follow-ups")[
  #tag[Suggested by Claude · not yet run, except private data access]
  #v(0.02in)
  #set text(size: 17pt)
  #align(center, table(columns: (2.3in, 5.6in), inset: 7pt, align: left,
    table.hline(stroke: 0.8pt + primary),
    [*Field*], [*Protocol with a provable guarantee*],
    table.hline(stroke: 0.5pt + rule-c),
    [Private data access], [client learns only _f_(data) — already proved in pxc],
    [Privacy], [differentially private release within a budget],
    [Matching], [stable matching, kidney exchange: no blocking pair],
    [Coordination], [quorum commit, scheduling: safety under failures],
    [Fair division], [envy-free or proportional splits],
    table.hline(stroke: 0.8pt + primary)))
]

#slide([For the agentic web: negotiate a proved protocol once, then reuse it with zero tokens], section: "Follow-ups")[
  #tag[Suggested by Claude · a direction, not a result]
  #v(0.05in)
  - *Agent cards advertise sealed specs*, not just endpoints
  - *Registry of proved protocols:* Agora's hashed documents plus a proof
  - *Gateways, not models, accept:* resists prompt injection
  - *Cost amortises:* each later call ran with 0 tokens in our data-access demo
]

// ---------------------------------------------------------------- Conclusions
#page(fill: primary, margin: (x: 0.7in, y: 0.4in))[
  #text(size: 20pt, fill: rgb("A0BBDD"))[Conclusions]
  #v(-0.1in)
  #rect(width: 100%, height: 0.04in, fill: accent, stroke: none)
  #v(0.08in)
  #set text(size: 18pt, fill: white)
  #set par(leading: 0.45em)
  *1. Models can generate protocols with proofs:* 15/20 proved new auction mechanisms with no kit.
  #v(0.12in)
  *2. The proof matters for the contract:* weaker guarantees and exploits pass A2A, never pxc.
  #v(0.12in)
  *3. Not yet invention:* every design is a Groves mechanism, and none beats a tuned one-line baseline.
  #v(0.12in)
  *4. Next:* goals outside the textbook family, runtime in the spec, other domains.
  #v(0.12in)
  #text(size: 13pt, fill: rgb("A0BBDD"))[Code and runs: protocol-exchange, branch benchmark-scenario · report: Overleaf sats-auction]
]

// ---------------------------------------------------------------- References
#slide([References])[
  #set text(size: 12.5pt)
  #set par(leading: 0.4em, spacing: 0.65em)
  Clarke, E. H. (1971). Multipart pricing of public goods. _Public Choice_ 11, 17–33.

  de Moura, L. & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. _CADE-28_.

  Dütting, P., Feng, Z., Narasimhan, H., Parkes, D. C. & Ravindranath, S. S. (2019). Optimal auctions through deep learning. _ICML_.

  Goeree, J. K. & Holt, C. A. (2010). Hierarchical package bidding: a paper & pencil combinatorial auction. _Games and Economic Behavior_ 70(1).

  Google (2025). Agent2Agent (A2A) protocol specification. a2a-protocol.org.

  Groves, T. (1973). Incentives in teams. _Econometrica_ 41(4), 617–631.

  Marro, S., La Malfa, E., Wright, J., Li, G., Shadbolt, N., Wooldridge, M. & Torr, P. (2024). A scalable communication protocol for networks of large language models. arXiv:2410.11905.

  Vickrey, W. (1961). Counterspeculation, auctions, and competitive sealed tenders. _Journal of Finance_ 16(1), 8–37.

  Weiss, M., Lubin, B. & Seuken, S. (2017). SATS: a universal spectrum auction test suite. _AAMAS_.
]

// ---------------------------------------------------------------- Appendix
#let app(label, title, body) = slide([#text(size: 13pt, style: "italic", fill: muted, weight: "regular", label) \ #title], body)

#app([Appendix A — What "no kit" means], [Round 3 hid the auction kit, not Dovetail])[
  #set text(size: 18pt)
  - *Hidden:* Groves lemmas, goal module and worked example, reference proofs
  - *Still visible:* auction model (profiles, welfare), the spec, the proof checker
  - *Generic library readable:* 2/15 accepted designs used Dovetail's VCG theorems; 13/15 proved everything
]

#app([Appendix B — Robustness], [Every accepted design was valid on SATS-like data, in every round])[
  #set text(size: 18pt)
  - Ground truth: misreport search, 100 held-out SATS profiles + 3 random domains (calibrated)
  - Round 3: 71/71 accepted Python designs valid on SATS data
  - Predictions committed before any model call (round 3)
  - Limits: 4 × 5 auctions, Lean scored on 40, 3 sonnet runs lost to a gateway bug
]

#app([Appendix C — The failing design, part 1 of 2], [`_best_others`: the others' best welfare on each set of goods (correct)])[
  #metadata(none) <app-code>
  #grid(columns: (1fr, 1fr), column-gutter: 0.15in, code(1, 15, size: 11.5pt), code(16, 29, size: 11.5pt))
  #v(0.05in)
  #text(size: 13pt, fill: muted)[`f[S]` = best total value the three other bidders make by splitting the goods in `S` (leftovers unsold); dynamic programming over subsets, one bidder at a time. Lines 23–28 are redundant but harmless.]
]

#app([Appendix C — The failing design, part 2 of 2], [`run`: lines 36–37 assume winning nothing is worth 0])[
  #grid(columns: (5.9in, 1fr), column-gutter: 0.2in,
    code(31, 45, bad: (36, 37), size: 12pt),
    [
      #set text(size: 14pt)
      - *Line 38:* price of bundle `k` = others' loss + 5; ignores the client's bid (fine)
      - *Line 36:* the "get nothing" option starts at score 0, but its true value is `bid[0]`
      - *Line 37:* the loop starts at 1, so the empty bundle never competes
      - *Fix:* `best_u = bid[0]` on line 36
      #text(size: 13pt, fill: muted)[Training (SATS) bids always have `bid[0] = 0`, so tests and review could not see it.]
    ])
]
