// A self-contained 16:9 slide theme. No external packages or network assets.
#let ink = rgb("142D3C")
#let teal = rgb("087F80")
#let pale = rgb("E5F1EF")
#let paper = rgb("FAF9F5")
#let muted = rgb("536874")
#let amber = rgb("A85C18")

#set document(title: "Dovetail — Protocols, semantics, proofs",
  author: "Dovetail project", description: "An introduction to Dovetail's Lean formalization, DSL, and verified protocols.")
#set text(font: "DejaVu Sans", size: 20pt, fill: ink)
#set par(leading: 0.65em)
#set math.equation(numbering: none)
#show math.equation: set text(size: 23pt)
#show raw: set text(font: "DejaVu Sans Mono", size: 14pt)
#show heading: set text(font: "DejaVu Sans", weight: "bold")

#let slide(title, section: "", source: "", body) = {
  set text(font: "DejaVu Sans", size: 20pt, fill: ink)
  set par(leading: 0.4em, spacing: 0pt)
  set block(above: 0pt, below: 0pt)
  set math.equation(numbering: none)
  show math.equation: set text(size: 22pt)
  show math.equation: set block(above: 10pt, below: 10pt)
  show raw: set text(font: "DejaVu Sans Mono", size: 14pt)
  show heading: it => block(above: 0pt, below: 0pt, text(weight: "bold", it.body))
  set page(width: 960pt, height: 540pt, margin: (x: 42pt, top: 27pt, bottom: 42pt),
    fill: paper, footer: context {
      set text(size: 9.5pt)
      set par(leading: 0pt, spacing: 0pt)
      stack(spacing: 6pt,
        line(length: 100%, stroke: 0.5pt + rgb("D4DFDD")),
        grid(columns: (1fr, 24pt), column-gutter: 12pt,
          text(size: 9.5pt, fill: muted, source),
          align(right, text(size: 11pt, fill: teal, counter(page).display("1")))))
    })
  stack(spacing: 11pt,
    text(size: 11pt, weight: "bold", fill: teal, tracking: 1.2pt, upper(section)),
    heading(level: 1, outlined: true, text(size: 31pt, title)))
  v(20pt)
  body
  pagebreak(weak: true)
}

#let card(title, body, fill: pale) = block(width: 100%, inset: 16pt,
  radius: 5pt, fill: fill, breakable: false,
  stack(spacing: 10pt, text(weight: "bold", fill: teal, size: 19pt, title),
    text(size: 18pt, body)))
#let callout(body) = block(width: 100%, inset: (x: 16pt, y: 12pt),
  fill: pale, radius: 4pt, text(size: 18pt, body))
#let caution(body) = block(width: 100%, inset: (x: 16pt, y: 12pt),
  fill: rgb("FAEEDF"), radius: 4pt, text(size: 17pt, fill: amber, body))
#let small(body) = text(size: 16pt, fill: muted, body)
#let cols(left, right) = grid(columns: (1fr, 1fr), gutter: 24pt, left, right)
#let code(body) = block(width: 100%, fill: rgb("EDF0F1"), inset: 15pt, radius: 4pt, body)
#let snippet(name) = {
  let source = read("../docs/examples/Quota.lean")
  let start = "-- ANCHOR: " + name + "\n"
  let finish = "-- END: " + name
  raw(source.split(start).at(1).split(finish).at(0).trim(), lang: "lean", block: true)
}
