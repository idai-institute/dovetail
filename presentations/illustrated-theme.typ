// Native vector diagrams and selectable text; no packages or network assets.
#let ink = rgb("18313E")
#let teal = rgb("08777A")
#let muted = rgb("50616B")
#let rule = rgb("CBD9DC")
#let pale = rgb("EDF5F4")
#let amber = rgb("98551D")
#let warm = rgb("FAEEE0")
#let blue = rgb("365D91")
#let ice = rgb("EDF1F8")
#let baseline = "ff6631dfc86b6133f0501b2ef39fb31c9b4c257b"
#let repo = "https://github.com/idai-institute/dovetail/blob/" + baseline + "/"

#let setup(body) = {
  set document(title: "Dovetail — an illustrated guide",
    author: "Dovetail project", date: datetime(year: 2026, month: 9, day: 29),
    description: "An example-led introduction and visual reference to protocol models, properties, assumptions, primitives, and proofs.")
  set page(paper: "a4", margin: (left: 45pt, right: 45pt, top: 49pt, bottom: 46pt),
    header: [#set text(size: 8pt, fill: muted)
      #grid(columns: (1fr, auto), [DOVETAIL BY EXAMPLE], [AN ILLUSTRATED GUIDE])
      #v(5pt)#line(length: 100%, stroke: 0.5pt + rule)],
    footer: context [#set text(size: 8pt, fill: muted)
      #line(length: 100%, stroke: 0.5pt + rule)#v(5pt)
      #grid(columns: (1fr, auto), [Source baseline · ff6631dfc86b · 29 September 2026],
        [#counter(page).display("1")])])
  set text(font: "DejaVu Sans", size: 11pt, fill: ink, lang: "en")
  set par(leading: 0.43em, spacing: 0.7em)
  set heading(numbering: none)
  show heading.where(level: 1): set text(size: 25pt, weight: "bold")
  show heading.where(level: 2): set text(size: 14pt, weight: "bold")
  show math.equation: set text(font: "New Computer Modern Math", size: 13pt)
  show math.equation: set block(above: 8pt, below: 8pt)
  show raw: set text(font: "DejaVu Sans Mono", size: 8.5pt)
  show link: set text(fill: teal)
  body
}

#let src(path, title: none) = link(repo + path, if title == none { path } else { title })
#let small(body) = text(size: 9pt, fill: muted, body)
#let note(body) = block(width: 100%, inset: 11pt, radius: 3pt, fill: pale,
  text(size: 10.5pt, body))
#let boundary(body) = block(width: 100%, inset: 11pt, radius: 3pt, fill: warm,
  text(size: 10.5pt, body))
#let two(a, b) = grid(columns: (1fr, 1fr), gutter: 17pt, a, b)
#let pageof(id) = context counter(page).at(label(id)).first()
#let goto(id, name) = link(label(id), name)
#let indexline(id, name) = block(above: 0pt, below: 7pt)[
  #grid(columns: (1fr, 22pt), column-gutter: 8pt,
    goto(id, name), align(right, small(pageof(id))))
]
#let chapter(id, part, title, sources: (), body) = {
  text(size: 9pt, weight: "bold", fill: teal, tracking: 0.7pt, upper(part))
  v(5pt)
  [#heading(level: 1, title)#label(id)]
  v(7pt)
  body
  v(1fr)
  if sources.len() > 0 {
    line(length: 100%, stroke: 0.5pt + rule)
    v(5pt)
    text(size: 8pt, fill: muted)[Sources: #sources.map(p => src(p)).join([ · ])]
  }
  pagebreak(weak: true)
}

// Diagram coordinates are points within a 505 × height canvas.
#let at(x, y, w, h, body) = place(top + left, dx: x * 1pt, dy: y * 1pt,
  block(width: w * 1pt, height: h * 1pt, above: 0pt, below: 0pt, body))
#let node(x, y, w, h, title, detail: none, kind: "normal") = {
  let color = if kind == "boundary" { amber } else if kind == "state" { blue } else { teal }
  let fill = if kind == "boundary" { warm } else if kind == "state" { ice } else { pale }
  at(x, y, w, h, rect(width: 100%, height: 100%, radius: 4pt,
    stroke: 0.7pt + color, fill: fill, inset: 7pt,
    align(center + horizon, {
      set par(leading: 0.25em, spacing: 4pt)
      text(size: 11pt, weight: "bold", fill: color, title)
      if detail != none { parbreak(); text(size: 9.5pt, fill: ink, detail) }
    })))
}
#let tag(x, y, w, body, color: muted, size: 9.5pt) = at(x, y, w, 29,
  align(center, box(fill: white, inset: 1pt, text(size: size, fill: color, body))))
#let edge(x, y, xx, yy, color: teal, dashed: false, arrow: true) = {
  let dx = xx - x
  let dy = yy - y
  let len = calc.sqrt(dx * dx + dy * dy)
  let ux = dx / len
  let uy = dy / len
  place(top + left, line(start: (x * 1pt, y * 1pt), end: (xx * 1pt, yy * 1pt),
    stroke: (paint: color, thickness: 1.2pt, dash: if dashed { "dashed" } else { "solid" })))
  if arrow {
    place(top + left, polygon(
      (xx * 1pt, yy * 1pt),
      ((xx - 6 * ux + 3 * uy) * 1pt, (yy - 6 * uy - 3 * ux) * 1pt),
      ((xx - 6 * ux - 3 * uy) * 1pt, (yy - 6 * uy + 3 * ux) * 1pt), fill: color, stroke: none))
  }
}
#let dot(x, y, name, fill: pale, color: teal, diameter: 30) = at(x, y, diameter, diameter,
  circle(radius: diameter * 0.5pt, fill: fill, stroke: 1pt + color,
    align(center + horizon, text(size: 10pt, weight: "bold", fill: color, name))))
#let bar(x, y, width, name, color: teal) = {
  at(x, y, width, 24, rect(width: 100%, height: 100%, fill: color, stroke: none, radius: 2pt))
  tag(x + width + 5, y + 4, calc.min(115, 505 - x - width - 5), name, color: ink)
}
#let fig(height, caption, body) = block(breakable: false, above: 9pt, below: 12pt)[
  #box(width: 505pt, height: height * 1pt, clip: false, body)
  #v(3pt)
  #text(size: 9pt, fill: muted, caption)
]
#let reftable(..cells) = {
  set text(size: 10pt)
  table(columns: (105pt, 1fr), inset: 8pt, stroke: 0.5pt + rule, ..cells.pos())
}
#let snippet(name) = {
  let source = read("../docs/examples/RetryPayment.lean")
  let start = "-- ANCHOR: " + name + "\n"
  let finish = "-- END: " + name
  raw(source.split(start).at(1).split(finish).at(0).trim(), lang: "lean", block: true)
}
