/** Lean 4 source with lightweight syntax highlighting (no grammar library ships Lean 4 for the browser). */

const KEYWORDS = new Set((
  "def theorem lemma abbrev instance structure class inductive where extends deriving example axiom opaque " +
  "namespace section end open import export variable universe noncomputable private protected partial unsafe " +
  "mutual attribute local scoped set_option macro syntax macro_rules elab notation infix infixl infixr prefix postfix " +
  "fun λ let have show from by do if then else match with for in return at calc suffices obtain " +
  "forall exists Type Prop Sort"
).split(" "));
const TACTICS = new Set((
  "intro intros exact apply refine rfl simp simp_all rw rewrite unfold cases rcases induction constructor " +
  "omega decide linarith nlinarith norm_num aesop exact? apply? use exists ext funext congr subst " +
  "contradiction exfalso trivial assumption specialize generalize split by_cases left right tauto positivity gcongr"
).split(" "));
const DECL = new Set(["def", "theorem", "lemma", "abbrev", "structure", "class", "inductive", "instance", "opaque", "axiom"]);

type Tok = [cls: string, text: string];

// Order matters: comments and strings before identifiers.
const TOKEN = new RegExp([
  String.raw`(--[^\n]*)`,                                // 1 line comment
  String.raw`(\/-[\s\S]*?-\/)`,                           // 2 block / doc comment
  String.raw`("(?:[^"\\]|\\.)*")`,                        // 3 string
  String.raw`(#[a-z_]+)`,                                 // 4 command (#print, #eval)
  String.raw`(@\[[^\]]*\])`,                              // 5 attribute
  String.raw`(\b\d+(?:\.\d+)?\b)`,                        // 6 number
  String.raw`([A-Za-z_Ͱ-Ͽᴀ-ᶿ][A-Za-z0-9_'!?.Ͱ-Ͽ₀-ₜ]*)`, // 7 identifier
].join("|"), "gu");

export function highlightLean(src: string): Tok[] {
  const out: Tok[] = [];
  let last = 0, m: RegExpExecArray | null, afterDecl = false;
  while ((m = TOKEN.exec(src))) {
    if (m.index > last) out.push(["", src.slice(last, m.index)]);
    const t = m[0];
    let cls = "";
    if (m[1] || m[2]) cls = "tk-comment";
    else if (m[3]) cls = "tk-string";
    else if (m[4] || m[5]) cls = "tk-attr";
    else if (m[6]) cls = "tk-number";
    else if (afterDecl) cls = "tk-decl";
    else if (KEYWORDS.has(t)) cls = "tk-keyword";
    else if (TACTICS.has(t)) cls = "tk-tactic";
    else if (/^[A-Z]/.test(t.split(".").pop() ?? "")) cls = "tk-type";
    afterDecl = !!m[7] && DECL.has(t);
    out.push([cls, t]);
    last = m.index + t.length;
  }
  if (last < src.length) out.push(["", src.slice(last)]);
  return out;
}

/** Tokens split into lines, so line-numbered views keep multi-line comments highlighted. */
export function highlightLeanLines(src: string): Tok[][] {
  const lines: Tok[][] = [[]];
  for (const [cls, text] of highlightLean(src)) {
    text.split("\n").forEach((part, i) => {
      if (i > 0) lines.push([]);
      if (part) lines[lines.length - 1].push([cls, part]);
    });
  }
  return lines;
}

export const renderToks = (toks: Tok[]) => toks.map(([cls, t], i) => cls ? <span key={i} className={cls}>{t}</span> : t);

export function LeanCode({ text, className = "code", style }: { text: string; className?: string; style?: React.CSSProperties }) {
  return <pre className={`${className} lean`} style={style}>{renderToks(highlightLean(text))}</pre>;
}
