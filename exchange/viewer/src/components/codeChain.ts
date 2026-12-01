/** Find the code an agreed package executes: follow its `def code := …` through the fetched Lean files to the
 * definition that does the work, and the Dovetail functions that definition calls. Text matching, not Lean
 * elaboration: when a name cannot be resolved the chain simply stops, and the Code tab still shows every file. */

export interface LeanFile { module: string; text: string }
export interface Definition { name: string; module: string; line: number; text: string }

const MAX_HOPS = 5;
const IDENT = /^[A-Za-z_][A-Za-z0-9_'.]*$/;
const escapeRegExp = (s: string) => s.replace(/[.*+?^${}()|[\]\\']/g, "\\$&");

/** The definition `short` in `file`, with its doc comment, up to the next top-level item; null if absent. */
export function definitionIn(file: LeanFile, short: string): Definition | null {
  const lines = file.text.split("\n");
  const head = new RegExp(`^(?:(?:noncomputable|private|protected|partial)\\s+)*(?:def|abbrev)\\s+${escapeRegExp(short)}(?:\\s|$|:)`);
  const at = lines.findIndex((l) => head.test(l));
  if (at < 0) return null;
  let start = at;
  if (start > 0 && lines[start - 1].trimEnd().endsWith("-/")) {
    while (start > 0 && !lines[start].trimStart().startsWith("/--")) start--;
  }
  let end = at + 1;
  while (end < lines.length && (lines[end].startsWith(" ") || (lines[end] === "" && lines[end + 1]?.startsWith(" ")))) end++;
  return { name: short, module: file.module, line: start + 1, text: lines.slice(start, end).join("\n") };
}

/** Where `name` is defined: a qualified name in the file declaring its namespace, else any file but `from`. */
function resolve(files: LeanFile[], name: string, from: string): Definition | null {
  const parts = name.split(".");
  const short = parts[parts.length - 1];
  if (parts.length > 1) {
    const ns = parts.slice(0, -1).join(".");
    const home = files.find((f) => new RegExp(`^namespace\\s+${escapeRegExp(ns)}\\s*$`, "m").test(f.text));
    return home ? definitionIn(home, short) : null;
  }
  for (const f of files) {
    if (f.module === from) continue;
    const found = definitionIn(f, short);
    if (found) return found;
  }
  return null;
}

/** The body of a definition when it is just another name (`def code : Code := vcg`), else null. */
function alias(def: Definition): string | null {
  const body = def.text.split(":=").slice(1).join(":=").trim();
  return IDENT.test(body) ? body : null;
}

/** The chain from the entry's `code` to the definition that does the work, and the functions that one calls. */
export function executedCode(files: LeanFile[], entry: LeanFile): { chain: Definition[]; uses: Definition[] } {
  const chain: Definition[] = [];
  let current = definitionIn(entry, "code");
  while (current && chain.length < MAX_HOPS) {
    chain.push(current);
    const next = alias(current);
    if (!next) break;
    current = resolve(files, next, current.module);
  }
  const last = chain[chain.length - 1];
  if (!last || alias(last)) return { chain, uses: [] };
  const called = [...new Set(last.text.split(":=").slice(1).join(":=").match(/[A-Za-z_][A-Za-z0-9_']*/g) ?? [])];
  const uses = called.map((n) => (n === last.name ? null : resolve(files, n, last.module)))
    .filter((d): d is Definition => d !== null && !d.module.startsWith("Dovetail.Exchange.Candidates."));
  return { chain, uses };
}
