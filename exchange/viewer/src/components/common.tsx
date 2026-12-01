import { useState } from "react";
import type { Json } from "../types";

export function fmtTime(at: string | null | undefined): string {
  if (!at) return "—";
  const d = new Date(at);
  return isNaN(+d) ? at : d.toISOString().replace("T", " ").slice(0, 19) + "Z";
}

export function clock(at: string | null | undefined): string {
  if (!at) return "";
  const d = new Date(at);
  return isNaN(+d) ? "" : d.toISOString().slice(11, 19);
}

export function JsonTree({ value, name, openDepth = 1, depth = 0 }: { value: Json; name?: string; openDepth?: number; depth?: number }) {
  const key = name !== undefined ? <span className="k">{name}: </span> : null;
  if (value === null || typeof value !== "object") {
    const cls = typeof value === "string" ? "s" : typeof value === "number" ? "n" : "b";
    return <div className="row">{key}<span className={cls}>{typeof value === "string" ? JSON.stringify(value) : String(value)}</span></div>;
  }
  const entries: [string, Json][] = Array.isArray(value) ? value.map((v, i) => [String(i), v]) : Object.entries(value);
  const label = Array.isArray(value) ? `[${entries.length}]` : `{${entries.length}}`;
  if (entries.length === 0) return <div className="row">{key}<span className="muted">{Array.isArray(value) ? "[]" : "{}"}</span></div>;
  return (
    <details open={depth < openDepth}>
      <summary>{key}<span className="muted">{label}</span></summary>
      {entries.map(([k, v]) => <JsonTree key={k} name={k} value={v} openDepth={openDepth} depth={depth + 1} />)}
    </details>
  );
}

export function Tree({ value, open = 1 }: { value: unknown; open?: number }) {
  return <div className="jt"><JsonTree value={value as Json} openDepth={open} /></div>;
}

export function Copy({ text }: { text: string }) {
  const [done, setDone] = useState(false);
  return (
    <button className="btn copy" onClick={() => { navigator.clipboard?.writeText(text); setDone(true); setTimeout(() => setDone(false), 1200); }}>
      {done ? "copied" : "copy"}
    </button>
  );
}

/** A sha256 shortened; `expect` colours it by whether it matches. */
export function Digest({ sha, expect }: { sha?: string | null; expect?: string | null }) {
  if (!sha) return <span className="muted">—</span>;
  const cls = expect === undefined || expect === null ? "" : sha === expect ? " match" : " mismatch";
  return <span className={"digest" + cls} title={sha}>{sha.slice(0, 12)}…</span>;
}

const STATE_CLASS: Record<string, string> = {
  accepted: "good", closed: "good", completed: "good", declined: "bad", expired: "bad", failed: "bad", withdrawn: "warn",
  committed: "good", implemented: "good", rejected: "bad",
};

export function StateBadge({ state }: { state?: string | null }) {
  return <span className={`badge ${STATE_CLASS[state ?? ""] ?? ""}`}>{state ?? "—"}</span>;
}

export function Verdict({ passed, label }: { passed?: boolean | null; label?: string }) {
  if (passed === null || passed === undefined) return null;
  return <span className={`badge ${passed ? "good" : "bad"}`}>{passed ? "✓ " : "✗ "}{label ?? (passed ? "pass" : "fail")}</span>;
}

const LEAN_KW = /\b(import|namespace|end|def|theorem|lemma|abbrev|structure|inductive|noncomputable|section|example|by|fun|let|match|with|where|open|instance)\b/g;

/** Lean (or any text) with line numbers and light keyword/comment colouring. */
export function Code({ text, path }: { text: string; path?: string }) {
  const lines = text.replace(/\n$/, "").split("\n");
  let inComment = false;
  return (
    <>
      {path && <div className="file-head">{path}<span className="spacer" /><Copy text={text} /></div>}
      <div className="code">
        {lines.map((line, i) => {
          const starts = line.includes("/-"), ends = line.includes("-/");
          const comment = inComment || starts || line.trimStart().startsWith("--");
          if (starts && !ends) inComment = true;
          if (ends) inComment = false;
          return (
            <div className="code-line" key={i}>
              <span className="ln">{i + 1}</span>
              {comment ? <span className="cm">{line}</span> : <span>{highlight(line)}</span>}
            </div>
          );
        })}
      </div>
    </>
  );
}

function highlight(line: string) {
  const out: (string | JSX.Element)[] = [];
  let last = 0;
  for (const m of line.matchAll(LEAN_KW)) {
    out.push(line.slice(last, m.index), <span className="kw" key={m.index}>{m[0]}</span>);
    last = (m.index ?? 0) + m[0].length;
  }
  out.push(line.slice(last));
  return out;
}

export function Kv({ rows }: { rows: [string, React.ReactNode][] }) {
  return <dl className="kv">{rows.map(([k, v]) => [<dt key={k + "k"}>{k}</dt>, <dd key={k + "v"}>{v ?? "—"}</dd>])}</dl>;
}
