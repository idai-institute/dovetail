import { useEffect, useState } from "react";
import type { Obj } from "../types";
import katex from "katex";
import "katex/dist/katex.min.css";
import { Copy, fmtTime } from "./common";
import { LeanCode } from "./LeanCode";
import { TemplateView } from "./TemplateView";

const KINDS: [string, string][] = [["", "All"], ["property", "Properties"], ["proof", "Proofs"], ["primitive", "Primitives"], ["template", "Templates"]];

async function get<T>(path: string): Promise<T> {
  const r = await fetch(`/api${path}`);
  const body = await r.json();
  if (!r.ok) throw new Error(body.error ?? `${r.status} ${path}`);
  return body as T;
}

/** Browse and search the Dovetail-backed library: properties, proofs, primitives and request templates. */
export function LibraryPage() {
  const url = new URLSearchParams(window.location.search);
  const [q, setQ] = useState(url.get("q") ?? "");
  const [kind, setKind] = useState(url.get("kind") ?? "");
  const [reviewed, setReviewed] = useState("");
  const [data, setData] = useState<{ info: Obj; results: Obj[] } | null>(null);
  const [selected, setSelected] = useState<string | null>(url.get("entry"));
  const [entry, setEntry] = useState<Obj | null>(null);
  const [source, setSource] = useState<Obj | null>(null);
  const [error, setError] = useState<string | null>(null);

  useEffect(() => {
    const t = setTimeout(() => {
      const p = new URLSearchParams({ q, kind, reviewed });
      get<{ info: Obj; results: Obj[] }>(`/library?${p}`).then((d) => { setData(d); setError(null); }, (e) => setError(String(e)));
    }, 150);
    return () => clearTimeout(t);
  }, [q, kind, reviewed]);

  useEffect(() => {
    setEntry(null); setSource(null);
    if (selected) get<Obj>(`/library/entries/${encodeURIComponent(selected)}`).then(setEntry, (e) => setError(String(e)));
    const p = new URLSearchParams({ view: "library", q, kind });
    if (selected) p.set("entry", selected);
    window.history.replaceState(null, "", `?${p}`);
  }, [selected]);

  const openModule = (name: string) =>
    get<Obj>(`/library/module?name=${encodeURIComponent(name)}`).then(setSource, (e) => setError(String(e)));

  const info = data?.info;
  return (
    <div className="libpage">
      <div className="libhead">
        <input className="search big" autoFocus placeholder="Search properties, proofs, primitives, templates…  e.g. agreement, privacy, coalition" value={q} onChange={(e) => setQ(e.target.value)} />
        <div className="bar-row">
          {KINDS.map(([k, label]) => (
            <button key={k} className={`btn${kind === k ? " on" : ""}`} onClick={() => setKind(k)}>
              {label}{info && k ? <span className="muted"> {info.kinds?.[k] ?? 0}</span> : null}
            </button>
          ))}
          <span className="spacer" />
          <select className="btn" value={reviewed} onChange={(e) => setReviewed(e.target.value)}>
            <option value="">any review status</option><option value="yes">human reviewed</option><option value="no">not human reviewed</option>
          </select>
        </div>
        {info && <div className="muted" style={{ fontSize: 12 }}>
          {info.library_entries} entries · {info.human_reviewed} human reviewed · {info.machine_checked} machine-checked ·{" "}
          {info.store ? <>stored on branch <span className="mono">{info.branch}</span> of the Dovetail worktree</> : "read-only template catalog (run pxc library init)"}
        </div>}
      </div>
      {error && <div className="err-box">{error}</div>}
      <div className="libgrid">
        <div className="libresults">
          {data?.results.length === 0 && <div className="empty">No entries match.</div>}
          {data?.results.map((r) => (
            <button key={r.id} className={`libcard${selected === r.id ? " sel" : ""}`} onClick={() => setSelected(r.id)}>
              <div className="libcard-head">
                <span className={`chip kind-${r.kind}`}>{r.kind}{r.rank ? ` #${r.rank}` : ""}</span>
                <b>{r.title}</b>
              </div>
              {r.snippet && <div className="libsnip">{stripMd(r.snippet)}</div>}
              <div className="bubble-chips">
                <ReviewChip reviewed={r.human_reviewed} verdict={r.verdict} />
                <CheckChip status={r.check_status} />
                {r.source !== "dovetail" && <span className="chip">{r.source}</span>}
                {(r.tags ?? []).slice(0, 4).map((t: string) => <span className="chip" key={t}>{t}</span>)}
              </div>
            </button>
          ))}
        </div>
        <div className="libdetail">
          {!entry ? <div className="card muted">Pick an entry to read its meaning, Lean declarations, boundary and status.</div> : (
            <div className="card">
              <h3 style={{ fontSize: 16 }}>{entry.title}<span className={`chip kind-${entry.kind}`}>{entry.kind}{entry.rank ? ` #${entry.rank}` : ""}</span></h3>
              <div className={`statusline ${!entry.review?.human_reviewed ? "warn" : entry.review.verdict === "problems" ? "bad" : entry.review.verdict === "risks" ? "warn" : "ok"}`}>{entry.status_label}</div>
              {entry.meaning && <><h4>Meaning</h4><Markdown text={entry.meaning} onModule={openModule} /></>}
              {entry.boundary && <><h4>Boundary</h4><Markdown text={entry.boundary} onModule={openModule} /></>}
              {entry.lean?.length > 0 && <><h4>Lean</h4><table><tbody>
                {entry.lean.map((d: Obj, i: number) => <tr key={i}>
                  <td className="mono">{d.name}</td><td className="muted">{d.kind}</td>
                  <td><button className="link mono" onClick={() => openModule(d.module.replace(/\.lean$/, "").split("/").join("."))}>{d.module}</button></td></tr>)}
              </tbody></table></>}
              <h4>Machine check</h4>
              <div className="kv">
                <dt>status</dt><dd><CheckChip status={entry.check?.status} /></dd>
                <dt>checked</dt><dd>{fmtTime(entry.check?.checked_at)}{entry.check?.duration_s ? ` · ${Math.round(entry.check.duration_s)} s` : ""}</dd>
                <dt>toolchain</dt><dd className="mono">{entry.check?.lean_toolchain ?? "—"}</dd>
                <dt>Dovetail commit</dt><dd className="mono">{entry.check?.dovetail_commit?.slice(0, 12) ?? "—"}</dd>
                {(entry.check?.declarations ?? []).length > 0 && <><dt>axioms</dt><dd>{entry.check.declarations.map((d: Obj) => <div key={d.name} className="mono" style={{ fontSize: 11 }}>{d.name}: {(d.axioms ?? []).join(", ") || "none"}</div>)}</dd></>}
              </div>
              <h4>Human review</h4>
              {entry.review?.reviewers?.length ? entry.review.reviewers.map((r: Obj, i: number) => <div key={i}>{VERDICT[r.verdict]?.icon ?? "✅"} <b>{r.name}</b>{r.verdict && <> · {VERDICT[r.verdict].label}</>} <span className="muted">{fmtTime(r.at)}</span> {r.note}</div>)
                : <div className="muted">Nobody has reviewed this entry. Mark it with <code>pxc library review {entry.id} --by NAME --note "…"</code></div>}
              <h4>Source</h4><div className="muted">{entry.source}{entry.related?.length ? ` · related: ${entry.related.join(", ")}` : ""}</div>
              {entry.kind === "template" && entry.template && <><h4>How this template works</h4><TemplateView t={entry.template} /></>}
            </div>
          )}
          {source && <div className="card">
            <h3 className="mono" style={{ fontSize: 12 }}>{source.name}<span className="spacer" /><Copy text={source.text} /><button className="btn" onClick={() => setSource(null)}>close</button></h3>
            <div className="muted" style={{ fontSize: 11 }}>{source.origin} · {source.path}</div>
            <LeanCode text={source.text} style={{ padding: 8, maxHeight: 600 }} />
          </div>}
        </div>
      </div>
    </div>
  );
}

const VERDICT: Record<string, { icon: string; label: string; cls: string }> = {
  good: { icon: "🟩", label: "looks good", cls: "good" },
  risks: { icon: "🟨", label: "some risks", cls: "warn" },
  problems: { icon: "🟥", label: "clear problems", cls: "bad" },
};

function ReviewChip({ reviewed, verdict }: { reviewed: boolean; verdict?: string | null }) {
  if (!reviewed) return <span className="chip warn">not human reviewed</span>;
  const v = verdict ? VERDICT[verdict] : undefined;
  return v ? <span className={`chip ${v.cls}`}>{v.icon} human: {v.label}</span> : <span className="chip good">✅ human reviewed</span>;
}

function CheckChip({ status }: { status?: string }) {
  const cls = status === "machine-checked" ? "good" : status === "failed" ? "bad" : "";
  return <span className={`chip ${cls}`}>{status === "machine-checked" ? "⚙ machine-checked" : status === "failed" ? "✗ check failed" : "unchecked"}</span>;
}

const stripMd = (s: string) => s.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1").replace(/`/g, "");

/** Minimal markdown: paragraphs, \[…\] and \(…\) formulas (KaTeX), `code`, and links (Lean files open in the side panel). */
function Markdown({ text, onModule }: { text: string; onModule: (m: string) => void }) {
  const blocks = text.split(/\n\s*\n/);
  return <>{blocks.map((b, i) => <div key={i} className="md">{inline(b, onModule)}</div>)}</>;
}

function TeX({ tex, display }: { tex: string; display: boolean }) {
  const html = katex.renderToString(tex.trim(), { displayMode: display, throwOnError: false, strict: "ignore" });
  return <span className={display ? "formula-tex" : undefined} dangerouslySetInnerHTML={{ __html: html }} />;
}

function inline(text: string, onModule: (m: string) => void) {
  const out: (string | JSX.Element)[] = [];
  const re = /\\\[([\s\S]*?)\\\]|\$\$([\s\S]*?)\$\$|\[([^\]]+)\]\(([^)]+)\)|`([^`]+)`|\\\(([\s\S]*?)\\\)/g;
  let last = 0, m: RegExpExecArray | null;
  while ((m = re.exec(text))) {
    out.push(text.slice(last, m.index));
    if (m[1] !== undefined || m[2] !== undefined) out.push(<TeX key={m.index} tex={m[1] ?? m[2]} display />);
    else if (m[3]) {
      const target = m[4];
      const lean = target.match(/Dovetail\/[^#]+\.lean/);
      out.push(lean ? <button key={m.index} className="link" onClick={() => onModule(lean[0].replace(/\.lean$/, "").split("/").join("."))}>{m[3].replace(/`/g, "")}</button>
                    : <span key={m.index} className="mono">{m[3]}</span>);
    } else if (m[5]) out.push(<code key={m.index}>{m[5]}</code>);
    else out.push(<TeX key={m.index} tex={m[6]} display={false} />);
    last = m.index + m[0].length;
  }
  out.push(text.slice(last));
  return out;
}
