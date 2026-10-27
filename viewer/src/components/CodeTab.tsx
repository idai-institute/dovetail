import { useEffect, useMemo, useState } from "react";
import { moduleSource } from "../api";
import type { Selected } from "../types";
import { Copy, Digest } from "./common";
import { highlightLeanLines, renderToks } from "./LeanCode";

interface File { key: string; module: string; path: string; group: string; origin: string; covered: string | null; text?: string; sha?: string }

const moduleOf = (path: string) => path.replace(/\.lean$/, "").split("/").join(".");
const importsOf = (text: string) => [...text.matchAll(/^import\s+(\S+)/gm)].map((m) => m[1]);

/** Every Lean file a negotiation involves, grouped by where it comes from and what vouches for it. */
export function CodeTab({ runName, sel }: { runName: string; sel: Selected }) {
  const { neg } = sel;
  const local: File[] = useMemo(() => {
    const out: File[] = [];
    for (const s of neg.specs) for (const [path, text] of Object.entries(s.source?.files ?? {}))
      out.push({ key: `spec${s.version}:${path}`, module: moduleOf(path), path, group: `Spec v${s.version} — sent by ${neg.client}`,
                 origin: s.source?.library ? `rendered from library entry ${s.source.library.entry_id}` : "written by the client",
                 covered: `sealed by ${neg.client}; covered by spec digest`, text: String(text), sha: s.source_sha256 });
    for (const p of neg.proposals) for (const [path, text] of Object.entries(p.package?.files ?? {}))
      out.push({ key: `pkg${p.round}:${path}`, module: moduleOf(path), path, group: `Package round ${p.round} — sent by ${neg.provider}`,
                 origin: p.package?.library ? "library reference package" : "authored by the provider",
                 covered: "covered by the package digest", text: String(text), sha: p.package_sha256 });
    return out;
  }, [neg]);
  const [extra, setExtra] = useState<Map<string, File | "missing">>(new Map());
  const [current, setCurrent] = useState<string>(() => local.find((f) => f.group.startsWith("Package"))?.key ?? local[0]?.key ?? "");
  useEffect(() => { setExtra(new Map()); setCurrent(local.slice().reverse().find((f) => f.group.startsWith("Package") && !f.path.endsWith("Exec.lean"))?.key ?? local[0]?.key ?? ""); }, [local]);

  // Fetch the imported Dovetail.Exchange modules (transitively) so the implementation is visible too.
  useEffect(() => {
    let cancelled = false;
    (async () => {
      const known = new Set(local.map((f) => f.module));
      const queue = local.flatMap((f) => importsOf(f.text ?? "")).filter((m) => m.startsWith("Dovetail.Exchange.") && !known.has(m));
      const found = new Map<string, File | "missing">();
      while (queue.length) {
        const m = queue.shift()!;
        if (found.has(m) || known.has(m)) continue;
        try {
          const src = await moduleSource(runName, m);
          found.set(m, { key: `mod:${m}`, module: m, path: src.path, group: "Imported pxc library modules (shared tree — NOT in any digest)",
                         origin: src.origin, covered: null, text: src.text });
          for (const i of importsOf(src.text)) if (i.startsWith("Dovetail.Exchange.")) queue.push(i);
        } catch { found.set(m, "missing"); }
      }
      if (!cancelled) setExtra(found);
    })();
    return () => { cancelled = true; };
  }, [local, runName]);

  const files = [...local, ...[...extra.values()].filter((f): f is File => f !== "missing")];
  const [opened, setOpened] = useState<File | null>(null);
  const file = opened && opened.key === current ? opened : files.find((f) => f.key === current) ?? null;

  const open = async (module: string) => {
    const hit = files.find((f) => f.module === module);
    if (hit) { setOpened(null); setCurrent(hit.key); return; }
    try {
      const src = await moduleSource(runName, module);
      const f: File = { key: `ext:${module}`, module, path: src.path, group: "Dovetail", origin: src.origin, covered: null, text: src.text };
      setOpened(f); setCurrent(f.key);
    } catch (e) { alert(String(e)); }
  };

  const groups = new Map<string, File[]>();
  for (const f of files) groups.set(f.group, [...(groups.get(f.group) ?? []), f]);

  return (
    <div className="codetab">
      <div className="filelist card">
        {[...groups.entries()].map(([g, fs]) => (
          <div key={g} className="side-section">
            <div className="side-title">{g}</div>
            {fs.map((f) => (
              <button key={f.key} className={`side-item${f.key === current ? " sel" : ""}`} onClick={() => { setOpened(null); setCurrent(f.key); }}>
                <span className="mono" style={{ fontSize: 11 }}>{f.module.replace("Dovetail.Exchange.", "…")}</span>
              </button>
            ))}
          </div>
        ))}
        <div className="muted" style={{ padding: "8px 12px", fontSize: 11 }}>Click an <span className="kw">import</span> line to open that module.</div>
      </div>
      <div className="card">
        {!file ? <div className="empty">No file.</div> : <>
          <h3 className="mono" style={{ fontSize: 12 }}>{file.module}<span className="spacer" /><Copy text={file.text ?? ""} /></h3>
          <div className="filemeta">
            <span className="chip">{file.origin}</span>
            {file.covered ? <span className="chip good">✓ {file.covered} <Digest sha={file.sha} /></span>
                          : <span className="chip warn">⚠ not covered by any digest exchanged in this negotiation</span>}
            <span className="muted mono" style={{ fontSize: 11 }}>{file.path}</span>
          </div>
          <LinkedCode text={file.text ?? ""} onImport={open} />
        </>}
      </div>
    </div>
  );
}

function LinkedCode({ text, onImport }: { text: string; onImport: (m: string) => void }) {
  const lines = text.replace(/\n$/, "").split("\n");
  const toks = useMemo(() => highlightLeanLines(text.replace(/\n$/, "")), [text]);
  return (
    <div className="code" style={{ maxHeight: "none" }}>
      {lines.map((line, i) => {
        const m = line.match(/^import\s+(\S+)/);
        return (
          <div className="code-line" key={i}>
            <span className="ln">{i + 1}</span>
            {m ? <span><span className="kw">import </span><button className="link mono" onClick={() => onImport(m[1])}>{m[1]}</button></span>
               : <span>{renderToks(toks[i] ?? [])}</span>}
          </div>
        );
      })}
    </div>
  );
}
