import { useEffect, useMemo, useState } from "react";
import { moduleSource } from "../api";
import type { Selected } from "../types";
import { Copy, Digest } from "./common";
import { type Definition, executedCode } from "./codeChain";
import { highlightLeanLines, renderToks } from "./LeanCode";

interface File { key: string; module: string; path: string; group: string; origin: string; covered: string | null; text?: string; sha?: string }

const moduleOf = (path: string) => path.replace(/\.lean$/, "").split("/").join(".");
const importsOf = (text: string) => [...text.matchAll(/^import\s+(\S+)/gm)].map((m) => m[1]);
/** Modules fetched with a package: pxc's own Lean and the Dovetail code an agreed mechanism runs, not all of Dovetail. */
const FETCHED = ["Dovetail.Exchange.", "Dovetail.Mechanisms.", "Dovetail.Optimization."];
const fetched = (m: string) => FETCHED.some((p) => m.startsWith(p));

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

  useEffect(() => {
    let cancelled = false;
    (async () => {
      const known = new Set(local.map((f) => f.module));
      const queue = local.flatMap((f) => importsOf(f.text ?? "")).filter((m) => fetched(m) && !known.has(m));
      const found = new Map<string, File | "missing">();
      while (queue.length) {
        const m = queue.shift()!;
        if (found.has(m) || known.has(m)) continue;
        try {
          const src = await moduleSource(runName, m);
          const group = m.startsWith("Dovetail.Exchange.") ? "Imported pxc library modules (shared tree — NOT in any digest)"
            : "Dovetail mechanism source (display only)";
          found.set(m, { key: `mod:${m}`, module: m, path: src.path, group, origin: src.origin, covered: null, text: src.text });
          for (const i of importsOf(src.text)) if (fetched(i)) queue.push(i);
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

  const entry = local.slice().reverse().find((f) => f.group.startsWith("Package") && !f.path.endsWith("Exec.lean"));
  const executed = entry?.text ? executedCode(files.map((f) => ({ module: f.module, text: f.text ?? "" })),
                                             { module: entry.module, text: entry.text }) : null;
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
      <div>
      {executed && executed.chain.length > 0 && <ExecutedCode chain={executed.chain} uses={executed.uses} onOpen={open} />}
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
    </div>
  );
}

/** The definition the executor actually runs, reached from the package's `code`, and the functions it calls. */
function ExecutedCode({ chain, uses, onOpen }: { chain: Definition[]; uses: Definition[]; onOpen: (m: string) => void }) {
  const last = chain[chain.length - 1];
  return (
    <div className="card executed">
      <h3>Code referenced by the package</h3>
      <p className="muted">This source lookup is approximate and helps navigation. Verification receipts record the proof and executable evidence.</p>
      <div className="muted" style={{ fontSize: 12 }}>
        {chain.map((d, i) => (
          <span key={`${d.module}.${d.name}`}>{i > 0 && " → "}<button type="button" className="link mono" onClick={() => onOpen(d.module)}>
            {d.module.split(".").slice(-1)[0]}.{d.name}</button></span>
        ))}
      </div>
      <h4 className="mono">{last.module} · line {last.line}</h4>
      <LeanBlock text={last.text} firstLine={last.line} />
      {uses.length > 0 && <>
        <h4>It calls</h4>
        {uses.map((d) => (
          <div key={`${d.module}.${d.name}`}>
            <div className="muted mono" style={{ fontSize: 11 }}>
              <button type="button" className="link mono" onClick={() => onOpen(d.module)}>{d.module}</button> · line {d.line}
            </div>
            <LeanBlock text={d.text} firstLine={d.line} />
          </div>
        ))}
      </>}
    </div>
  );
}

/** A definition's lines, numbered as in its file: one line-number cell and one code cell per row, like LinkedCode. */
function LeanBlock({ text, firstLine }: { text: string; firstLine: number }) {
  const toks = useMemo(() => highlightLeanLines(text), [text]);
  return (
    <div className="code">
      {toks.map((t, i) => (
        <div className="code-line" key={firstLine + i}>
          <span className="ln">{firstLine + i}</span>
          <span>{renderToks(t)}</span>
        </div>
      ))}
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
