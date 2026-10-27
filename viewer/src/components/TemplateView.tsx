import type { Obj } from "../types";
import { highlightLean, renderToks } from "./LeanCode";

/** What the exchange fills in for each built-in hole (see src/pxc/library/render.py `placement`). */
const SYSTEM_HOLES: Record<string, [meaning: string, example: string]> = {
  client: ["the client (requester) agent", "alice"],
  neg: ["the negotiation, as a Lean name", "N0123456789ab"],
  version: ["the spec version", "1"],
  spec_module: ["Lean module of the client's spec", "Dovetail.Exchange.Requests.alice.N0123456789abV1"],
  spec_path: ["file of that module", "Dovetail/Exchange/Requests/alice/N0123456789abV1.lean"],
  provider: ["the provider agent", "bob"],
  round: ["the proposal round", "1"],
  candidate_module: ["Lean module of the provider's package", "Dovetail.Exchange.Candidates.bob.N0123456789abR1"],
  candidate_path: ["file of that module", "Dovetail/Exchange/Candidates/bob/N0123456789abR1.lean"],
  candidate_dir: ["the provider's package folder", "Dovetail/Exchange/Candidates/bob"],
};
const HOLE = /@@([A-Za-z0-9_.]+)@@/g;

function holeTitle(name: string): string {
  const [prefix, key] = name.split(".", 2);
  if (prefix === "param") return `your parameter "${key}", written as a Lean value`;
  if (prefix === "param_json") return `your parameter "${key}", as a Lean string holding its JSON`;
  const sys = SYSTEM_HOLES[name];
  return sys ? `${sys[0]}, e.g. ${sys[1]}` : name;
}

function Hole({ name }: { name: string }) {
  const param = name.startsWith("param");
  return <span className={`hole ${param ? "param" : "system"}`} title={holeTitle(name)}>{param ? name.split(".", 2)[1] : name}</span>;
}

/** Lean text with its `@@holes@@` shown as labelled pills (hover for what fills them). */
function LeanTemplate({ text }: { text: string }) {
  const out: (string | JSX.Element)[] = [];
  let last = 0, m: RegExpExecArray | null, k = 0;
  HOLE.lastIndex = 0;
  while ((m = HOLE.exec(text))) {
    out.push(<span key={`t${k++}`}>{renderToks(highlightLean(text.slice(last, m.index)))}</span>);
    out.push(<Hole key={`h${k++}`} name={m[1]} />);
    last = m.index + m[0].length;
  }
  out.push(<span key={`t${k++}`}>{renderToks(highlightLean(text.slice(last)))}</span>);
  return <pre className="code lean" style={{ padding: 8, maxHeight: 520 }}>{out}</pre>;
}

/** Inline text (a path or a module name) with holes as pills. */
function Templated({ text }: { text: string }) {
  const parts = text.split(/(@@[A-Za-z0-9_.]+@@)/);
  return <span className="mono">{parts.map((p, i) => p.startsWith("@@") ? <Hole key={i} name={p.slice(2, -2)} /> : p)}</span>;
}

function typeOf(s: Obj): string {
  if (s.enum) return s.enum.map((v: unknown) => JSON.stringify(v)).join(" | ");
  if (s.type === "array") return `list of ${s.items ? typeOf(s.items) : "values"}${s.uniqueItems ? " (no repeats)" : ""}`;
  return s.type ?? "any";
}

function FileBlock({ path, text, note }: { path: string; text: string; note?: string }) {
  return <div className="tfile">
    <div className="tfile-head"><Templated text={path} />{note && <span className="chip">{note}</span>}</div>
    <LeanTemplate text={text} />
  </div>;
}

/** A request template, explained: what you fill in, what the exchange fills in, and the files it renders. */
export function TemplateView({ t }: { t: Obj }) {
  const schema = t.params_schema ?? {};
  const params = Object.entries<Obj>(schema.properties ?? {});
  const required = new Set<string>(schema.required ?? []);
  const allText = JSON.stringify([t.spec, t.reference]);
  const used = Object.keys(SYSTEM_HOLES).filter((n) => allText.includes(`@@${n}@@`));
  const ref = t.reference;
  return (
    <div className="template">
      <p className="muted">
        A template is a set of Lean files with holes, shown as <Hole name="param.x" /> (a parameter you choose) and{" "}
        <Hole name="client" /> (a name the exchange fills in). Instantiating it (<code>pxc library instantiate</code> or{" "}
        <code>library_instantiate</code>) fills every hole and gives the client a spec to seal, and the provider a ready-made
        package that proves it. Hover a hole to see what goes there.
      </p>

      <h4>Requirement in English</h4>
      <p className="md">{t.english}</p>

      <h4>Parameters you choose</h4>
      {params.length === 0 ? <div className="muted">None.</div> : <table className="ttable"><thead><tr><th>name</th><th>type</th><th></th><th>meaning</th></tr></thead><tbody>
        {params.map(([name, s]) => <tr key={name}><td><Hole name={`param.${name}`} /></td><td className="mono">{typeOf(s)}</td>
          <td>{required.has(name) ? <span className="chip">required</span> : s.default !== undefined ? <span className="muted">default {JSON.stringify(s.default)}</span> : null}</td>
          <td>{s.description ?? ""}</td></tr>)}
      </tbody></table>}

      <h4>Filled in by the exchange</h4>
      <table className="ttable"><tbody>
        {used.map((n) => <tr key={n}><td><Hole name={n} /></td><td>{SYSTEM_HOLES[n][0]}</td><td className="mono muted">{SYSTEM_HOLES[n][1]}</td></tr>)}
      </tbody></table>

      <h4>① The spec the client seals</h4>
      <div className="muted">Requirement declaration: <Templated text={t.spec?.declaration ?? t.spec?.module ?? ""} /></div>
      {Object.entries<string>(t.spec?.files ?? {}).map(([path, text]) => <FileBlock key={path} path={path} text={text} />)}

      {ref && <>
        <h4>② The reference package a provider can propose</h4>
        <div className="muted">If the provider proposes exactly this package, the client may accept on library trust (digest match) instead of re-running Dovetail.</div>
        {Object.entries<string>(ref.files ?? {}).map(([path, text]) => <FileBlock key={path} path={path} text={text} note={path === ref.entrypoint ? "entrypoint (what the executor runs)" : undefined} />)}
        {ref.io && <><h4>Who supplies and receives what</h4><table className="ttable"><tbody>
          {Object.entries<string>(ref.io.inputs ?? {}).map(([k, who]) => <tr key={`i${k}`}><td className="mono">{k}</td><td>input from the <b>{who}</b></td></tr>)}
          {Object.entries<string>(ref.io.outputs ?? {}).map(([k, who]) => <tr key={`o${k}`}><td className="mono">{k}</td><td>output to the <b>{who}</b></td></tr>)}
        </tbody></table></>}
        {ref.manifest?.assumptions?.length > 0 && <><h4>Stated assumptions (outside the proof)</h4>
          <ul>{ref.manifest.assumptions.map((a: string, i: number) => <li key={i}>{a}</li>)}</ul></>}
      </>}

      <details><summary className="muted">Raw catalog JSON</summary><pre style={{ whiteSpace: "pre-wrap" }}>{JSON.stringify(t, null, 1)}</pre></details>
    </div>
  );
}
