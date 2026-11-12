import type { Obj, Party, Run, Selected } from "../types";
import { Code, Digest, fmtTime, Kv, StateBadge, Tree, Verdict } from "./common";
import { foldError } from "./Timeline";

const FLOW = ["posed", "proposed", "countered", "reviewing", "accepted", "closed"];

export function partyOf(run: Run, agent: string): Party | undefined {
  return run.parties.find((p) => p.agent_id === agent);
}

/** The headline: who asked whom for what, where it ended, and whether the scenario met its expectation. */
export function Overview({ run, sel }: { run: Run; sel: Selected }) {
  const { neg } = sel;
  const reached = new Set(neg.events.map((e) => e.kind === "review_requested" ? "reviewing" : e.kind));
  const ev = run.evidence;
  const execRuns = run.executor.runs.filter((r) => r.neg_id === neg.neg_id);
  const agreement = neg.agreement;
  const spec = neg.specs[neg.specs.length - 1];
  return (
    <>
      <div className="card">
        <h3>{neg.title}<StateBadge state={neg.state} />{ev.scenario && <Verdict passed={ev.passed} label={`expected ${ev.expected_state}${ev.expected_runs ? `, ${ev.expected_runs} runs` : ""}`} />}</h3>
        <div className="stepper">
          {FLOW.map((s, i) => [
            i > 0 && <span className="step-sep" key={s + "-"} />,
            <span key={s} className={`step${neg.state === s ? " now" : reached.has(s) ? " done" : ""}`}>{s}</span>,
          ])}
          {["declined", "expired", "withdrawn"].includes(neg.state) && <><span className="step-sep" /><span className="step bad">{neg.state}</span></>}
        </div>
        <Kv rows={[
          ["negotiation", <span className="mono">{neg.neg_id}</span>], ["exchange", sel.exchange_id],
          ["client → provider", `${neg.client} → ${neg.provider}`], ["rounds · spec versions", `${neg.round} · ${neg.spec_version}`],
          ["deadline", fmtTime(neg.deadline_at)], ["opened · last change", `${fmtTime(neg.created_at)} · ${fmtTime(neg.updated_at)}`],
          ...(neg.decline ? [["declined", `by ${neg.decline.by} (${neg.decline.code}): ${neg.decline.reason}`] as [string, string]] : []),
          ...(agreement ? [["agreement", <>round {agreement.round}, package <Digest sha={agreement.package_sha256} />, executor {agreement.executor_id}</>] as [string, JSX.Element],
                           ["terms", `${agreement.max_runs == null ? "unlimited runs" : `at most ${agreement.max_runs} runs`} until ${fmtTime(agreement.expires_at)}`] as [string, string]] : []),
          ...(neg.closed ? [["closed", `by ${neg.closed.by}: ${neg.closed.reason}`] as [string, string]] : []),
        ]} />
      </div>
      {spec && <div className="card"><h3>What the client asked for</h3>
        {neg.specs.map((s) => <div key={s.version}><div className="muted">{s.version === 1 ? "request" : `counter → spec v${s.version}`}{s.source?.library ? ` · library ${s.source.library.entry_id}` : ""}</div>
          <div className="english">{s.english}</div></div>)}</div>}
      <div className="card">
        <h3>Runs under the agreement <span className="muted">negotiated once, run {execRuns.length} time{execRuns.length === 1 ? "" : "s"}</span></h3>
        {execRuns.length ? execRuns.map((r) => <div key={r.run}><h4>Run {r.run} <span className="muted">{fmtTime(r.opened_at)}</span></h4><Output run={r} /></div>)
          : <div className="empty">{agreement ? "Agreed, but the client has not run it yet." : "No agreement, so nothing ran."}</div>}
      </div>
      {ev.timeline && <details className="card"><summary><b>Demo driver log</b></summary><pre style={{ whiteSpace: "pre-wrap" }}>{ev.timeline.join("\n")}</pre></details>}
    </>
  );
}

function Output({ run }: { run: Obj }) {
  const outputs = run.outputs_json;
  return (
    <>
      <Kv rows={[["status", <span className={`st ${run.status === "completed" ? "ok" : "error"}`}>{run.status}</span>],
                 ["inputs", (run.inputs ?? []).map((i: Obj) => `${i.slot} (from ${i.submitted_by})`).join(", ") || "—"],
                 ["executed package", <Digest sha={run.package_sha256} />], ["finished", fmtTime(run.finished_at)],
                 ...(run.error ? [["error", run.error] as [string, string]] : [])]} />
      {outputs && Object.entries(outputs).map(([slot, value]) => (
        <div key={slot}><h4>{slot} <span className="muted">what the executor released</span></h4><Answers value={value} /></div>
      ))}
    </>
  );
}

/** A list of row lists (data-access answers) as tables; anything else as a tree. */
export function Answers({ value }: { value: any }) {
  if (!Array.isArray(value) || !value.every((a) => Array.isArray(a))) return <Tree value={value} open={2} />;
  return <>{value.map((rows: Obj[], i: number) => {
    const cols = [...new Set(rows.flatMap((r) => Object.keys(r)))];
    return <table className="out-table" key={i} style={{ marginBottom: 8 }}>
      <thead><tr><th>#{i + 1}</th>{cols.map((c) => <th key={c}>{c}</th>)}</tr></thead>
      <tbody>{rows.map((r, j) => <tr key={j}><td className="muted">{j + 1}</td>{cols.map((c) => <td key={c}>{r[c] ?? ""}</td>)}</tr>)}</tbody>
    </table>;
  })}</>;
}

/** Each spec version: the English, where it came from, both parties' seals, and the Lean text. */
export function Specs({ run, sel }: { run: Run; sel: Selected }) {
  const { neg } = sel;
  return <>{neg.specs.slice().reverse().map((s) => {
    const source = s.source ?? {};
    const seals = run.parties.flatMap((p) => p.seals.filter((x) => x.neg_id === neg.neg_id && x.spec_version === s.version).map((x): Obj => ({ ...x, party: p.agent_id })));
    return (
      <div className="card" key={s.version}>
        <h3>Spec v{s.version}<span className="muted">{fmtTime(s.created_at)}</span></h3>
        <div className="english">{s.english}</div>
        <Kv rows={[["module", <span className="mono">{source.module}</span>], ["declaration", <span className="mono">{source.declaration}</span>],
                   ["library", source.library ? <>{source.library.entry_id} <span className="mono muted">{JSON.stringify(source.library.params)}</span></> : "written directly (not from the library)"],
                   ["source digest", <Digest sha={s.source_sha256} />],
                   ...seals.map((x) => [`seal by ${x.party}`, <><Digest sha={x.seal?.sha256} /> <span className="muted">{x.party === neg.client ? "the only seal the client's accept gate trusts" : "sealed locally for self_check"}</span></>] as [string, JSX.Element])]} />
        {Object.entries(source.files ?? {}).map(([path, text]) => <Code key={path} path={path} text={String(text)} />)}
      </div>
    );
  })}</>;
}

/** Each round: the package, every check either party ran on it, and what the client did. */
export function Proposals({ run, sel }: { run: Run; sel: Selected }) {
  const { neg } = sel;
  if (!neg.proposals.length) return <div className="empty">No proposals.</div>;
  return <>{neg.proposals.slice().reverse().map((p) => {
    const pkg = p.package ?? {};
    const receipts = run.parties.flatMap((party) => party.receipts.filter((r) => r.package_sha256 === p.package_sha256).map((r): Obj => ({ ...r, party: party.agent_id })));
    const accepted = neg.agreement?.package_sha256 === p.package_sha256;
    return (
      <div className="card" key={p.round}>
        <h3>Round {p.round}{accepted && <span className="badge good">accepted</span>}{pkg.library && <span className="badge">library reference</span>}<span className="muted">{fmtTime(p.at)}</span></h3>
        <Kv rows={[["package", <Digest sha={p.package_sha256} />], ["executor", p.executor?.executor_id ?? "—"], ["notes", p.notes || pkg.notes],
                   ["spec version", p.spec_version], ["entrypoint", <span className="mono">{pkg.entrypoint ?? "—"}</span>],
                   ["io", pkg.io ? <span className="mono">{JSON.stringify(pkg.io)}</span> : "—"]]} />
        <h4>Checks on this exact package</h4>
        {receipts.length ? <table><thead><tr><th>by</th><th>kind</th><th>result</th><th>Dovetail report</th><th>against spec</th></tr></thead><tbody>
          {receipts.map((r) => {
            const rep = r.receipt?.report ?? {};
            return <tr key={r.id + r.party}><td>{r.party}</td><td>{r.kind}</td>
              <td className={`st ${r.ok ? "ok" : "error"}`}>{r.ok ? "passed" : "failed"}</td>
              <td>{r.kind === "library-trust" ? "digest equals the trusted library's reference" : rep.status ? `${rep.status}, ${rep.specification_status}, ${rep.requirement_count ?? "?"} requirements, ${rep.kernel_checked_declarations ?? "?"} declarations replayed` : (r.receipt?.error ?? "—")}
                {r.receipt?.error && rep.status && <div className="muted">{r.receipt.error}</div>}</td>
              <td><Digest sha={r.spec_source_sha256} /></td></tr>;
          })}</tbody></table> : <div className="empty">Nobody checked this package.</div>}
        <details><summary><b>Dovetail manifest</b></summary><Tree value={pkg.manifest} open={2} /></details>
        {Object.entries(pkg.files ?? {}).map(([path, text]) => <Code key={path} path={path} text={String(text)} />)}
      </div>
    );
  })}</>;
}

/** Human reviews and every gate decision both gateways made (the rules the agents could not override). */
export function Gates({ run, sel }: { run: Run; sel: Selected }) {
  const { neg } = sel;
  return (
    <>
      <div className="card">
        <h3>Human reviews</h3>
        {neg.reviews.length ? <table><thead><tr><th>requested by</th><th>summary</th><th>status</th><th>note</th><th>decided</th></tr></thead><tbody>
          {neg.reviews.map((r) => <tr key={r.review_id}><td>{r.requested_by}</td><td>{r.summary}</td>
            <td className={`st ${r.status === "approved" ? "ok" : r.status === "rejected" ? "error" : ""}`}>{r.status}</td><td>{r.note}</td><td>{fmtTime(r.decided_at)}</td></tr>)}
        </tbody></table> : <div className="empty">No human review was requested.</div>}
      </div>
      {run.parties.map((p) => {
        const rows = p.audit.filter((a) => a.neg_id === neg.neg_id || a.neg_id === null);
        return (
          <div className="card" key={p.agent_id}>
            <h3>{p.agent_id}'s gateway <span className="muted">{p.role} · policy enforced in code</span></h3>
            <details><summary>Policy</summary><Tree value={p.config.policy} open={1} /></details>
            {rows.length ? <table><thead><tr><th>time</th><th>action</th><th>decision</th><th>reasons</th></tr></thead><tbody>
              {rows.map((a) => <tr key={a.id}><td className="mono">{fmtTime(a.at)}</td><td className="mono">{a.action}</td>
                <td className={`st ${a.allowed ? "ok" : "error"}`}>{a.allowed ? "allowed" : "refused"}</td>
                <td>{(Array.isArray(a.reasons) ? a.reasons : a.reasons ? [a.reasons] : []).join("; ")}</td></tr>)}
            </tbody></table> : <div className="empty">No gate decisions.</div>}
          </div>
        );
      })}
    </>
  );
}

/** The parties: configuration, private inputs, kickoff tasks and every agent turn. */
export function Agents({ run, onTurn }: { run: Run; onTurn: (party: string, turn: Obj) => void }) {
  return <div className="grid2">{run.parties.map((p) => (
    <div className="card" key={p.agent_id}>
      <h3>{p.agent_id}<span className="badge">{p.role}</span><span className="badge mode">{p.config.backends?.negotiator?.kind}</span></h3>
      <Kv rows={[["exchanges", (p.config.exchanges ?? []).map((e: Obj) => e.exchange_id).join(", ")],
                 ["executors", (p.config.executors ?? []).map((e: Obj) => e.executor_id).join(", ")],
                 ["human review", p.config.policy?.require_human_review], ["trusted libraries", (p.config.policy?.trusted_libraries ?? []).join(", ")]]} />
      {Object.keys(p.inputs).length > 0 && <details><summary><b>Private inputs</b> <span className="muted">read by the gateway, never shown to the model</span></summary><Tree value={p.inputs} open={2} /></details>}
      <h4>Turns</h4>
      <table><thead><tr><th>started</th><th>trigger</th><th>negotiation</th><th>result</th></tr></thead><tbody>
        {p.turns.map((t) => <tr key={t.turn_id}><td className="mono">{fmtTime(t.started_at)}</td>
          <td><button className="link" onClick={() => onTurn(p.agent_id, t)}>{t.trigger}</button></td><td className="mono">{t.neg_id ?? "—"}</td>
          <td className={`st ${t.ok ? "ok" : "error"}`}>{t.ok ? "ok" : foldError(t.error)}</td></tr>)}
      </tbody></table>
    </div>
  ))}</div>;
}
