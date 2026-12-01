import { useCallback, useEffect, useState } from "react";
import { api } from "../api";
import type { Obj } from "../types";
import { fmtTime, Kv, StateBadge } from "./common";
import { LeanCode } from "./LeanCode";

const BUSY = new Set(["thinking", "implementing", "submitted"]);
const SIDE: Record<string, string> = { requester: "client", author: "provider", system: "center" };

const usd = (cost?: Obj) => (typeof cost?.usd === "number" ? `$${cost.usd.toFixed(4)}` : "—");

/** The author's sessions: each request from the first message to the library's verdict, and every model run. */
export function AuthorPage() {
  const url = new URLSearchParams(window.location.search);
  const [info, setInfo] = useState<Obj | null>(null);
  const [sessions, setSessions] = useState<Obj[]>([]);
  const [q, setQ] = useState("");
  const [selected, setSelected] = useState<string | null>(url.get("session"));
  const [session, setSession] = useState<Obj | null>(null);
  const [runs, setRuns] = useState<Obj[]>([]);
  const [error, setError] = useState<string | null>(null);

  const loadList = useCallback(() => api.authorSessions().then((d) => { setSessions(d.sessions); setError(null); }, (e) => setError(String(e))), []);
  useEffect(() => {
    api.authorInfo().then(setInfo, (e) => setError(String(e)));
    loadList();
    const t = setInterval(loadList, 15000);
    return () => clearInterval(t);
  }, [loadList]);

  const loadSession = useCallback(() => {
    if (!selected) return;
    Promise.all([api.authorSession(selected), api.authorRuns(selected)]).then(
      ([s, r]) => { setSession(s); setRuns(r.runs); setError(null); }, (e) => setError(String(e)));
  }, [selected]);
  useEffect(() => {
    setSession(null); setRuns([]); loadSession();
    const p = new URLSearchParams({ view: "author" });
    if (selected) p.set("session", selected);
    window.history.replaceState(null, "", `?${p}`);
  }, [selected, loadSession]);
  useEffect(() => {
    if (!session || !BUSY.has(session.state)) return;
    const t = setTimeout(() => { loadSession(); loadList(); }, 5000);
    return () => clearTimeout(t);
  }, [session, loadSession, loadList]);

  const shown = sessions.filter((s) => !q || `${s.entry_id} ${s.title} ${s.state} ${s.mode}`.toLowerCase().includes(q.toLowerCase()));
  return (
    <div className="libpage">
      <div className="libhead">
        <input className="search big" placeholder="Filter sessions by entry, title or state" value={q} onChange={(e) => setQ(e.target.value)} />
        {info && <div className="muted" style={{ fontSize: 12 }}>
          coder <span className="mono">{info.coder}</span> · {info.lean} · library <span className="mono">{info.library ?? "none"}</span> · at most {info.max_turns} turns and ${info.max_usd} per run
        </div>}
      </div>
      {error && <div className="err-box">{error}</div>}
      <div className="libgrid">
        <div className="libresults">
          {shown.length === 0 && <div className="empty">No sessions.</div>}
          {shown.map((s) => (
            <button type="button" key={s.session_id} className={`libcard${selected === s.session_id ? " sel" : ""}`} onClick={() => setSelected(s.session_id)}>
              <div className="libcard-head"><StateBadge state={s.state} /><b>{s.title}</b></div>
              <div className="libsnip"><span className="mono">{s.entry_id}</span> · {s.mode} · {fmtTime(s.updated_at)}</div>
            </button>
          ))}
        </div>
        <div className="libdetail">
          {!session ? <div className="card muted">Pick a session to read its conversation, statement, proof and every model run.</div>
            : <Session session={session} runs={runs} />}
        </div>
      </div>
    </div>
  );
}

function Session({ session: s, runs }: { session: Obj; runs: Obj[] }) {
  return (
    <>
      <div className="card">
        <h3 style={{ fontSize: 16 }}>{s.title}<StateBadge state={s.state} /></h3>
        <div className="muted">{s.next}</div>
        <Kv rows={[
          ["session", <span key="session" className="mono">{s.session_id}</span>],
          ["entry", <span key="entry" className="mono">{s.entry_id} ({s.namespace})</span>],
          ["mode / requester", `${s.mode} · ${s.requester}`],
          ["created / updated", `${fmtTime(s.created_at)} · ${fmtTime(s.updated_at)}`],
          ["cost of the last run", usd(s.cost)],
          ["library", s.library ? <span key="library" className="mono">{JSON.stringify(s.library)}</span> : "—"],
        ]} />
        {s.error && <div className="err-box">{s.error}</div>}
      </div>
      <div className="card">
        <h3>Conversation</h3>
        {(s.messages ?? []).map((m: Obj) => (
          <div className={`convo-row ${SIDE[m.role] ?? "center"}`} key={`${m.role}-${m.at}`}>
            <div className={`bubble ${m.role === "system" ? "system" : "msg"}`}>
              <div className="bubble-head">{m.role}<span className="time">{fmtTime(m.at)}</span></div>
              <div style={{ whiteSpace: "pre-wrap" }}>{m.text}</div>
            </div>
          </div>
        ))}
      </div>
      <div className="card">
        <h3>Statement{s.spec_check && <span className={`badge ${s.spec_ok ? "good" : "bad"}`}>{s.spec_ok ? "check ok" : "check failed"}</span>}</h3>
        {s.spec_text ? <LeanCode text={s.spec_text} style={{ padding: 8 }} /> : <div className="muted">No statement yet.</div>}
        {s.spec_check && <pre className="code">{s.spec_check}</pre>}
      </div>
      <div className="card">
        <h3>Proof</h3>
        {s.module_text ? <LeanCode text={s.module_text} style={{ padding: 8 }} /> : <div className="muted">No proof yet.</div>}
        {s.impl_check && <pre className="code">{s.impl_check}</pre>}
      </div>
      <div className="card">
        <h3>Model runs<span className="muted">{runs.length}</span></h3>
        {runs.length === 0 && <div className="muted">No runs recorded (sessions from before runs were kept have none).</div>}
        {runs.map((r, i) => <Run run={r} n={i + 1} key={r.started_at} />)}
      </div>
    </>
  );
}

function Run({ run, n }: { run: Obj; n: number }) {
  const turns: Obj[] = run.transcript ?? [];
  const calls = turns.reduce((k, t) => k + (t.calls ?? []).length, 0);
  return (
    <details className="run">
      <summary>
        <b>#{n} {run.stage}</b> · <span className="mono">{run.backend ?? run.coder}</span> · {turns.length} turns, {calls} tool calls · {usd(run.cost)}
        {" · "}{run.stopped ? <span className="badge bad">stopped: {run.stopped}</span> : "finished"}
        {run.check && <> · <span className={`badge ${run.check.ok ? "good" : "bad"}`}>{run.check.ok ? "check ok" : "check failed"}</span></>}
        <span className="muted"> {fmtTime(run.started_at)}</span>
      </summary>
      {run.prompt && <details><summary className="muted">prompt (system and user)</summary>
        <pre className="code">{run.prompt.system}</pre><pre className="code">{run.prompt.user}</pre></details>}
      {turns.map((t) => (
        <div className="run-turn" key={t.turn}>
          <div className="muted">turn {t.turn}{t.cached ? " (cached)" : ""}{t.nudged ? " (empty answer, nudged)" : ""}</div>
          {t.text && <div className="bubble note" style={{ whiteSpace: "pre-wrap" }}>{t.text}</div>}
          {(t.calls ?? []).map((c: Obj) => (
            <div className="run-call" key={c.id}>
              <span className="chip mono">{c.name}</span>{c.error && <span className="badge bad">error</span>}
              <pre className="code">{callInput(c.arguments)}</pre>
              <pre className="code">{c.output}</pre>
            </div>
          ))}
        </div>
      ))}
      {run.response && <><div className="muted">final answer</div><div className="bubble note" style={{ whiteSpace: "pre-wrap" }}>{run.response}</div></>}
      {run.check && <><div className="muted">check after the run</div><pre className="code">{run.check.text}</pre></>}
    </details>
  );
}

/** A tool call's input: JSON arguments pretty-printed, or the raw text of a freeform call (apply_patch). */
function callInput(args: string): string {
  try {
    const parsed = JSON.parse(args);
    return typeof parsed === "string" ? parsed : JSON.stringify(parsed, null, 2);
  } catch {
    return args;
  }
}
