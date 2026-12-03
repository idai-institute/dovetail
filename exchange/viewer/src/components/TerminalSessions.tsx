import { useEffect, useState } from "react";
import { api } from "../api";
import type { Obj } from "../types";

/** Ordinary Codex conversations, read independently of the managed agent runner. */
export function TerminalSessions({ runName, sessions }: { runName: string; sessions: Obj[] }) {
  const [path, setPath] = useState("");
  const [data, setData] = useState<Obj | null>(null);
  const [error, setError] = useState("");
  useEffect(() => {
    let active = true;
    let timer: ReturnType<typeof setTimeout>;
    setData(null);
    setError("");
    if (!path) return;
    const refresh = async () => {
      try {
        const result = await api.terminal(runName, path);
        if (active) { setData(result); setError(""); }
      } catch (problem) { if (active) setError(String(problem)); }
      if (active) timer = setTimeout(refresh, 2000);
    };
    void refresh();
    return () => { active = false; clearTimeout(timer); };
  }, [runName, path]);
  return <section className="card">
    <h3>Live Codex sessions</h3>
    <p className="muted">Agent messages and tool calls refresh every two seconds. Protocol receipts remain the verification evidence.</p>
    <select aria-label="Codex session" value={path} onChange={(event) => setPath(event.target.value)}>
      <option value="">Select a participant session</option>
      {sessions.map((session) => <option key={session.path} value={session.path}>{session.actor} · {new Date(session.modified * 1000).toLocaleTimeString()}</option>)}
    </select>
    {!sessions.length && <p>No terminal conversation has been recorded yet.</p>}
    {error && <p className="err-box">{error}</p>}
    {data?.truncated && <p className="muted">Showing the latest bounded portion of this conversation.</p>}
    <div style={{ maxHeight: "22rem", overflowY: "auto" }}>{data?.events.map((event: Obj, index: number) => <details key={`${index}-${event.call_id ?? event.at}`}>
      <summary>{event.kind}{event.name ? ` · ${event.name}` : ""} · {event.at ?? ""}</summary>
      <pre style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere" }}>{typeof event.text === "string" ? event.text : JSON.stringify(event.text, null, 2)}</pre>
    </details>)}</div>
  </section>;
}
