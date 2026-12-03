import { useEffect, useMemo, useState } from "react";
import { api } from "../api";
import type { Obj, Run, Selected } from "../types";
import { clock, fmtTime, Kv, Tree } from "./common";
import { CodexTranscript } from "./BenchmarkPage";

type Lane = "client" | "exchange" | "provider" | "other";
interface Item { at: string; lane: Lane; kind: "turn" | "event" | "human" | "exec" | "gate-deny"; title: string; sub: string; fail?: boolean; data: Obj; who?: string }

const LANES: [Lane, string][] = [["client", "Client agent"], ["exchange", "Exchange"], ["provider", "Provider agent"], ["other", "Human · executor"]];

/** Everything that happened to one negotiation, in time order, in one lane per actor. */
export function buildItems(run: Run, sel: Selected): Item[] {
  const { neg } = sel;
  const laneOf = (agent: string): Lane => agent === neg.client ? "client" : agent === neg.provider ? "provider" : "other";
  const items: Item[] = [];
  for (const e of neg.events) {
    const human = String(e.actor).startsWith("human:");
    const exec = e.kind.startsWith("run_");
    items.push({
      at: e.at, lane: human || exec ? "other" : "exchange", kind: human ? "human" : exec ? "exec" : "event",
      title: `${e.kind}`, who: e.actor, fail: ["declined", "expired", "run_failed"].includes(e.kind),
      sub: eventSummary(e), data: e,
    });
  }
  for (const party of run.parties) {
    const lane = laneOf(party.agent_id);
    for (const t of party.turns) {
      if (t.neg_id && t.neg_id !== neg.neg_id) continue;
      if (!t.neg_id && !(party.role === "client" ? t.trigger === "kickoff" : t.trigger === "startup")) continue;
      items.push({ at: t.started_at, lane, kind: "turn", title: `turn · ${t.trigger}`, who: `${party.agent_id} (${t.backend})`,
                   fail: !t.ok, sub: t.error ? `error: ${t.error}` : String(t.final_text ?? "").split("\n")[0], data: { ...t, party: party.agent_id } });
    }
    for (const a of party.audit) {
      if (a.neg_id !== neg.neg_id) continue;
      if (a.allowed && SESSION_ACTIONS[a.action]) {  // the agreement in use: who ran what, without the exchange
        items.push({ at: a.at, lane, kind: "event", title: SESSION_ACTIONS[a.action](a.data ?? {}), who: `${party.agent_id}'s gateway`,
                     sub: a.action === "serve_run" ? "provider inputs submitted from local files — no model turn" : a.action, data: a });
        continue;
      }
      if (a.allowed) continue;
      items.push({ at: a.at, lane, kind: "gate-deny", title: `gate refused · ${a.action}`, who: party.agent_id, fail: true,
                   sub: (Array.isArray(a.reasons) ? a.reasons : [a.reasons]).join("; "), data: a });
    }
  }
  return items.sort((x, y) => String(x.at).localeCompare(String(y.at)));
}

const SESSION_ACTIONS: Record<string, (d: Obj) => string> = {
  start_run: (d) => `start_run · run ${d.run}`,
  serve_run: (d) => `serve_run · run ${d.run}`,
  close_agreement: () => "close_agreement",
};

function eventSummary(e: Obj): string {
  const d = e.data ?? {};
  switch (e.kind) {
    case "posed": return `"${d.title}" → ${d.provider}; spec v${d.spec_version}`;
    case "proposed": return `round ${d.round} · package ${String(d.package_sha256 ?? "").slice(0, 10)}… · executor ${d.executor_id ?? "—"}`;
    case "countered": return d.spec_version ? `new spec v${d.spec_version}` : "same spec, new conditions";
    case "accepted": return `round ${d.round} · package ${String(d.package_sha256 ?? "").slice(0, 10)}…`;
    case "run_opened": return `run ${d.run} requested by ${d.requested_by}${d.runs_left == null ? "" : ` · ${d.runs_left} left`}`;
    case "run_started": case "run_completed": case "run_failed": return `run ${d.run}${d.summary ? ` · ${d.summary}` : ""}`;
    case "declined": return `${d.code ?? ""}: ${d.reason ?? ""}`;
    case "review_requested": return String(d.summary ?? "");
    case "review_decided": return `${d.decision}${d.note ? ": " + d.note : ""}`;
    case "expired": return `deadline passed in state ${d.from_state ?? d.previous_state ?? ""}`;
    case "message": return String(d.text ?? "");
    default: return d.summary ? String(d.summary) : "";
  }
}

export function Timeline({ run, runName, sel }: { run: Run; runName: string; sel: Selected }) {
  const items = useMemo(() => buildItems(run, sel), [run, sel]);
  const [picked, setPicked] = useState<number | null>(null);
  useEffect(() => setPicked(null), [sel]);
  if (!items.length) return <div className="empty">No activity.</div>;
  return (
    <div className="layout2">
      <div className="lanes">
        <div className="lane-head">time</div>
        {LANES.map(([k, label]) => <div className="lane-head" key={k}>{label}</div>)}
        {items.map((it, i) => [
          <div className="lane-time" key={`t${i}`} title={fmtTime(it.at)}>{clock(it.at)}</div>,
          ...LANES.map(([k]) => (
            <div className="lane-cell" key={`${i}${k}`}>
              {it.lane === k && (
                <div className={`ev ${it.kind}${it.fail ? " fail" : ""}${picked === i ? " sel" : ""}`} onClick={() => setPicked(i)}>
                  <div className="ev-k">{it.title}</div>
                  {it.who && <div className="muted">{it.who}</div>}
                  {it.sub && <div className="ev-s">{it.sub}</div>}
                </div>
              )}
            </div>
          )),
        ])}
      </div>
      <div className="detail">
        {picked === null ? <div className="card muted">Select an item to see its details, and for agent turns every tool call the agent made.</div>
          : <ItemDetail item={items[picked]} runName={runName} />}
      </div>
    </div>
  );
}

function ItemDetail({ item, runName }: { item: Item; runName: string }) {
  return (
    <div className="card">
      <h3>{item.title}<span className="muted">{fmtTime(item.at)}</span></h3>
      {item.kind === "turn" ? <TurnDetail turn={item.data} runName={runName} /> : <Tree value={item.data} open={2} />}
    </div>
  );
}

/** A turn error with Codex's "Reconnecting... n/N (reason)" retries folded: "reason (reconnected 10×)". */
export function foldError(error: unknown): string {
  const text = String(error ?? "");
  const parts = text.split(/;\s*/).filter(Boolean);
  const retries = parts.filter((x) => x.startsWith("Reconnecting..."));
  if (!retries.length) return text;
  const rest = [...new Set(parts.filter((x) => !x.startsWith("Reconnecting...")))];
  return `${rest.join("; ")} (model gateway: ${retries.length} reconnect attempts)`;
}

const UPSTREAM = /stream disconnected|stream closed|Reconnecting|\b429\b|Too Many Requests|\b50[234]\b|upstream/i;

export function TurnDetail({ turn, runName }: { turn: Obj; runName: string }) {
  const [lines, setLines] = useState<any[] | null>(null);
  const [error, setError] = useState<string | null>(null);
  useEffect(() => {
    setLines(null); setError(null);
    if (turn.transcript_path) api.transcript(runName, turn.transcript_path).then(setLines, (e) => setError(String(e)));
  }, [turn.transcript_path, runName]);
  const header = lines?.find((l) => l?.pxc === "turn");
  const steps = (lines ?? []).filter((l) => l && typeof l === "object" && "tool" in l);
  const other = (lines ?? []).filter((l) => !(l && typeof l === "object" && ("tool" in l || l.pxc === "turn")));
  const codex = other.some((l) => l && typeof l === "object" && typeof l.type === "string");
  const upstream = !turn.ok && UPSTREAM.test(String(turn.error ?? ""));
  return (
    <>
      {upstream && <div className="tx-retry bad" style={{ marginBottom: 8 }}>
        ↻ This turn failed in the model gateway (dropped stream or rate limit), not in the agent; the runner retried it later as a new turn.
      </div>}
      <Kv rows={[["agent", turn.party], ["backend", turn.backend], ["trigger", turn.trigger], ["result", turn.ok ? "ok" : `failed: ${foldError(turn.error)}`],
                 ["session", <span className="mono">{turn.session_id}</span>], ["finished", fmtTime(turn.finished_at)]]} />
      {turn.final_text && <><h4>Final answer</h4><pre className="prompt-part">{turn.final_text}</pre></>}
      {error && <div className="err-box">{error}</div>}
      {header?.prompt && <details className="step-call"><summary><b>Prompt given to the agent</b></summary><div className="body"><pre style={{ whiteSpace: "pre-wrap" }}>{header.prompt}</pre></div></details>}
      {steps.length > 0 && <h4>Tool calls ({steps.length})</h4>}
      {steps.map((s, i) => (
        <details className="step-call" key={i}>
          <summary><span className={`st ${s.ok === false && !s.expect_error ? "error" : "ok"}`}>{s.ok === false ? "✗" : "✓"}</span>
            <b className="mono">{s.tool}</b><span className="muted">{s.ok === false ? String(s.error ?? "").slice(0, 120) : ""}</span></summary>
          <div className="body"><div className="muted">arguments</div><Tree value={s.args} open={1} />
            <div className="muted">{s.ok === false ? "error" : "result"}</div>{s.ok === false ? <pre style={{ whiteSpace: "pre-wrap" }}>{String(s.error)}</pre> : <Tree value={s.result} open={1} />}</div>
        </details>
      ))}
      {codex && <><h4>Transcript</h4><CodexTranscript lines={other} /></>}
      {other.length > 0 && <details className="step-call"><summary>Raw transcript events ({other.length})</summary><div className="body"><Tree value={other} open={1} /></div></details>}
    </>
  );
}
