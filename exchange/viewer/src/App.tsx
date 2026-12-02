import { useCallback, useEffect, useMemo, useState } from "react";
import { api } from "./api";
import { StateBadge, Verdict } from "./components/common";
import { CodeTab } from "./components/CodeTab";
import { LibraryPage } from "./components/LibraryPage";
import { BenchmarkPage } from "./components/BenchmarkPage";
import { AuthorPage } from "./components/AuthorPage";
import { Conversation } from "./components/Conversation";
import { Timeline, TurnDetail } from "./components/Timeline";
import { Agents, Gates, Overview, Proposals, Specs } from "./components/Views";
import { EthereumShowcase } from "./components/EthereumShowcase";
import { TerminalSessions } from "./components/TerminalSessions";
import type { Obj, Run, RunSummary, Selected } from "./types";

type Tab = "conversation" | "code" | "overview" | "timeline" | "specs" | "proposals" | "gates" | "agents";
const TABS: [Tab, string][] = [["conversation", "💬 Conversation"], ["code", "📄 Code"], ["overview", "Overview"], ["timeline", "Technical timeline"], ["specs", "Specs"], ["proposals", "Proposals & checks"],
                               ["gates", "Gates & human review"], ["agents", "Agents"]];

type View = "runs" | "library" | "author" | "benchmark";
const VIEWS: [View, string, string][] = [
  ["runs", "Runs", "Negotiations between parties"],
  ["library", "📚 Library", "Dovetail properties, proofs, primitives and request templates"],
  ["author", "✍️ Author", "Requests to the author: the conversation, the statement, the proof and every model run"],
  ["benchmark", "📊 Benchmark", "Evaluation episodes: A2A baselines vs pxc, benign and adversarial"],
];

function Nav({ view, setView }: { view: View; setView: (v: View) => void }) {
  return (
    <span className="controls">
      {VIEWS.map(([v, label]) => (
        <button type="button" key={v} className={`btn${view === v ? " on" : ""}`} onClick={() => setView(v)}>{label}</button>
      ))}
    </span>
  );
}

export function App() {
  const url = new URLSearchParams(window.location.search);  // ?run=real-counter&neg=ng_..&tab=proposals : shareable
  const [runs, setRuns] = useState<RunSummary[]>([]);
  const [runName, setRunName] = useState<string | null>(url.get("run"));
  const [run, setRun] = useState<Run | null>(null);
  const [negId, setNegId] = useState<string | null>(url.get("neg"));
  const [tab, setTab] = useState<Tab>((url.get("tab") as Tab) || "conversation");
  const [turn, setTurn] = useState<{ party: string; turn: Obj } | null>(null);
  const [query, setQuery] = useState("");
  const [error, setError] = useState<string | null>(null);
  const [view, setView] = useState<View>((VIEWS.some(([v]) => v === url.get("view")) ? url.get("view") : "runs") as View);

  const loadRuns = useCallback(() => api.runs().then(setRuns, (e) => setError(String(e))), []);
  useEffect(() => { loadRuns(); }, [loadRuns]);
  useEffect(() => {
    if (!runName && runs.length) setRunName(runs[0].name);
  }, [runs, runName]);
  const loadRun = useCallback(() => {
    if (!runName) return;
    api.run(runName).then((r) => { setRun(r); setError(null); }, (e) => setError(String(e)));
  }, [runName]);
  useEffect(() => { setRun(null); setTurn(null); loadRun(); }, [loadRun]);
  useEffect(() => {
    let active = true;
    let timer: ReturnType<typeof setTimeout>;
    if (view !== "runs") return;
    const refresh = async () => {
      try {
        const [listed, current] = await Promise.all([api.runs(), runName ? api.run(runName) : Promise.resolve(null)]);
        if (active) { setRuns(listed); if (current) setRun(current); setError(null); }
      } catch (problem) { if (active) setError(String(problem)); }
      if (active) timer = setTimeout(refresh, 2000);
    };
    timer = setTimeout(refresh, 2000);
    return () => { active = false; clearTimeout(timer); };
  }, [view, runName]);

  const negotiations: Selected[] = useMemo(
    () => (run?.exchanges ?? []).flatMap((x) => x.negotiations.map((neg) => ({ exchange_id: x.exchange_id, neg }))), [run]);
  const sel = negotiations.find((n) => n.neg.neg_id === negId) ?? negotiations[negotiations.length - 1];

  useEffect(() => {
    const p = new URLSearchParams();
    if (view !== "runs") return;
    if (runName) p.set("run", runName);
    if (sel) p.set("neg", sel.neg.neg_id);
    p.set("tab", tab);
    window.history.replaceState(null, "", `?${p}`);
  }, [runName, sel, tab, view]);

  const shown = runs.filter((r) => !query || `${r.name} ${r.scenario ?? ""} ${r.title ?? ""} ${r.state ?? ""}`.toLowerCase().includes(query.toLowerCase()));
  const groups = new Map<string, RunSummary[]>();
  for (const r of shown) {
    const g = r.name.includes("/") ? r.name.slice(0, r.name.lastIndexOf("/")) : "";
    groups.set(g, [...(groups.get(g) ?? []), r]);
  }

  if (view !== "runs") return (
    <div className="app lib">
      <div className="topbar"><div className="bar-row">
        <span className="title">Cooperation Machine</span>
        <Nav view={view} setView={setView} />
        <span className="muted">{VIEWS.find(([v]) => v === view)?.[2]}</span>
      </div></div>
      <main className="main">
        {view === "library" && <LibraryPage />}
        {view === "author" && <AuthorPage />}
        {view === "benchmark" && <BenchmarkPage onOpenRun={(r) => { setRunName(r); setNegId(null); setView("runs"); }} />}
      </main>
    </div>
  );

  return (
    <div className="app">
      <div className="topbar">
        <div className="bar-row">
          <span className="title">Cooperation Machine</span>
          <Nav view={view} setView={setView} />
          {run && <span className="badge mode">{runName}</span>}
          {sel && <><span className="badge">{sel.neg.client} → {sel.neg.provider}</span><span className="badge mode">{sel.exchange_id}</span><StateBadge state={sel.neg.state} /></>}
          {run?.evidence.scenario && <Verdict passed={run.evidence.passed} label={`scenario ${run.evidence.scenario}`} />}
          <span className="spacer" />
          <button className="btn" onClick={() => { loadRuns(); loadRun(); }}>reload</button>
        </div>
      </div>
      <aside className="sidebar">
        <input className="search" placeholder="filter runs" value={query} onChange={(e) => setQuery(e.target.value)} />
        {[...groups.entries()].map(([group, items]) => (
          <div className="side-section" key={group}>
            {group && <div className="side-title">{group}</div>}
            {items.map((r) => (
              <button key={r.name} className={`side-item${r.name === runName ? " sel" : ""}`} onClick={() => { setRunName(r.name); setNegId(null); }}>
                <span className="dot" style={{ background: r.passed === true ? "var(--good)" : r.passed === false ? "var(--critical)" : "var(--axis)" }} />
                <span>{group ? r.name.slice(group.length + 1) : r.name}</span>
                <span className="sub">{r.state ?? "—"}</span>
              </button>
            ))}
          </div>
        ))}
        {!runs.length && <div className="empty" style={{ padding: "0 12px" }}>No runs under the served directory. Create one with <code>pxc host demo</code>.</div>}
        {negotiations.length > 1 && (
          <div className="side-section">
            <div className="side-title">Negotiations in this run</div>
            {negotiations.map((n) => (
              <button key={n.neg.neg_id} className={`side-item${n === sel ? " sel" : ""}`} onClick={() => setNegId(n.neg.neg_id)}>
                <span className="mono">{n.neg.neg_id}</span><span className="sub">{n.neg.state}</span>
              </button>
            ))}
          </div>
        )}
      </aside>
      <main className="main">
        {error && <div className="err-box">{error}</div>}
        {run && runName && run.terminal_sessions && <TerminalSessions key={runName} runName={runName} sessions={run.terminal_sessions} />}
        {!run ? <div className="empty">{runName ? "Loading…" : "Pick a run."}</div> : run.kind === "ethereum" ?
          <EthereumShowcase key={runName} runName={runName!} state={run.ethereum!} /> : !sel ? <div className="empty">This run has no negotiation yet.</div> : (
          <>
            <div className="tabs">{TABS.map(([k, label]) => <button key={k} className={`tab${tab === k ? " on" : ""}`} onClick={() => { setTab(k); setTurn(null); }}>{label}</button>)}</div>
            {tab === "conversation" && <Conversation run={run} sel={sel} onTechnical={() => setTab("timeline")} />}
            {tab === "code" && <CodeTab runName={runName!} sel={sel} />}
            {tab === "overview" && <Overview run={run} sel={sel} />}
            {tab === "timeline" && <Timeline run={run} runName={runName!} sel={sel} />}
            {tab === "specs" && <Specs run={run} sel={sel} />}
            {tab === "proposals" && <Proposals run={run} sel={sel} />}
            {tab === "gates" && <Gates run={run} sel={sel} />}
            {tab === "agents" && (turn
              ? <div className="card"><h3><button className="link" onClick={() => setTurn(null)}>← agents</button> {turn.party} · {turn.turn.trigger}</h3>
                  <TurnDetail turn={{ ...turn.turn, party: turn.party }} runName={runName!} /></div>
              : <Agents run={run} onTurn={(party, t) => setTurn({ party, turn: t })} />)}
          </>
        )}
      </main>
    </div>
  );
}
