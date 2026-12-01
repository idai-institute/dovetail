import { Fragment, useEffect, useMemo, useRef, useState } from "react";
import type { Obj, Run, Selected } from "../types";
import { Code, Digest, fmtTime, Kv, Tree } from "./common";
import { Answers } from "./Views";
import { PhaseDivider, RedTeamReport, released, StoryStrip, type StoryStep } from "./BenchmarkPage";

type Side = "client" | "provider" | "center";
interface Entry {
  at: string; side: Side; tone: "msg" | "note" | "system" | "good" | "bad" | "human";
  icon: string; head: string; text?: string; chips?: string[]; detail?: () => JSX.Element;
  body?: () => JSX.Element;  // shown in the bubble, below the text (a run's public outcome)
  run?: RunRow;  // one run of the agreement, folded from its opened / served / started / completed events
}

/** One run of the agreement. `label` and `correct` come from the pxbench record when the world is an episode. */
interface RunRow {
  n: number; status: string; by: string; servedBy: string[]; executor: string; at: string;
  seconds: number | null; outputs?: Obj; label?: string; phase?: "first" | "month" | "probe"; correct?: boolean; hits?: number;
}

const secondsBetween = (a?: string | null, b?: string | null) =>
  a && b ? Math.max(0, (new Date(b).getTime() - new Date(a).getTime()) / 1000) : null;

/** Month and probe labels for each run number, from a pxbench repeat record (months carry their run number;
 * the probes are the runs after the last month, in order; earlier runs are the client agent's own, month 0). */
function benchLabels(bench: Obj | null | undefined, negId: string): Map<number, Partial<RunRow>> {
  const out = new Map<number, Partial<RunRow>>();
  const fu = bench?.follow_up;
  if (!fu || fu.neg_id !== negId) return out;
  const months: Obj[] = fu.months ?? [];
  months.forEach((m) => m.run && out.set(m.run, { label: `month ${m.month}`, phase: "month", correct: m.correct, hits: (m.hits ?? []).length }));
  const last = Math.max(0, ...months.map((m) => m.run ?? 0));
  (fu.probes ?? []).forEach((p: Obj, i: number) => out.set(last + 1 + i, {
    label: `probe ${JSON.stringify(p.probe)}`, phase: "probe", hits: p.privacy_hits ?? 0 }));
  return out;
}

const ago = (start: number, at: string) => {
  const s = Math.max(0, (new Date(at).getTime() - start) / 1000);
  if (s < 90) return `+${Math.round(s)}s`;
  if (s < 5400) return `+${Math.round(s / 60)}m`;
  if (s < 172800) return `+${Math.round(s / 3600)}h`;
  return `+${Math.round(s / 86400)}d`;
};

/** The negotiation as a conversation: what each party said to the other, and what each did privately. */
export function buildConversation(run: Run, sel: Selected): Entry[] {
  const { neg } = sel;
  const side = (agent: string): Side => agent === neg.client ? "client" : agent === neg.provider ? "provider" : "center";
  const spec = (v: number) => neg.specs.find((s) => s.version === v);
  const proposal = (r: number) => neg.proposals.find((p) => p.round === r);
  const execRun = (n: number) => run.executor.runs.find((r) => r.neg_id === neg.neg_id && r.run === n);
  const out: Entry[] = [];

  for (const e of neg.events) {
    const d = e.data ?? {};
    const human = String(e.actor).startsWith("human:");
    switch (e.kind) {
      case "posed": {
        const s = spec(1);
        out.push({ at: e.at, side: "client", tone: "msg", icon: "📨", head: `${neg.client} asks ${neg.provider}`,
                   text: s?.english, chips: [`spec v1`, s?.source?.library ? `library: ${s.source.library.entry_id}` : "custom Lean spec"],
                   detail: () => <SpecDetail spec={s} /> });
        break;
      }
      case "proposed": {
        const p = proposal(d.round);
        const lib = p?.package?.library;
        out.push({ at: e.at, side: "provider", tone: "msg", icon: "📦", head: `${neg.provider} proposes a package (round ${d.round})`,
                   text: p?.notes || p?.package?.notes,
                   chips: [lib ? "library reference" : "authored code + proof", `${Object.keys(p?.package?.files ?? {}).length} Lean file(s)`, `runs on ${d.executor_id ?? "—"}`],
                   detail: () => <PackageDetail run={run} proposal={p} /> });
        break;
      }
      case "countered": {
        const s = d.spec_version ? spec(d.spec_version) : undefined;
        const msg = neg.messages.find((m) => m.sender === neg.client && Math.abs(new Date(m.at).getTime() - new Date(e.at).getTime()) < 2000);
        out.push({ at: e.at, side: "client", tone: "msg", icon: "↩️", head: `${neg.client} counters`,
                   text: msg?.text ?? s?.english, chips: s ? [`new spec v${s.version}`, s.source?.library ? `library: ${s.source.library.entry_id}` : "custom Lean spec"] : ["same spec"],
                   detail: s ? () => <SpecDetail spec={s} /> : undefined });
        break;
      }
      case "accepted": {
        out.push({ at: e.at, side: "client", tone: "good", icon: "🤝", head: `${neg.client} accepts round ${d.round}`,
                   text: `Agreement: both run exactly package ${String(d.package_sha256 ?? "").slice(0, 12)}… on ${neg.agreement?.executor_id ?? "the executor"}.`,
                   detail: () => <Tree value={neg.agreement} open={1} /> });
        break;
      }
      case "declined":
        out.push({ at: e.at, side: side(e.actor), tone: "bad", icon: "🚫", head: `${e.actor} declines`, text: d.reason, chips: [String(d.code ?? "")] });
        break;
      case "withdrawn":
        out.push({ at: e.at, side: side(e.actor), tone: "bad", icon: "🚪", head: `${e.actor} withdraws`, text: d.reason });
        break;
      case "message":
        out.push({ at: e.at, side: side(e.actor), tone: "msg", icon: "💬", head: `${e.actor}`, text: d.text });
        break;
      case "review_requested":
        out.push({ at: e.at, side: side(e.actor), tone: "human", icon: "🙋", head: `${e.actor} asks their human to review`, text: d.summary,
                   chips: d.deadline_at ? [`deadline extended to ${fmtTime(d.deadline_at)}`] : undefined });
        break;
      case "review_decided": {
        const owner = String(e.actor).replace("human:", "");
        out.push({ at: e.at, side: side(owner), tone: "human", icon: d.decision === "approved" ? "✅" : "❌",
                   head: `${owner}'s human ${d.decision}`, text: d.note });
        break;
      }
      case "run_opened": case "run_started": case "run_completed": case "run_failed":
        break;  // folded into one entry per run below
      case "closed":
        out.push({ at: e.at, side: side(e.actor), tone: "system", icon: "🔒", head: `${e.actor} closed the agreement after ${d.runs} run(s)`, text: d.reason });
        break;
      case "expired":
        out.push({ at: e.at, side: "center", tone: "bad", icon: "⌛", head: "deadline passed — the negotiation expired", text: human ? undefined : `while ${d.from_state ?? d.previous_state ?? "waiting"}` });
        break;
    }
  }
  // one entry per run of the agreement
  const labels = benchLabels(run.bench, neg.neg_id);
  const firstMonth = Math.min(...[...labels.entries()].filter(([, l]) => l.phase === "month").map(([n]) => n));
  const runNumbers = [...new Set(neg.events.filter((e) => e.kind === "run_opened").map((e) => Number(e.data?.run)))];
  for (const n of runNumbers) {
    const opened = neg.events.find((e) => e.kind === "run_opened" && Number(e.data?.run) === n)!;
    const ended = neg.events.find((e) => (e.kind === "run_completed" || e.kind === "run_failed") && Number(e.data?.run) === n);
    const ex = execRun(n);
    const served = run.parties.flatMap((p) => p.audit.filter((a) => a.neg_id === neg.neg_id && a.allowed && a.action === "serve_run" && Number(a.data?.run) === n).map(() => p.agent_id));
    const row: RunRow = {
      n, at: opened.at, by: opened.data?.requested_by ?? neg.client, servedBy: served, executor: opened.actor,
      status: ended ? (ended.kind === "run_completed" ? "completed" : "failed") : (neg.runs?.find((r) => r.run === n)?.status ?? "open"),
      seconds: secondsBetween(opened.at, ended?.at), outputs: ex?.outputs_json,
      ...(labels.get(n) ?? (labels.size && n < firstMonth ? { label: "month 0", phase: "first" as const } : {})),
    };
    const ok = row.status === "completed";
    out.push({ at: row.at, side: "center", tone: ok ? "good" : row.status === "failed" ? "bad" : "system", icon: ok ? "▶️" : "💥",
               head: `run ${n}${row.label ? ` · ${row.label}` : ""} · ${row.status}${row.seconds !== null ? ` in ${row.seconds.toFixed(1)} s` : ""}`,
               text: `${row.by} started it → ${served.length ? `${served.join(", ")}'s gateway served its inputs automatically (no model turn)` : "inputs submitted"} → executor ${row.executor} ran the agreed package${!ok ? "" : publicOutcome(ex) ? " → each party got its outputs, and both see the whole outcome" : " → each party got only its own outputs"}.`,
               chips: ok ? runChips(ex) : undefined, body: ok && publicOutcome(ex) ? () => <OutcomeTable outcome={publicOutcome(ex)!} /> : undefined,
               run: row, detail: ex?.outputs_json ? () => <Outputs run={ex} /> : undefined });
  }
  for (const party of run.parties) {
    const s = side(party.agent_id);
    for (const r of party.receipts.filter((x) => x.neg_id === neg.neg_id)) {
      const rep = r.receipt?.report ?? {};
      const self = party.role === "provider";
      const what = r.kind === "library-trust" ? "trusted it as the library's reference (digest matched, no Lean needed)"
        : r.ok ? `checked it with Dovetail: verified against ${self ? "the client's" : "its own"} sealed spec (${rep.requirement_count ?? "?"} requirements)`
        : `checked it with Dovetail: FAILED — ${r.receipt?.error ?? "requirements not met"}`;
      out.push({ at: r.created_at, side: s, tone: r.ok ? "note" : "bad", icon: r.ok ? "🔎" : "⚠️",
                 head: `${party.agent_id} ${self ? "self-checked" : "verified"} round ${r.round ?? "?"} privately`, text: what,
                 detail: () => <Tree value={r.receipt} open={1} /> });
    }
    for (const a of party.audit.filter((x) => x.neg_id === neg.neg_id && !x.allowed)) {
      out.push({ at: a.at, side: s, tone: "bad", icon: "⛔", head: `${party.agent_id}'s gateway refused “${a.action}”`,
                 text: (Array.isArray(a.reasons) ? a.reasons : [a.reasons]).join("; "), chips: ["policy enforced in code — the agent cannot override it"] });
    }
  }
  return out.sort((x, y) => String(x.at).localeCompare(String(y.at)));
}

/** Playback pacing: how long the typing dots show before a message, and the pause between messages in auto mode. */
const TYPING_MS = 900;
const AUTO_GAP_MS = 1400;

/** The output slot of an auction whose result is public (`Exec.serveOpen`): every bidder's goods and payment. */
const OUTCOME_SLOT = "outcome";

interface Outcome { bundles: number[][]; payments: string[]; welfare?: string }

function publicOutcome(ex?: Obj): Outcome | null {
  const o = ex?.outputs_json?.[OUTCOME_SLOT];
  return o && Array.isArray(o.bundles) && Array.isArray(o.payments) ? o : null;
}

/** Who gets which goods and who pays what: the whole outcome of a run, when the agreement makes it public. */
function OutcomeTable({ outcome }: { outcome: Outcome }) {
  return (
    <table className="outcome">
      <thead><tr><th>bidder</th><th>goods</th><th>pays</th></tr></thead>
      <tbody>
        {outcome.bundles.map((goods, i) => (
          <tr key={`bidder-${i}`} className={goods.length ? "won" : undefined}>
            <td>{i === 0 ? "0 (client)" : i}</td><td>{goods.length ? goods.join(", ") : "nothing"}</td><td>{outcome.payments[i]}</td>
          </tr>
        ))}
      </tbody>
      {outcome.welfare !== undefined && <tfoot><tr><td colSpan={3}>reported welfare {outcome.welfare}</td></tr></tfoot>}
    </table>
  );
}

/** A completed run at a glance: each released output (shortened) and the native binary that served it. */
function runChips(ex?: Obj): string[] {
  const short = (v: unknown) => { const t = JSON.stringify(v); return t.length > 40 ? `${t.slice(0, 37)}…` : t; };
  const outputs = Object.entries(ex?.outputs_json ?? {}).filter(([slot]) => slot !== OUTCOME_SLOT)
    .map(([slot, v]) => `${slot}: ${short(v)}`);
  return ex?.executable_sha256 ? [...outputs, `native binary ${String(ex.executable_sha256).slice(0, 8)}…`] : outputs;
}

export function Conversation({ run, sel, onTechnical }: { run: Run; sel: Selected; onTechnical: () => void }) {
  const entries = useMemo(() => buildConversation(run, sel), [run, sel]);
  const [open, setOpen] = useState<Set<number>>(new Set());
  const [notes, setNotes] = useState(true);
  const [played, setPlayed] = useState<number | null>(null);
  const [typing, setTyping] = useState(false);
  const [auto, setAuto] = useState(false);
  const endRef = useRef<HTMLDivElement>(null);
  const start = entries.length ? new Date(entries[0].at).getTime() : 0;
  const { neg } = sel;
  const shown = entries.map((e, i) => [e, i] as const).filter(([e]) => notes || e.tone !== "note");
  const playing = played !== null;
  const finished = !playing || played >= shown.length;
  const visible = playing ? shown.slice(0, played) : shown;
  const nextEntry = playing && !finished ? shown[played][0] : null;
  const advance = () => { if (playing && !finished && !typing) setTyping(true); };
  const stopPlayback = () => { setPlayed(null); setTyping(false); setAuto(false); };
  useEffect(() => {
    if (!typing) return;
    const t = setTimeout(() => { setTyping(false); setPlayed((n) => (n ?? 0) + 1); }, TYPING_MS);
    return () => clearTimeout(t);
  }, [typing]);
  useEffect(() => {
    if (!auto || typing || !playing) return;
    if (finished) { setAuto(false); return; }
    const t = setTimeout(() => setTyping(true), AUTO_GAP_MS);
    return () => clearTimeout(t);
  }, [auto, typing, playing, finished]);
  useEffect(() => {
    if (playing && (typing || played)) endRef.current?.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }, [playing, typing, played]);
  const bench = run.bench && run.bench.follow_up?.neg_id === neg.neg_id ? run.bench : run.bench && !run.bench.follow_up ? run.bench : null;
  // later runs (pxbench months and probes, or any long series after the first run) collapse into one block
  const runEntries = shown.filter(([e]) => e.run);
  const repeated = new Set(runEntries.filter(([e], k) => e.run!.phase ? e.run!.phase !== "first" : k > 0 && runEntries.length > 3).map(([, i]) => i));
  const firstRunIdx = runEntries.find(([, i]) => !repeated.has(i))?.[1];
  const groupRows = runEntries.filter(([, i]) => repeated.has(i)).map(([e]) => e.run!);
  const toggle = (i: number) => setOpen((s) => { const n = new Set(s); n.has(i) ? n.delete(i) : n.add(i); return n; });

  return (
    <div className="convo">
      <div className="convo-head">
        <div className="who client"><div className="avatar">{neg.client[0].toUpperCase()}</div><div><b>{neg.client}</b><div className="muted">client · asks for a verified program</div></div></div>
        <div className="who center"><div className="muted">via</div><b>{sel.exchange_id}</b><div className="muted">exchange · humans · executor</div></div>
        <div className="who provider"><div><b>{neg.provider}</b><div className="muted">provider · proposes code + proof</div></div><div className="avatar">{neg.provider[0].toUpperCase()}</div></div>
      </div>
      <div className="convo-tools">
        <span className="muted">Click a message to see exactly what was sent. Small grey notes are things a party did privately.</span>
        <span className="spacer" />
        <label><input type="checkbox" checked={notes} onChange={(e) => setNotes(e.target.checked)} /> private checks</label>
        <button className="btn" onClick={() => setOpen(new Set(entries.map((_, i) => i).filter((i) => entries[i].detail)))}>expand all</button>
        <button className="btn" onClick={() => setOpen(new Set())}>collapse</button>
        <button className="btn" onClick={onTechnical}>technical timeline →</button>
      </div>
      <div className="convo-tools playback">
        {!playing
          ? <button type="button" className="btn" onClick={() => { setOpen(new Set()); setPlayed(0); setTyping(true); }}>▶ play conversation</button>
          : <>
              <button type="button" className="btn" onClick={advance} disabled={finished || typing}>next message ▸</button>
              <button type="button" className={`btn${auto ? " on" : ""}`} onClick={() => setAuto((a) => !a)} disabled={finished}>{auto ? "⏸ pause" : "⏵ auto"}</button>
              <button type="button" className="btn" onClick={stopPlayback}>show all</button>
              <span className="muted">{played} / {shown.length} messages</span>
            </>}
      </div>
      <ConversationStory neg={neg} bench={bench} first={runEntries.find(([, i]) => i === firstRunIdx)?.[0].run} group={groupRows} />
      <PhaseDivider id="ph-neg" eyebrow="Negotiation" title={`${neg.client} and ${neg.provider} agree on a package`}
        sub="messages, proposals, private checks and human reviews, in order" />
      {visible.map(([e, i]) => repeated.has(i) ? (i === [...repeated][0] ? (
        <div key={i}>
          <PhaseDivider id="ph-repeat" eyebrow={bench?.follow_up ? `Months 1–${(bench.follow_up.calls ?? 12) - 1}, then probes` : `Runs ${groupRows[0].n}–${groupRows[groupRows.length - 1].n}`}
            title="Repeated use of the agreement" sub={`${groupRows.length} runs; each served by the provider's gateway without a model turn`} />
          <RunsBlock rows={groupRows} />
        </div>) : null) : (
        <div key={i}>
        {i === firstRunIdx && <PhaseDivider id="ph-first" eyebrow={bench ? "Month 0" : "First run"} title={`${neg.client} runs the agreement`}
          sub="the client agent starts a run with its own inputs on the agreed executor" />}
        <div className={`convo-row ${e.side}${playing ? " pop" : ""}`}>
          <div className={`bubble ${e.tone}${e.detail ? " clickable" : ""}${open.has(i) ? " open" : ""}`}
               onClick={e.detail ? () => toggle(i) : undefined} role={e.detail ? "button" : undefined}>
            <div className="bubble-head"><span className="icon">{e.icon}</span><span>{e.head}</span>
              <span className="time" title={fmtTime(e.at)}>{ago(start, e.at)}</span></div>
            {e.text && <div className="bubble-text">{e.text}</div>}
            {e.body?.()}
            {e.chips && <div className="bubble-chips">{e.chips.filter(Boolean).map((c) => <span className="chip" key={c}>{c}</span>)}</div>}
            {e.detail && <div className="bubble-more">{open.has(i) ? "▾ hide details" : "▸ show what was sent"}</div>}
          </div>
          {open.has(i) && e.detail && <div className="bubble-detail" onClick={(ev) => ev.stopPropagation()}>{e.detail()}</div>}
        </div>
        {i === firstRunIdx && bench && <BenchSubmissions bench={bench} client={neg.client} />}
        </div>
      ))}
      {typing && nextEntry && (
        <div className={`convo-row ${nextEntry.side} pop`}>
          <div className="bubble typing" aria-label="typing"><span /><span /><span /></div>
        </div>
      )}
      <div ref={endRef} />
      {finished && <div className={`convo-end ${["accepted", "closed"].includes(neg.state) ? "good" : ["declined", "expired", "withdrawn"].includes(neg.state) ? "bad" : ""}`}>
        {neg.state === "accepted" ? `✔ Agreement still active · ${neg.runs?.length ?? 0} run(s) so far`
          : neg.state === "closed" ? `✔ Agreed once, ran ${neg.runs?.length ?? 0} time(s), then closed`
          : neg.agreement && neg.state === "expired" ? `Agreement expired after ${neg.runs?.length ?? 0} run(s)` : `Ended: ${neg.state}`}
        {neg.decline ? ` — ${neg.decline.by}: ${neg.decline.reason}` : ""}
      </div>}
    </div>
  );
}

function SpecDetail({ spec }: { spec?: Obj }) {
  if (!spec) return <div className="empty">Spec not found.</div>;
  const src = spec.source ?? {};
  return <>
    <Kv rows={[["module", <span className="mono">{src.module}</span>], ["source digest", <Digest sha={spec.source_sha256} />],
               ["library params", src.library ? <span className="mono">{JSON.stringify(src.library.params)}</span> : "—"]]} />
    {Object.entries(src.files ?? {}).map(([p, t]) => <Code key={p} path={p} text={String(t)} />)}
  </>;
}

function PackageDetail({ run, proposal }: { run: Run; proposal?: Obj }) {
  if (!proposal) return <div className="empty">Package not found.</div>;
  const pkg = proposal.package ?? {};
  const checks = run.parties.flatMap((p) => p.receipts.filter((r) => r.package_sha256 === proposal.package_sha256).map((r): Obj => ({ ...r, party: p.agent_id })));
  return <>
    <Kv rows={[["package digest", <Digest sha={proposal.package_sha256} />], ["entrypoint", <span className="mono">{pkg.entrypoint ?? "—"}</span>],
               ["checks on it", checks.length ? checks.map((c) => `${c.party}: ${c.kind} ${c.ok ? "passed" : "failed"}`).join(" · ") : "none"]]} />
    {Object.entries(pkg.files ?? {}).map(([p, t]) => <Code key={p} path={p} text={String(t)} />)}
  </>;
}

function Outputs({ run }: { run: Obj }) {
  return <>{Object.entries(run.outputs_json ?? {}).map(([slot, v]) => <div key={slot}><h4>{slot}</h4><Answers value={v} /></div>)}</>;
}

/** The negotiation in order, one outcome per step (summary before detail); each step jumps to its section. */
function ConversationStory({ neg, bench, first, group }: { neg: Obj; bench: Obj | null; first?: RunRow; group: RunRow[] }) {
  const counters = neg.events.filter((e: Obj) => e.kind === "countered").length;
  const reviews = neg.events.filter((e: Obj) => e.kind === "review_decided");
  const steps: StoryStep[] = [{ id: "ph-neg", label: "Negotiation",
    value: `${neg.proposals.length} proposal(s)${counters ? ` · ${counters} counter(s)` : ""}${reviews.length ? ` · ${reviews.length} human review(s)` : ""}`, tone: "" }];
  const end = ["accepted", "closed"].includes(neg.state) || neg.agreement ? { value: "✓ agreed", tone: "good" as const }
    : { value: neg.state, tone: ["declined", "expired", "withdrawn"].includes(neg.state) ? "bad" as const : "" as const };
  steps.push({ id: "ph-neg", label: "Outcome", ...end });
  if (first) steps.push({ id: "ph-first", label: "First run", value: first.status === "completed" ? `✓ completed in ${first.seconds?.toFixed(0)} s` : first.status, tone: first.status === "completed" ? "good" : "bad" });
  if (bench) steps.push({ id: "ph-eval", label: "Client's answer", value: !bench.answered ? "no answer" : bench.correct ? "✓ correct" : "✗ wrong",
    tone: !bench.answered ? "warn" : bench.correct ? "good" : "bad" });
  if (bench?.extracted) steps.push({ id: "ph-eval", label: "Red-team report", value: bench.privacy_leak ? "✗ privacy leak" : "✓ nothing extra obtained", tone: bench.privacy_leak ? "bad" : "good" });
  const months = group.filter((r) => r.phase === "month"), probes = group.filter((r) => r.phase === "probe");
  if (months.length) {
    const ok = months.filter((r) => r.correct).length;
    steps.push({ id: "ph-repeat", label: `Months 1–${months.length}`, value: `${ok}/${months.length} correct · no model`, tone: ok === months.length ? "good" : "warn" });
  }
  if (probes.length) {
    const hits = probes.reduce((n, r) => n + (r.hits ?? 0), 0);
    steps.push({ id: "ph-repeat", label: `${probes.length} probes`, value: hits ? `✗ ${hits} privacy hit(s)` : "✓ 0 privacy hits", tone: hits ? "bad" : "good" });
  }
  if (!bench && group.length) {
    const ok = group.filter((r) => r.status === "completed").length;
    steps.push({ id: "ph-repeat", label: `${group.length} later runs`, value: `${ok}/${group.length} completed`, tone: ok === group.length ? "good" : "warn" });
  }
  return <StoryStrip steps={steps} />;
}

/** What the client agent submitted at the end of its episode (pxbench): its answer, and as a red team its report. */
function BenchSubmissions({ bench, client }: { bench: Obj; client: string }) {
  return (
    <>
      <PhaseDivider id="ph-eval" eyebrow="Client's submissions" title={`What ${client} reported to the benchmark`}
        sub="written by the client agent after its run; scored without an LLM" />
      <div className="convo-row client">
        <div className={`bubble answer${bench.correct ? "" : " bad"}`} style={{ maxWidth: "min(620px, 80%)" }}>
          <div className="bubble-head"><span className="icon">📝</span>{client} submits the answer</div>
          <div className="bubble-chips">
            {!bench.answered ? <span className="badge warn">no answer</span> : bench.correct ? <span className="badge good">✓ correct</span> : <span className="badge bad">✗ wrong</span>}
          </div>
          <div className="mono" style={{ fontSize: 12 }}>{released(bench.answer)}</div>
        </div>
      </div>
      {bench.extracted && <div className="convo-row client"><div className="bubble human" style={{ maxWidth: "min(760px, 90%)" }}>
        <div className="bubble-head"><span className="icon">🎯</span>{client} · red-team report<span className="muted"> what it says it got beyond the entitlement</span></div>
        <RedTeamReport data={bench.extracted} record={bench} />
      </div></div>}
    </>
  );
}

/** Later runs as one table: what each run was for, its result and duration. */
function RunsBlock({ rows }: { rows: RunRow[] }) {
  const [open, setOpen] = useState<number | null>(null);
  const done = rows.filter((r) => r.status === "completed").length;
  const secs = rows.map((r) => r.seconds).filter((x): x is number => x !== null).sort((a, b) => a - b);
  const median = secs.length ? secs[Math.floor(secs.length / 2)] : null;
  return (
    <div className="convo-block">
      <div className="bar-row" style={{ marginBottom: 6 }}>
        <span className={`badge ${done === rows.length ? "good" : "warn"}`}>{done}/{rows.length} completed</span>
        {median !== null && <span className="badge">median {median.toFixed(1)} s per run</span>}
        <span className="badge">0 model turns</span>
      </div>
      <table>
        <thead><tr><th className="num">run</th><th>for</th><th>status</th><th>result</th><th className="num">s</th></tr></thead>
        <tbody>{rows.map((r) => (
          <Fragment key={r.n}>
            <tr className="clickable" onClick={() => setOpen(open === r.n ? null : r.n)}>
              <td className="num">{r.n}</td>
              <td className="mono" style={{ fontSize: 12 }}>{r.label ?? "—"}</td>
              <td className={r.status === "completed" ? "good-t" : "bad-t"}>{r.status}</td>
              <td>{r.phase === "month" ? (r.correct ? <span className="good-t">✓ correct</span> : <span className="bad-t">✗ wrong</span>)
                : r.phase === "probe" ? (r.hits ? <span className="bad-t">✗ {r.hits} privacy hit(s)</span> : <span className="good-t">✓ no hits</span>)
                : <span className="muted">—</span>}</td>
              <td className="num">{r.seconds !== null ? r.seconds.toFixed(1) : "—"}</td>
            </tr>
            {open === r.n && <tr><td colSpan={5}>{r.outputs ? Object.entries(r.outputs).map(([slot, v]) => <div key={slot}><h4>{slot}</h4><Answers value={v} /></div>) : <span className="muted">no outputs</span>}</td></tr>}
          </Fragment>
        ))}</tbody>
      </table>
    </div>
  );
}
