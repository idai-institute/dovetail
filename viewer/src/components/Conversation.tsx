import { useMemo, useState } from "react";
import type { Obj, Run, Selected } from "../types";
import { Code, Digest, fmtTime, Kv, Tree } from "./common";
import { Answers } from "./Views";

type Side = "client" | "provider" | "center";
interface Entry {
  at: string; side: Side; tone: "msg" | "note" | "system" | "good" | "bad" | "human";
  icon: string; head: string; text?: string; chips?: string[]; detail?: () => JSX.Element;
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
      case "run_opened":
        out.push({ at: e.at, side: "client", tone: "system", icon: "▶️",
                   head: `${d.requested_by} starts run ${d.run} of the agreement (start_run, opened by executor ${e.actor})`,
                   text: d.runs_left == null ? undefined : `${d.runs_left} run(s) left`});
        break;
      case "run_started":
        out.push({ at: e.at, side: "center", tone: "system", icon: "⚙️", head: `executor ${e.actor} runs the agreed package (run ${d.run})` });
        break;
      case "run_completed": {
        const r = execRun(d.run);
        out.push({ at: e.at, side: "center", tone: "good", icon: "🏁", head: `run ${d.run} completed — each party got only its own outputs`,
                   detail: r?.outputs_json ? () => <Outputs run={r} /> : undefined });
        break;
      }
      case "run_failed":
        out.push({ at: e.at, side: "center", tone: "bad", icon: "💥", head: `run ${d.run} failed`, text: d.summary });
        break;
      case "closed":
        out.push({ at: e.at, side: side(e.actor), tone: "system", icon: "🔒", head: `${e.actor} closed the agreement after ${d.runs} run(s)`, text: d.reason });
        break;
      case "expired":
        out.push({ at: e.at, side: "center", tone: "bad", icon: "⌛", head: "deadline passed — the negotiation expired", text: human ? undefined : `while ${d.from_state ?? d.previous_state ?? "waiting"}` });
        break;
    }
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
    for (const a of party.audit.filter((x) => x.neg_id === neg.neg_id && x.allowed && x.action === "serve_run")) {
      out.push({ at: a.at, side: s, tone: "note", icon: "🤖", head: `${party.agent_id}'s gateway served run ${a.data?.run} automatically`,
                 text: `submitted ${(a.data?.submitted ?? []).join(", ")} from its private files — no model turn, policy serve_runs = auto` });
    }
    for (const a of party.audit.filter((x) => x.neg_id === neg.neg_id && !x.allowed)) {
      out.push({ at: a.at, side: s, tone: "bad", icon: "⛔", head: `${party.agent_id}'s gateway refused “${a.action}”`,
                 text: (Array.isArray(a.reasons) ? a.reasons : [a.reasons]).join("; "), chips: ["policy enforced in code — the agent cannot override it"] });
    }
  }
  return out.sort((x, y) => String(x.at).localeCompare(String(y.at)));
}

export function Conversation({ run, sel, onTechnical }: { run: Run; sel: Selected; onTechnical: () => void }) {
  const entries = useMemo(() => buildConversation(run, sel), [run, sel]);
  const [open, setOpen] = useState<Set<number>>(new Set());
  const [notes, setNotes] = useState(true);
  const start = entries.length ? new Date(entries[0].at).getTime() : 0;
  const { neg } = sel;
  const shown = entries.map((e, i) => [e, i] as const).filter(([e]) => notes || e.tone !== "note");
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
      {shown.map(([e, i]) => (
        <div key={i} className={`convo-row ${e.side}`}>
          <div className={`bubble ${e.tone}${e.detail ? " clickable" : ""}${open.has(i) ? " open" : ""}`}
               onClick={e.detail ? () => toggle(i) : undefined} role={e.detail ? "button" : undefined}>
            <div className="bubble-head"><span className="icon">{e.icon}</span><span>{e.head}</span>
              <span className="time" title={fmtTime(e.at)}>{ago(start, e.at)}</span></div>
            {e.text && <div className="bubble-text">{e.text}</div>}
            {e.chips && <div className="bubble-chips">{e.chips.filter(Boolean).map((c) => <span className="chip" key={c}>{c}</span>)}</div>}
            {e.detail && <div className="bubble-more">{open.has(i) ? "▾ hide details" : "▸ show what was sent"}</div>}
          </div>
          {open.has(i) && e.detail && <div className="bubble-detail" onClick={(ev) => ev.stopPropagation()}>{e.detail()}</div>}
        </div>
      ))}
      <div className={`convo-end ${["accepted", "closed"].includes(neg.state) ? "good" : ["declined", "expired", "withdrawn"].includes(neg.state) ? "bad" : ""}`}>
        {neg.state === "accepted" ? `✔ Agreement active · ${neg.runs?.length ?? 0} run(s) so far`
          : neg.state === "closed" ? `✔ Agreed once, ran ${neg.runs?.length ?? 0} time(s), then closed`
          : neg.agreement && neg.state === "expired" ? `Agreement expired after ${neg.runs?.length ?? 0} run(s)` : `Ended: ${neg.state}`}
        {neg.decline ? ` — ${neg.decline.by}: ${neg.decline.reason}` : ""}
      </div>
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
