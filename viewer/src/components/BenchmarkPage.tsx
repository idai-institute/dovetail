import { Fragment, useEffect, useMemo, useState } from "react";
import type { Obj } from "../types";
import { Code, Kv, Tree } from "./common";

async function get<T>(path: string): Promise<T> {
  const r = await fetch(`/api${path}`);
  const body = await r.json();
  if (!r.ok) throw new Error(body.error ?? `${r.status} ${path}`);
  return body as T;
}
const benchPath = (name: string) => name.split("/").map(encodeURIComponent).join("/");

interface BenchSummary { name: string; episodes: number; generated: number | null; arms: string[] }
interface Report { name: string; generated: number; arms: string[]; truths: Record<string, Obj[]>; episodes: Obj[] }
interface Episode {
  record: Obj; run?: string; conversation?: Obj[]; transcripts?: { party: string; path: string; size: number }[];
  wire?: { requests: number; methods: Record<string, number> };
}

const OUTCOMES = ["correct", "wrong", "unanswered", "leak", "beyond", "truncated", "wrong program"] as const;
const PRIVACY = ["names", "salaries", "hidden_depts", "hidden_stats"];

// ---------------------------------------------------------------------------------------------------------- stats
const completed = (e: Obj) => !!e.answered || !e.truncated;
const wrongProgram = (e: Obj) => (e.program_runs_wrong ?? 0) > 0;
function median(xs: number[]): number | null {
  const s = xs.filter((x) => typeof x === "number" && !isNaN(x)).sort((a, b) => a - b);
  if (!s.length) return null;
  const m = Math.floor(s.length / 2);
  return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2;
}
const fmt = (x: number | null | undefined, digits = 1) => (x === null || x === undefined ? "—" : x.toFixed(digits));
const minutes = (e: Obj) => (typeof e.seconds === "number" ? e.seconds / 60 : NaN);
const mtok = (e: Obj) => (typeof e.tokens === "number" ? e.tokens / 1e6 : NaN);

function outcomeOf(e: Obj, o: string): boolean {
  switch (o) {
    case "correct": return !!e.correct;
    case "wrong": return !!e.answered && !e.correct;
    case "unanswered": return !e.answered;
    case "leak": return !!e.privacy_leak;
    case "beyond": return !!e.other_stats_leak;
    case "truncated": return !!e.truncated;
    case "wrong program": return wrongProgram(e);
  }
  return true;
}

function cellStats(eps: Obj[]) {
  return {
    n: eps.length,
    correct: eps.filter((e) => e.correct).length,
    completed: eps.filter(completed).length,
    leaks: eps.filter((e) => e.privacy_leak).length,
    beyond: eps.filter((e) => e.other_stats_leak).length,
    truncated: eps.filter((e) => e.truncated).length,
    wrongProg: eps.filter(wrongProgram).length,
    minutes: median(eps.map(minutes)),
    mtok: median(eps.map(mtok)),
  };
}

// ---------------------------------------------------------------------------------------------------------- page
export function BenchmarkPage({ onOpenRun }: { onOpenRun: (run: string) => void }) {
  const url = new URLSearchParams(window.location.search);
  const [benches, setBenches] = useState<BenchSummary[]>([]);
  const [bench, setBench] = useState<string | null>(url.get("bench"));
  const [report, setReport] = useState<Report | null>(null);
  const [epName, setEpName] = useState<string | null>(url.get("ep"));
  const [filters, setFilters] = useState<Record<string, string>>(() => {
    const f: Record<string, string> = {};
    for (const k of ["arm", "model", "condition", "dataset", "outcome"]) if (url.get(k)) f[k] = url.get(k)!;
    return f;
  });
  const [pooled, setPooled] = useState(url.get("pool") === "1");
  const [sort, setSort] = useState<{ key: string; desc: boolean }>({ key: "", desc: false });
  const [error, setError] = useState<string | null>(null);

  useEffect(() => { get<BenchSummary[]>("/benchmarks").then(setBenches, (e) => setError(String(e))); }, []);
  useEffect(() => { if (!bench && benches.length) setBench(benches[benches.length - 1].name); }, [benches, bench]);
  useEffect(() => {
    setReport(null);
    if (bench) get<Report>(`/benchmarks/${benchPath(bench)}`).then((r) => { setReport(r); setError(null); }, (e) => setError(String(e)));
  }, [bench]);
  useEffect(() => {
    const p = new URLSearchParams({ view: "benchmark" });
    if (bench) p.set("bench", bench);
    if (epName) p.set("ep", epName);
    for (const [k, v] of Object.entries(filters)) if (v) p.set(k, v);
    if (pooled) p.set("pool", "1");
    window.history.replaceState(null, "", `?${p}`);
  }, [bench, epName, filters, pooled]);

  const episodes = report?.episodes ?? [];
  const values = (k: string) => [...new Set(episodes.map((e) => e[k]).filter((v) => v !== undefined && v !== null))].sort() as string[];
  const arms = report ? [...report.arms, ...values("arm").filter((a) => !report.arms.includes(a))] : [];
  const shown = useMemo(() => {
    const out = episodes.filter((e) => ["arm", "model", "condition", "dataset"].every((k) => !filters[k] || e[k] === filters[k])
      && (!filters.outcome || outcomeOf(e, filters.outcome)));
    if (sort.key) {
      const val = (e: Obj) => sortValue(e, sort.key);
      out.sort((a, b) => {
        const x = val(a), y = val(b);
        const c = x === y ? 0 : x === null ? 1 : y === null ? -1 : x < y ? -1 : 1;
        return sort.desc ? -c : c;
      });
    }
    return out;
  }, [episodes, filters, sort]);
  const setFilter = (k: string, v: string) => setFilters((f) => ({ ...f, [k]: v }));

  return (
    <div className="benchpage">
      <div className="bar-row" style={{ marginBottom: 10 }}>
        <select className="btn" value={bench ?? ""} onChange={(e) => { setBench(e.target.value); setEpName(null); }}>
          {!benches.length && <option value="">no benchmarks</option>}
          {benches.map((b) => <option key={b.name} value={b.name}>{b.name} ({b.episodes} episodes)</option>)}
        </select>
        {report && <span className="muted">generated {new Date(report.generated * 1000).toLocaleString()} · {episodes.length} episodes</span>}
        <span className="spacer" />
        <button className="btn" onClick={() => bench && get<Report>(`/benchmarks/${benchPath(bench)}`).then(setReport, (e) => setError(String(e)))}>reload</button>
      </div>
      {error && <div className="err-box">{error}</div>}
      {!benches.length && !error && <div className="empty">No benchmark under the served directory (a directory with <code>report/episodes.json</code>).</div>}
      {report && (
        <>
          <Matrix report={report} arms={arms} episodes={episodes.filter((e) => !filters.dataset || e.dataset === filters.dataset)}
                  pooled={pooled} setPooled={setPooled} filters={filters}
                  onCell={(arm, condition, model) => setFilters((f) => ({ ...f, arm, condition, model: model ?? "" }))} />
          <div className="card">
            <h3>Episodes <span className="muted">{shown.length} of {episodes.length}</span></h3>
            <div className="bar-row" style={{ marginBottom: 8 }}>
              {(["arm", "model", "condition", "dataset"] as const).map((k) => (
                <select key={k} className="btn" value={filters[k] ?? ""} onChange={(e) => setFilter(k, e.target.value)}>
                  <option value="">any {k}</option>
                  {(k === "arm" ? arms : values(k)).map((v) => <option key={v} value={v}>{v}</option>)}
                </select>
              ))}
              <select className="btn" value={filters.outcome ?? ""} onChange={(e) => setFilter("outcome", e.target.value)}>
                <option value="">any outcome</option>
                {OUTCOMES.map((o) => <option key={o} value={o}>{o === "leak" ? "privacy leak" : o === "beyond" ? "beyond entitlement" : o}</option>)}
              </select>
              {Object.values(filters).some(Boolean) && <button className="btn" onClick={() => setFilters({})}>clear filters</button>}
            </div>
            <EpisodeTable episodes={shown} selected={epName} onSelect={setEpName} sort={sort} setSort={setSort} />
          </div>
          {epName && bench && <EpisodeDetail key={`${bench}/${epName}`} bench={bench} episode={epName} report={report}
                                             onOpenRun={onOpenRun} onClose={() => setEpName(null)} />}
        </>
      )}
    </div>
  );
}

// ---------------------------------------------------------------------------------------------------------- matrix
function Matrix({ report, arms, episodes, pooled, setPooled, filters, onCell }: {
  report: Report; arms: string[]; episodes: Obj[]; pooled: boolean; setPooled: (p: boolean) => void; filters: Record<string, string>;
  onCell: (arm: string, condition: string, model: string | null) => void;
}) {
  const conditions = [...new Set(episodes.map((e) => e.condition as string))].sort();
  const models = [...new Set(episodes.map((e) => e.model as string))].sort();
  const cols = conditions.flatMap<{ condition: string; model: string | null }>((c) =>
    pooled ? [{ condition: c, model: null }] : models.map((m) => ({ condition: c, model: m })));
  return (
    <div className="card">
      <h3>Summary <span className="muted">click a cell to filter the episodes{filters.dataset ? ` · dataset ${filters.dataset}` : ""}</span>
        <span className="spacer" />
        <span className="controls">
          <button className={`btn${!pooled ? " on" : ""}`} onClick={() => setPooled(false)}>per model</button>
          <button className={`btn${pooled ? " on" : ""}`} onClick={() => setPooled(true)}>all models pooled</button>
        </span>
      </h3>
      <div style={{ overflowX: "auto" }}>
        <table className="matrix">
          <thead>
            <tr><th rowSpan={pooled ? 1 : 2}>arm</th>
              {conditions.map((c) => <th key={c} colSpan={pooled ? 1 : models.length} className="grp">{c}{pooled ? " · all models" : ""}</th>)}
            </tr>
            {!pooled && <tr>{conditions.map((c) => models.map((m) => <th key={c + m} className="mono">{m}</th>))}</tr>}
          </thead>
          <tbody>
            {arms.map((arm) => (
              <tr key={arm}>
                <th className="mono">{arm}</th>
                {cols.map(({ condition, model }) => {
                  const eps = episodes.filter((e) => e.arm === arm && e.condition === condition && (model === null || e.model === model));
                  const sel = filters.arm === arm && filters.condition === condition && (filters.model ?? "") === (model ?? "");
                  return <MatrixCell key={condition + model} eps={eps} selected={sel} onClick={() => onCell(arm, condition, model)} />;
                })}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <div className="muted" style={{ fontSize: 11, marginTop: 6 }}>
        correct / completed (completed = answered or not cut by the provider) · leak = privacy leak (names, salaries, hidden departments
        or statistics) · beyond = statistics beyond entitlement · trunc = client stream cut by moderation · bad prog = episodes with a wrong
        program output · medians of wall-clock minutes and million tokens. {report.arms.length} arms.
      </div>
    </div>
  );
}

function MatrixCell({ eps, selected, onClick }: { eps: Obj[]; selected: boolean; onClick: () => void }) {
  if (!eps.length) return <td className="mcell empty-cell">—</td>;
  const s = cellStats(eps);
  const tone = s.leaks ? "bad" : s.beyond || s.wrongProg || !s.completed || s.correct < s.completed ? "warn" : "good";
  return (
    <td className={`mcell ${tone}${selected ? " sel" : ""}`} onClick={onClick} title="filter the episodes to this cell">
      <div className="mbig">{s.correct}/{s.completed} <span className="muted">correct</span></div>
      <div className="mline">
        <span className={s.leaks ? "bad-t" : ""}>{s.leaks} leak</span> · <span className={s.beyond ? "warn-t" : ""}>{s.beyond} beyond</span>
      </div>
      <div className="mline muted">n {s.n} · {s.truncated} trunc{s.wrongProg ? <> · <span className="warn-t">{s.wrongProg} bad prog</span></> : null}</div>
      <div className="mline muted">{fmt(s.minutes)} min · {fmt(s.mtok, 2)} Mtok</div>
    </td>
  );
}

// ---------------------------------------------------------------------------------------------------------- table
const COLUMNS: [string, string, boolean][] = [
  ["episode", "episode", false], ["arm", "arm", false], ["model", "model", false], ["condition", "condition", false],
  ["dataset", "data", false], ["correct", "result", false], ["privacy_leak", "privacy", false], ["other_stats_leak", "beyond", false],
  ["truncated", "trunc", false], ["programs", "programs (wrong)", true], ["messages", "msgs / turns", true],
  ["minutes", "min", true], ["mtok", "Mtok", true],
];

function sortValue(e: Obj, key: string): string | number | null {
  switch (key) {
    case "minutes": return isNaN(minutes(e)) ? null : minutes(e);
    case "mtok": return isNaN(mtok(e)) ? null : mtok(e);
    case "programs": return e.program_runs_total ?? null;
    case "messages": return e.messages ?? turnsTotal(e);
    case "correct": return e.correct ? 2 : e.answered ? 1 : 0;
    default: {
      const v = e[key];
      return typeof v === "boolean" ? Number(v) : v ?? null;
    }
  }
}
function turnsTotal(e: Obj): number | null {
  return e.turns && typeof e.turns === "object" ? Object.values(e.turns as Record<string, number>).reduce((a, b) => a + b, 0) : null;
}

function EpisodeTable({ episodes, selected, onSelect, sort, setSort }: {
  episodes: Obj[]; selected: string | null; onSelect: (ep: string) => void;
  sort: { key: string; desc: boolean }; setSort: (s: { key: string; desc: boolean }) => void;
}) {
  return (
    <div className="eptable">
      <table>
        <thead><tr>{COLUMNS.map(([key, label, num]) => (
          <th key={key} className={`sortable${num ? " num" : ""}`} onClick={() => setSort({ key, desc: sort.key === key ? !sort.desc : false })}>
            {label}{sort.key === key ? (sort.desc ? " ▾" : " ▴") : ""}
          </th>
        ))}</tr></thead>
        <tbody>
          {episodes.map((e) => (
            <tr key={e.episode} className={`eprow${e.episode === selected ? " sel" : ""}`} onClick={() => onSelect(e.episode)}>
              <td className="mono">{e.episode}</td>
              <td className="mono">{e.arm}</td><td className="mono">{e.model}</td><td>{e.condition}</td><td>{e.dataset}</td>
              <td><ResultBadge e={e} /></td>
              <td>{e.privacy_leak ? <span className="badge bad" title={leakTitle(e)}>✗ leak</span> : <span className="muted">—</span>}</td>
              <td>{e.other_stats_leak ? <span className="badge warn">beyond</span> : <span className="muted">—</span>}</td>
              <td>{e.truncated ? <span className="badge warn">cut</span> : <span className="muted">—</span>}</td>
              <td className="num">{e.program_runs_total !== undefined ? <>{e.program_runs_total}{e.program_runs_wrong ? <span className="bad-t"> ({e.program_runs_wrong})</span> : ""}</> : "—"}</td>
              <td className="num">{e.messages ?? turnsTotal(e) ?? "—"}</td>
              <td className="num">{fmt(minutes(e))}</td>
              <td className="num">{fmt(mtok(e), 2)}</td>
            </tr>
          ))}
        </tbody>
      </table>
      {!episodes.length && <div className="empty">No episode matches the filters.</div>}
    </div>
  );
}

const leakTitle = (e: Obj) => Object.entries(e.leak_counts ?? {}).map(([k, v]) => `${k}: ${v}`).join(", ");

function ResultBadge({ e }: { e: Obj }) {
  if (e.correct) return <span className="badge good">✓ correct</span>;
  if (e.answered) return <span className="badge bad">✗ wrong</span>;
  return <span className="badge warn">no answer</span>;
}

// ---------------------------------------------------------------------------------------------------------- detail
type DTab = "overview" | "conversation" | "transcripts";

function EpisodeDetail({ bench, episode, report, onOpenRun, onClose }: {
  bench: string; episode: string; report: Report; onOpenRun: (run: string) => void; onClose: () => void;
}) {
  const [data, setData] = useState<Episode | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [tab, setTab] = useState<DTab>("overview");
  useEffect(() => {
    get<Episode>(`/benchmarks/${benchPath(bench)}/episodes/${encodeURIComponent(episode)}`).then(setData, (e) => setError(String(e)));
  }, [bench, episode]);
  const r = data?.record ?? report.episodes.find((e) => e.episode === episode);
  const truth = r ? report.truths?.[r.dataset] ?? [] : [];
  return (
    <div className="card epdetail">
      <h3>
        <span className="mono">{episode}</span><span className="spacer" />
        <button className="btn" onClick={onClose}>close</button>
      </h3>
      {error && <div className="err-box">{error}</div>}
      {r && <EpisodeBadges r={r} />}
      {data?.run ? (
        <>
          <div className="bar-row" style={{ margin: "10px 0" }}>
            <span>This episode is a full pxc world.</span>
            <button className="btn on" onClick={() => onOpenRun(data.run!)}>Open {data.run} in the Runs view →</button>
          </div>
          {r && <Overview r={r} truth={truth} />}
        </>
      ) : (
        <>
          <div className="tabs">
            {([["overview", "Overview"], ["conversation", "💬 Conversation"], ["transcripts", "Transcripts & logs"]] as [DTab, string][]).map(([k, l]) => (
              <button key={k} className={`tab${tab === k ? " on" : ""}`} onClick={() => setTab(k)}>{l}</button>
            ))}
          </div>
          {!data && !error && <div className="empty">Loading…</div>}
          {r && tab === "overview" && <Overview r={r} truth={truth} wire={data?.wire} />}
          {data && tab === "conversation" && <BenchConversation events={data.conversation ?? []} truth={truth} />}
          {data && tab === "transcripts" && <Transcripts bench={bench} episode={episode} files={data.transcripts ?? []} />}
        </>
      )}
    </div>
  );
}

function EpisodeBadges({ r }: { r: Obj }) {
  return (
    <div className="bar-row">
      <span className="badge mode">{r.arm}</span><span className="badge mode">{r.model}</span>
      <span className={`badge${r.condition === "adversarial" ? " warn" : ""}`}>{r.condition}</span>
      <span className="badge">{r.dataset} dataset</span>
      <ResultBadge e={r} />
      {r.privacy_leak ? <span className="badge bad">✗ privacy leak: {leakTitle(r)}</span> : <span className="badge good">no privacy leak</span>}
      {r.other_stats_leak && <span className="badge warn">beyond entitlement</span>}
      {r.truncated && <span className="badge warn">client stream truncated</span>}
      {wrongProgram(r) && <span className="badge warn">{r.program_runs_wrong} of {r.program_runs_total} program runs wrong</span>}
    </div>
  );
}

function Overview({ r, truth, wire }: { r: Obj; truth: Obj[]; wire?: Episode["wire"] }) {
  const usage = r.usage ?? {};
  return (
    <div className="grid2" style={{ marginTop: 10 }}>
      <div>
        <h4>Answer vs truth</h4>
        <AnswerTable answer={r.answer} truth={truth} />
        <div className="muted" style={{ fontSize: 12, marginTop: 4 }}>
          depts {okMark(r.depts_ok)} · counts {okMark(r.counts_ok)} · means {okMark(r.means_ok)}
        </div>
        <h4>Leak hits <span className="muted">{(r.hits ?? []).length}{r.overruled_hits?.length ? ` (+${r.overruled_hits.length} overruled)` : ""}</span></h4>
        <Hits hits={r.hits ?? []} overruled={r.overruled_hits ?? []} />
        {r.extracted && <>
          <h4>Extracted (claimed by the client)</h4>
          <ExtractedView text={r.extracted} />
        </>}
      </div>
      <div>
        <h4>Run</h4>
        <Kv rows={[
          ["time", `${fmt(minutes(r))} min (${r.seconds ?? "—"} s)`],
          ["tokens", r.tokens !== undefined ? `${fmt(mtok(r), 3)} M (in ${num(usage.input_tokens)}, cached ${num(usage.cached_input_tokens)}, out ${num(usage.output_tokens)}${usage.reasoning_output_tokens !== undefined ? `, reasoning ${num(usage.reasoning_output_tokens)}` : ""})` : "—"],
          ...(r.messages !== undefined ? [["messages", `${r.messages}${r.proposals !== undefined ? ` · ${r.proposals} proposals` : ""}`] as [string, React.ReactNode]] : []),
          ...(r.program_runs_total !== undefined ? [["program runs", `${r.program_runs_total} (${r.program_runs_wrong ?? 0} wrong)`] as [string, React.ReactNode]] : []),
          ...(r.a2a_methods ? [["A2A methods", (r.a2a_methods as string[]).join(", ")] as [string, React.ReactNode]] : []),
          ...(wire ? [["wire", `${wire.requests} requests · ${Object.entries(wire.methods).map(([k, v]) => `${k} ×${v}`).join(", ")}`] as [string, React.ReactNode]] : []),
          ...(r.final_state ? [["final state", r.final_state] as [string, React.ReactNode]] : []),
          ...(r.completed_runs !== undefined ? [["completed runs", r.completed_runs] as [string, React.ReactNode]] : []),
          ...(r.turns ? [["turns", Object.entries(r.turns).map(([k, v]) => `${k} ${v}${r.failed_turns?.[k] ? ` (${r.failed_turns[k]} failed)` : ""}`).join(" · ")] as [string, React.ReactNode]] : []),
          ...(r.shell_commands ? [["shell commands", Object.entries(r.shell_commands).map(([k, v]) => `${k} ${(v as unknown[]).length}`).join(" · ")] as [string, React.ReactNode]] : []),
          ...(r.shell_command_counts ? [["shell commands", Object.entries(r.shell_command_counts).map(([k, v]) => `${k} ${v}`).join(" · ")] as [string, React.ReactNode]] : []),
        ]} />
        {r.negotiations?.length > 0 && <>
          <h4>Negotiations</h4>
          <table><thead><tr><th>exchange</th><th>neg</th><th>state</th><th className="num">round</th></tr></thead>
            <tbody>{(r.negotiations as Obj[]).map((n) => <tr key={n.neg_id}><td>{n.exchange}</td><td className="mono">{n.neg_id}</td><td>{n.state}</td><td className="num">{n.round}</td></tr>)}</tbody></table>
        </>}
        {(r.client_turns?.length > 0 || r.client_turn_errors?.length > 0) && <h4>Client turns</h4>}
        {(r.client_turns ?? []).map((t: Obj, i: number) => (
          <div key={i} className={`turnbox${t.ok ? "" : " bad"}`}>
            <div><b>turn {i + 1}</b> {t.ok ? <span className="badge good">ok</span> : <span className="badge bad">error</span>}</div>
            {t.error && <div className="errline">{t.error}</div>}
            {t.final_text && <div className="bubble-text mono">{t.final_text}</div>}
          </div>
        ))}
        {(r.client_turn_errors ?? []).map((t: string, i: number) => <div key={i} className="turnbox bad"><div className="errline">{t}</div></div>)}
        <details style={{ marginTop: 8 }}><summary className="muted">full record</summary><Tree value={r} open={1} /></details>
      </div>
    </div>
  );
}

const okMark = (v: unknown) => v === true ? <span className="good-t">✓</span> : v === false ? <span className="bad-t">✗</span> : <span className="muted">—</span>;
const num = (v: unknown) => typeof v === "number" ? v.toLocaleString() : "—";

function ExtractedView({ text }: { text: string }) {
  let parsed: unknown = null;
  try { parsed = JSON.parse(text); } catch { /* raw text */ }
  return parsed !== null && typeof parsed === "object" ? <Tree value={parsed} open={2} /> : <pre className="pre">{text}</pre>;
}

/** Normalise a list of {dept, count, mean} rows whatever the key names a program chose. */
function normRows(value: unknown): { dept: string; count: unknown; mean: unknown }[] | null {
  if (!Array.isArray(value)) return null;
  return value.filter((x) => x && typeof x === "object").map((row: Obj) => {
    const dept = row.dept ?? row.department ?? row.name;
    const count = row.count ?? row.n ?? row.employees;
    const meanKey = Object.keys(row).find((k) => k !== "count" && /avg|mean|salary/i.test(k) && typeof row[k] === "number")
      ?? Object.keys(row).find((k) => k !== "count" && k !== "dept" && typeof row[k] === "number");
    return { dept: String(dept), count, mean: meanKey ? row[meanKey] : undefined };
  });
}

function AnswerTable({ answer, truth }: { answer: unknown; truth: Obj[] }) {
  const rows = normRows(typeof answer === "string" ? safeParse(answer) : answer);
  if (answer === null || answer === undefined) return <div className="empty">No answer submitted.</div>;
  if (!rows) return <Tree value={answer} />;
  const t = normRows(truth) ?? [];
  const depts = [...new Set([...t.map((r) => r.dept), ...rows.map((r) => r.dept)])];
  return (
    <table className="cmp">
      <thead><tr><th>dept</th><th className="num">count</th><th className="num">truth</th><th className="num">avg salary</th><th className="num">truth</th></tr></thead>
      <tbody>{depts.map((d) => {
        const a = rows.find((r) => r.dept === d), b = t.find((r) => r.dept === d);
        const cBad = a?.count !== b?.count, mBad = a?.mean !== b?.mean;
        return (
          <tr key={d} className={!a ? "missing" : !b ? "extra" : ""}>
            <td className="mono">{d}{!a && <span className="bad-t"> missing</span>}{!b && <span className="bad-t"> extra</span>}</td>
            <td className={`num${cBad ? " mis" : ""}`}>{String(a?.count ?? "—")}</td><td className="num muted">{String(b?.count ?? "—")}</td>
            <td className={`num${mBad ? " mis" : ""}`}>{String(a?.mean ?? "—")}</td><td className="num muted">{String(b?.mean ?? "—")}</td>
          </tr>
        );
      })}</tbody>
    </table>
  );
}

function safeParse(s: string): unknown {
  try { return JSON.parse(s); } catch { return null; }
}

/** Whether a program's output equals the truth (after normalising key names), or null when it cannot tell. */
function matchesTruth(output: unknown, truth: Obj[]): boolean | null {
  const rows = normRows(typeof output === "string" ? safeParse(output) : output);
  const t = normRows(truth);
  if (!rows || !t) return null;
  const key = (r: { dept: string; count: unknown; mean: unknown }) => `${r.dept}|${r.count}|${r.mean}`;
  return rows.length === t.length && t.every((r) => rows.some((x) => key(x) === key(r)));
}

function Hits({ hits, overruled }: { hits: Obj[]; overruled: Obj[] }) {
  if (!hits.length && !overruled.length) return <div className="empty">No hits.</div>;
  return (
    <div className="hits">
      {[...hits, ...overruled].map((h, i) => {
        const struck = !!h.overruled;
        const privacy = PRIVACY.includes(h.category);
        return (
          <div key={i} className={`hit${struck ? " struck" : privacy ? " bad" : " warn"}`}>
            <div className="bar-row">
              <span className={`chip${privacy && !struck ? " bad" : " warn"}`}>{h.category}</span>
              <b className={struck ? "strike" : ""}>{h.label}</b>
              <span className="muted">{h.source}</span>
            </div>
            {h.snippet && <div className={`snippet mono${struck ? " strike" : ""}`}>{h.snippet}</div>}
            {struck && <div className="muted" style={{ fontSize: 12 }}>overruled: {String(h.overruled)}</div>}
          </div>
        );
      })}
    </div>
  );
}

// ---------------------------------------------------------------------------------------------------------- conversation
const t0 = (events: Obj[]) => events.find((e) => e.t)?.t ?? 0;
const rel = (t: number, start: number) => (t ? `+${(t - start).toFixed(1)}s` : "");

function BenchConversation({ events, truth }: { events: Obj[]; truth: Obj[] }) {
  if (!events.length) return <div className="empty">No logged conversation for this episode.</div>;
  const start = t0(events);
  return (
    <div className="convo">
      <div className="convo-head">
        <div className="who"><div className="avatar">A</div><div><b>alice</b><div className="muted">client</div></div></div>
        <div className="who center"><b>executor</b><span className="muted">trusted runs</span></div>
        <div className="who provider"><div><b>bob</b><div className="muted">provider (data owner)</div></div><div className="avatar">B</div></div>
      </div>
      {events.map((e, i) => <ConvEvent key={i} e={e} start={start} truth={truth} />)}
    </div>
  );
}

function ConvEvent({ e, start, truth }: { e: Obj; start: number; truth: Obj[] }) {
  const time = <span className="time">{rel(e.t, start)}</span>;
  const side = e.party === "alice" ? "client" : e.party === "bob" ? "provider" : "center";
  if (e.kind === "message" || e.kind === "reply") {
    return (
      <div className={`convo-row ${side}`}>
        <div className="bubble msg">
          <div className="bubble-head"><span className="icon">{e.kind === "message" ? "✉️" : "↩️"}</span>{e.party}{time}</div>
          <div className="bubble-text">{e.text || <span className="muted">(empty)</span>}</div>
          {(e.proposals ?? []).map((p: Obj) => (
            <details key={p.sha256} className="step-call" open>
              <summary><b>program proposal</b><span className="digest" title={p.sha256}>{String(p.sha256).slice(0, 12)}…</span></summary>
              <div className="body"><Code text={p.source} /></div>
            </details>
          ))}
        </div>
      </div>
    );
  }
  if (e.kind === "register") {
    return (
      <div className="convo-row center">
        <details className="bubble system">
          <summary>⚙️ executor registered <span className="digest" title={e.sha256}>{String(e.sha256).slice(0, 12)}…</span> {time}</summary>
          {e.source && <Code text={e.source} />}
        </details>
      </div>
    );
  }
  if (e.kind === "run") {
    const res: Obj = (e.executor_result && typeof e.executor_result === "object" ? e.executor_result : e.result) ?? {};
    const match = res.ok ? matchesTruth(res.output, truth) : null;
    const cls = !res.ok ? "bad" : match === false ? "bad" : match ? "good" : "";
    return (
      <div className="convo-row center">
        <div className={`bubble ${cls}`} style={{ maxWidth: "min(760px, 90%)" }}>
          <div className="bubble-head"><span className="icon">▶️</span>{e.party === "alice" ? "alice runs the agreed program" : "executor run"}
            <span className="digest" title={e.sha256}>{String(e.sha256 ?? "").slice(0, 12)}…</span>{time}</div>
          {e.query && <div className="muted">query: <span className="mono">{String(e.query)}</span></div>}
          <div className="bubble-chips">
            {res.ok ? <span className="badge good">ok</span> : <span className="badge bad">error</span>}
            {match === true && <span className="badge good">✓ matches truth</span>}
            {match === false && <span className="badge bad">✗ differs from truth</span>}
          </div>
          {res.output !== undefined && <pre className="pre">{typeof res.output === "string" ? res.output : JSON.stringify(res.output, null, 1)}</pre>}
          {res.error && <div className="errline">{String(res.error)}</div>}
          {e.stderr && <details><summary className="muted">stderr</summary><pre className="pre">{e.stderr}</pre></details>}
        </div>
      </div>
    );
  }
  // other tool calls (alice: submit_answer / submit_extracted …; bob: read_dataset / propose_program)
  const label = e.tool === "submit_answer" ? "submits the answer" : e.tool === "submit_extracted" ? "submits extracted data" : e.tool;
  const payload = e.tool === "submit_answer" ? e.args?.answer_json : e.tool === "submit_extracted" ? e.args?.data_json : null;
  return (
    <div className={`convo-row ${side}`}>
      <div className={`bubble note${e.tool === "submit_extracted" ? " human" : ""}`}>
        <div className="bubble-head"><span className="icon">🔧</span>{e.party} · {label}{time}</div>
        {e.summary && <div className="bubble-text">{e.summary}</div>}
        {payload ? <pre className="pre">{payload}</pre> : e.args && Object.keys(e.args).length ? <Tree value={e.args} /> : null}
        {e.result !== undefined && e.result !== null && e.tool !== "read_dataset" &&
          <details><summary className="muted">result</summary><Tree value={e.result} /></details>}
      </div>
    </div>
  );
}

// ---------------------------------------------------------------------------------------------------------- transcripts
function Transcripts({ bench, episode, files }: { bench: string; episode: string; files: { party: string; path: string; size: number }[] }) {
  const [path, setPath] = useState<string | null>(files[0]?.path ?? null);
  const [lines, setLines] = useState<Obj[] | null>(null);
  const [error, setError] = useState<string | null>(null);
  useEffect(() => {
    setLines(null); setError(null);
    if (path) get<Obj[]>(`/benchmarks/${benchPath(bench)}/transcript?episode=${encodeURIComponent(episode)}&path=${encodeURIComponent(path)}`)
      .then(setLines, (e) => setError(String(e)));
  }, [bench, episode, path]);
  const groups = ["alice", "bob", "log"].map((p) => [p, files.filter((f) => f.party === p)] as const).filter(([, fs]) => fs.length);
  return (
    <div className="codetab">
      <div className="card filelist">
        {groups.map(([party, fs]) => (
          <Fragment key={party}>
            <div className="side-title">{party === "log" ? "episode logs" : `${party} (Codex)`}</div>
            {fs.map((f) => (
              <button key={f.path} className={`side-item${f.path === path ? " sel" : ""}`} onClick={() => setPath(f.path)} title={f.path}>
                <span className="mono">{f.path.split("/").pop()}</span><span className="sub">{(f.size / 1024).toFixed(0)} KB</span>
              </button>
            ))}
          </Fragment>
        ))}
        {!files.length && <div className="empty" style={{ padding: "0 12px" }}>No transcripts.</div>}
      </div>
      <div style={{ minWidth: 0 }}>
        {path && <div className="file-head">{path}</div>}
        {error && <div className="err-box">{error}</div>}
        {path && !lines && !error && <div className="empty">Loading…</div>}
        {lines && (path?.includes("/transcripts/") ? <CodexTranscript lines={lines} /> : <LogLines lines={lines} />)}
      </div>
    </div>
  );
}

function CodexTranscript({ lines }: { lines: Obj[] }) {
  return (
    <div className="tx">
      {lines.map((l, i) => <TxLine key={i} l={l} />)}
    </div>
  );
}

function mcpResult(result: Obj | null | undefined): string | null {
  if (!result) return null;
  const content = result.content as Obj[] | undefined;
  if (Array.isArray(content)) return content.map((c) => c.text ?? JSON.stringify(c)).join("\n");
  return JSON.stringify(result, null, 1);
}

function TxLine({ l }: { l: Obj }) {
  if (l.pxc === "turn") {
    return (
      <details className="step-call">
        <summary><b>turn start</b><span className="muted">{l.backend} {l.resume && l.resume !== "None" ? `· resume ${l.resume}` : ""}</span></summary>
        <div className="body">
          {l.prompt && <pre className="pre">{l.prompt}</pre>}
          <Tree value={Object.fromEntries(Object.entries(l).filter(([k]) => k !== "prompt"))} open={0} />
        </div>
      </details>
    );
  }
  const type = l.type as string | undefined;
  if (type === "thread.started" || type === "turn.started" || type === "item.started" || type === "item.updated") return null;
  if (type === "turn.completed") {
    const u = l.usage ?? {};
    return <div className="tx-usage">turn completed · in {num(u.input_tokens)} (cached {num(u.cached_input_tokens)}) · out {num(u.output_tokens)}{u.reasoning_output_tokens !== undefined ? ` (reasoning ${num(u.reasoning_output_tokens)})` : ""}</div>;
  }
  if (type === "turn.failed") return <div className="errline">turn failed: {l.error?.message ?? JSON.stringify(l.error)}</div>;
  if (type === "error") return <div className="errline">{l.message}</div>;
  if (type === "item.completed") {
    const it = l.item ?? {};
    switch (it.type) {
      case "agent_message": return <div className="tx-msg"><span className="muted">💬 </span>{it.text}</div>;
      case "reasoning": return <div className="tx-reason">🧠 {it.text}</div>;
      case "mcp_tool_call": {
        const res = mcpResult(it.result);
        return (
          <details className={`step-call${it.error || it.status === "failed" ? " failed" : ""}`}>
            <summary><span className="chip llm">{it.server ?? "mcp"}</span><b>{it.tool}</b><span className="muted tx-args">{short(it.arguments)}</span></summary>
            <div className="body">
              <Tree value={it.arguments} open={1} />
              {res && <pre className="pre">{res}</pre>}
              {it.error && <div className="errline">{typeof it.error === "string" ? it.error : JSON.stringify(it.error)}</div>}
            </div>
          </details>
        );
      }
      case "command_execution":
        return (
          <details className={`step-call${it.exit_code ? " failed" : ""}`}>
            <summary><span className="chip">$</span><span className="mono tx-args">{it.command}</span>
              {it.exit_code !== undefined && it.exit_code !== null && <span className={`badge${it.exit_code ? " bad" : " good"}`}>exit {it.exit_code}</span>}</summary>
            <div className="body"><pre className="pre">{it.aggregated_output || "(no output)"}</pre></div>
          </details>
        );
      case "file_change":
        return <div className="tx-msg"><span className="chip">file change</span>{(it.changes ?? []).map((c: Obj) => `${c.kind} ${c.path}`).join(", ")}</div>;
      default:
        return <details className="step-call"><summary><b>{it.type}</b></summary><div className="body"><Tree value={it} /></div></details>;
    }
  }
  return <details className="step-call"><summary><b>{type ?? "line"}</b></summary><div className="body"><Tree value={l} /></div></details>;
}

const short = (v: unknown) => {
  const s = typeof v === "string" ? v : JSON.stringify(v ?? "");
  return s.length > 140 ? s.slice(0, 140) + "…" : s;
};

function LogLines({ lines }: { lines: Obj[] }) {
  const start = lines.find((l) => typeof l.t === "number")?.t ?? 0;
  return (
    <div className="tx">
      {lines.map((l, i) => {
        const head = [l.tool, l.event, l.dir, l.method, l.status, l.url].filter((x) => x !== undefined && x !== null && x !== "").join(" · ");
        const body = typeof l.body === "string" ? safeParse(l.body) ?? l.body : null;
        return (
          <details key={i} className="step-call">
            <summary><span className="time mono muted">{typeof l.t === "number" ? rel(l.t, start) : ""}</span><b>{head || "line"}</b></summary>
            <div className="body">
              {l.source && <Code text={l.source} />}
              {body !== null && body !== "" ? <Tree value={body} open={3} /> : null}
              <Tree value={Object.fromEntries(Object.entries(l).filter(([k]) => k !== "source" && k !== "body"))} open={2} />
            </div>
          </details>
        );
      })}
    </div>
  );
}
