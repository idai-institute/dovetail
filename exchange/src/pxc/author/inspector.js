/** The author inspector: lists the sessions and shows one session with each model run, step by step. */
const API = document.body.dataset.api;
const BUSY = new Set(["thinking", "implementing", "submitted"]);
let sessions = [];
let timer = null;

function el(tag, attrs, ...kids) {
  const n = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k === "class") n.className = v; else n.setAttribute(k, v === true ? "" : v);
  }
  for (const k of kids.flat()) if (k !== undefined && k !== null && k !== false) n.append(k instanceof Node ? k : String(k));
  return n;
}
const pre = (text) => el("pre", {}, text == null ? "" : String(text));
const when = (iso) => iso ? new Date(iso).toLocaleString() : "";
const usd = (c) => c && typeof c.usd === "number" ? `$${c.usd.toFixed(4)}` : "";
const stateTag = (s) => el("span", {class: `state s-${s}`}, s);

async function get(path) {
  const r = await fetch(API + path, {cache: "no-store"});
  if (!r.ok) throw new Error(`${r.status} ${(await r.text()).slice(0, 300)}`);
  return r.json();
}

async function loadInfo() {
  try {
    const i = await get("/info");
    document.getElementById("info").textContent =
      `coder ${i.coder} · library ${i.library || "none"} · ${i.lean} · max ${i.max_turns} turns, $${i.max_usd} per run`;
  } catch (e) { document.getElementById("info").textContent = `info: ${e.message}`; }
}

function renderList() {
  const q = document.getElementById("filter").value.toLowerCase();
  const current = location.hash.slice(1);
  const list = document.getElementById("list");
  list.replaceChildren(...sessions
    .filter(s => !q || [s.entry_id, s.title, s.state, s.mode, s.session_id].join(" ").toLowerCase().includes(q))
    .map(s => el("a", {href: `#${s.session_id}`, class: s.session_id === current ? "on" : null},
      el("div", {class: "t"}, s.title || s.entry_id),
      el("div", {class: "m"}, stateTag(s.state), s.entry_id, s.mode, when(s.updated_at)))));
  if (!list.children.length) list.append(el("p", {class: "empty", style: "padding:12px"}, "No sessions."));
}

async function loadList() {
  try { sessions = (await get("/sessions?limit=500")).sessions; renderList(); }
  catch (e) { document.getElementById("list").replaceChildren(el("p", {class: "bad", style: "padding:12px"}, e.message)); }
}

function callArgs(call) {
  let a = call.arguments;
  try { const j = JSON.parse(a); a = typeof j === "string" ? j : JSON.stringify(j, null, 2); } catch (_) { return a; }
  return a;
}

function renderRun(run, i) {
  const turns = run.transcript || [];
  const calls = turns.reduce((n, t) => n + (t.calls || []).length, 0);
  const check = run.check ? (run.check.ok ? el("span", {class: "ok"}, "check ok") : el("span", {class: "bad"}, "check failed")) : null;
  const summary = el("summary", {},
    el("b", {}, `#${i + 1} ${run.stage}`), " · ", run.backend || run.coder || "", " · ",
    `${turns.length} turns, ${calls} tool calls`, " · ", usd(run.cost), " · ",
    run.stopped ? el("span", {class: "bad"}, `stopped: ${run.stopped}`) : "finished", " ",
    check ? ["· ", check] : "", el("span", {class: "muted"}, `  ${when(run.started_at)}`));
  const body = el("div", {class: "body"});
  if (run.prompt) body.append(el("details", {}, el("summary", {}, "prompt (system and user)"),
    el("div", {class: "body"}, el("div", {class: "label"}, "system"), pre(run.prompt.system),
      el("div", {class: "label"}, "user"), pre(run.prompt.user))));
  for (const t of turns) {
    const turn = el("div", {class: "turn"}, el("div", {class: "label"},
      [`turn ${t.turn}`, t.cached ? " (cached)" : "", t.nudged ? " (empty answer, nudged)" : "",
        t.usage ? ` · ${JSON.stringify(t.usage)}` : ""].join("")));
    if (t.text) turn.append(el("div", {class: "label"}, "model says"), pre(t.text));
    for (const c of t.calls || []) {
      turn.append(el("div", {class: "call"},
        el("div", {}, el("span", {class: "name"}, c.name), c.error ? el("span", {class: "bad"}, "  error") : ""),
        el("div", {class: "label"}, "input"), pre(callArgs(c)),
        el("div", {class: "label"}, "output"), pre(c.output)));
    }
    body.append(turn);
  }
  if (run.response) body.append(el("div", {class: "label"}, "final answer"), pre(run.response));
  if (run.check) body.append(el("div", {class: "label"}, "check after the run"), pre(run.check.text));
  body.append(el("details", {}, el("summary", {}, "cost"), el("div", {class: "body"}, pre(JSON.stringify(run.cost, null, 2)))));
  return el("details", {}, summary, body);
}

async function loadDetail() {
  clearTimeout(timer);
  const id = location.hash.slice(1);
  renderList();
  const box = document.getElementById("detail");
  if (!id) { box.replaceChildren(el("p", {class: "empty"}, "Pick a session on the left.")); return; }
  let s;
  let r;
  try { [s, r] = await Promise.all([get(`/sessions/${id}?full=true`), get(`/sessions/${id}/runs`)]); }
  catch (e) { box.replaceChildren(el("p", {class: "bad"}, e.message)); return; }
  const open = new Set([...box.querySelectorAll("details[open]")].map(d => d.dataset.key));
  const parts = [
    el("h2", {}, s.title), el("div", {}, stateTag(s.state), " ", el("span", {class: "muted"}, s.next)),
    el("dl", {},
      el("dt", {}, "session"), el("dd", {}, s.session_id),
      el("dt", {}, "entry"), el("dd", {}, `${s.entry_id} (${s.namespace})`),
      el("dt", {}, "mode"), el("dd", {}, s.mode),
      el("dt", {}, "requester"), el("dd", {}, s.requester),
      el("dt", {}, "created / updated"), el("dd", {}, `${when(s.created_at)} / ${when(s.updated_at)}`),
      el("dt", {}, "cost (last run)"), el("dd", {}, usd(s.cost)),
      s.submission_id ? [el("dt", {}, "submission"), el("dd", {}, s.submission_id)] : [],
      s.library ? [el("dt", {}, "library"), el("dd", {}, JSON.stringify(s.library))] : []),
    s.error ? [el("h3", {class: "bad"}, "Error"), pre(s.error)] : [],
    el("h3", {}, "Conversation"),
    s.english ? el("div", {class: "msg requester"}, el("div", {class: "who"}, `requester (${s.requester}) · ${when(s.created_at)}`),
      el("div", {class: "text"}, s.english)) : [],
    (s.messages || []).map(m => el("div", {class: `msg ${m.role}`}, el("div", {class: "who"}, `${m.role} · ${when(m.at)}`),
      el("div", {class: "text"}, m.text))),
    el("h3", {}, "Statement"), s.spec_text ? pre(s.spec_text) : el("p", {class: "muted"}, "none yet"),
    s.spec_check ? [el("div", {class: "label"}, `check: ${s.spec_ok ? "ok" : "failed"}`), pre(s.spec_check)] : [],
    el("h3", {}, "Proof"), s.module_text ? pre(s.module_text) : el("p", {class: "muted"}, "none yet"),
    s.impl_check ? [el("div", {class: "label"}, "check"), pre(s.impl_check)] : [],
    el("h3", {}, `Model runs (${r.runs.length})`),
    r.runs.length ? r.runs.map(renderRun) : el("p", {class: "muted"},
      "No runs recorded (sessions started before runs were kept have none)."),
    el("p", {class: "links"}, el("a", {href: `${API}/sessions/${id}?full=true`}, "session JSON"),
      el("a", {href: `${API}/sessions/${id}/runs`}, "runs JSON")),
  ];
  box.replaceChildren(...parts.flat(2));
  box.querySelectorAll("details").forEach((d, i) => { d.dataset.key = String(i); if (open.has(String(i))) d.open = true; });
  if (BUSY.has(s.state)) timer = setTimeout(() => { loadDetail(); loadList(); }, 5000);
}

document.getElementById("filter").addEventListener("input", renderList);
window.addEventListener("hashchange", loadDetail);
loadInfo(); loadList().then(loadDetail);
setInterval(loadList, 15000);
