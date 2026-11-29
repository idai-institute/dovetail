// Dovetail Auctions web interface. UNVERIFIED PLUMBING.
// This script only builds the inputs, sends them to the local server (which runs
// the dovetail-auctions executable) and displays what the executable returns.
// It never computes a result. The executable's own text output is shown with
// every result for comparison.
'use strict';

/* ---------- tiny DOM helper (text only, never innerHTML) ---------- */
function h(tag, attrs, ...children) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k === 'class') el.className = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (k === 'checked' || k === 'value' || k === 'disabled' || k === 'open') el[k] = v;
    else el.setAttribute(k, v === true ? '' : v);
  }
  for (const c of children.flat()) {
    if (c === null || c === undefined || c === false) continue;
    el.append(c instanceof Node ? c : document.createTextNode(String(c)));
  }
  return el;
}

/* ---------- example inputs (same as docs/examples) ---------- */
const SEALED_ROUNDS = `{
  "rounds": [
    {
      "actions": ["submit 0 2", "malformed", "abort", null],
      "faults": [
        {"prepare": {"service": true, "actions": ["submit 0 3", "submit 0 3", "submit 0 3", "submit 0 3"]}},
        "crash",
        "delay"
      ]
    },
    {
      "actions": ["submit 1 3", "submit 0 1", "submit 0 3", "abstain"],
      "faults": ["crash", "recover"]
    },
    {
      "actions": ["submit 0 3", "submit 0 3", "submit 0 3", "submit 0 3"]
    }
  ]
}`;
const COMBINATORIAL = `{
  "bidders": 3,
  "items": 3,
  "bound": 10,
  "bids": [
    {"wants": [0, 1], "value": 9},
    {"bundles": [
      {"items": [0], "value": 5},
      {"items": [1], "value": 4},
      {"items": [0, 1], "value": 8}
    ]},
    {"wants": [2], "value": 3}
  ]
}`;
const COST_SHARING = `{
  "participants": 4,
  "resources": 2,
  "bound": 10,
  "costs": [6, 6],
  "needs": [[0], [0, 1], [1], [0]],
  "bids": [7, 6, 5, 1]
}`;

/* ---------- forms: the program's inputs, with its ranges ---------- */
const slots = (key, label, who, n, max, abstain, def, help) =>
  ({ type: 'slots', key, label, who, n, max, abstain, def, help });
const FORMS = {
  'sealed': { fields: [
    slots('bids', 'Bids', 'Bidder', 4, 3, true, [3, 2, 0, 0], 'Each bid 0–3. Every bidder acts in round 1.'),
    { type: 'text', key: 'faults', label: 'Faults in round 1', def: '',
      help: 'Comma-separated: crash, recover, delay. Empty for none.' }],
    example: SEALED_ROUNDS, exampleNote: 'Full round-by-round form (up to 3 rounds, aborted prepares).' },
  'vickrey': { fields: [slots('bids', 'Bids', 'Bidder', 4, 3, false, [3, 2, 0, 0], 'Each bid 0–3. Abstaining is not possible here.')] },
  'procurement': { fields: [slots('costs', 'Reported costs', 'Supplier', 3, 4, true, [2, 1, null], 'Each cost 0–4.')] },
  'sponsored': { fields: [
    slots('values', 'Values per click', 'Advertiser', 3, 4, true, [4, 3, 1], 'Each value 0–4; abstaining counts as 0.'),
    { type: 'check', key: 'compare-gsp', label: 'Also show generalized second-price (GSP) charges, for comparison' }] },
  'combinatorial': { fields: [
    { type: 'select', key: 'preset', label: 'Instance', def: 'scenario',
      choices: [['scenario', "Library scenario (CPU + GPU)"], ['', 'Custom (JSON below)']],
      help: 'Custom bids are given as JSON: bidders, items, bound, bids, optional allowed.' }],
    example: COMBINATORIAL, exampleNote: 'Exact bundles or "wants" bids; (bidders + 1)^items at most 50,000.',
    jsonWhen: v => v.preset === '' },
  'cost-sharing': { fields: [
    { type: 'select', key: 'preset', label: 'Instance', def: 'infrastructure',
      choices: [['infrastructure', 'infrastructure (4 participants, 2 resources)'],
                ['subscription', 'subscription (3 participants, 1 resource)'], ['', 'custom']] },
    { type: 'text', key: 'bids', label: 'Bids', def: '', help: "Comma-separated, 0 to the bound, - to abstain. Empty: the preset's bids.",
      showIf: v => v.preset !== '' },
    { type: 'number', key: 'participants', label: 'Participants', def: 3, showIf: v => v.preset === '' },
    { type: 'number', key: 'resources', label: 'Resources', def: 2, showIf: v => v.preset === '' },
    { type: 'number', key: 'bound', label: 'Largest allowed bid', def: 10, showIf: v => v.preset === '' },
    { type: 'text', key: 'costs', label: 'Cost of each resource', def: '6,4', showIf: v => v.preset === '' },
    { type: 'text', key: 'needs', label: 'Resources each participant needs', def: '0;0+1;1',
      help: "'+' within a participant, ';' between participants.", showIf: v => v.preset === '' },
    { type: 'text', key: 'bids', label: 'Bids', def: '5,4,3', help: '0 to the bound, - to abstain.', showIf: v => v.preset === '' }],
    example: COST_SHARING },
  'bandwidth': { fields: [slots('bids', 'Bids', 'Client', 2, 2, true, [1, 1], 'Each bid 0–2; abstaining counts as 0. The recommended bid is 1.')] },
  'public-project': { fields: [slots('values', 'Reported values', 'Resident', 3, 4, true, [3, 2, 1], 'Each value 0–4; abstaining counts as 0. The project costs 4.')] },
  'bilateral': { fields: [
    slots('buyer', 'Buyer', 'Buyer', 1, 4, true, [3], 'Value 0–4.'),
    slots('seller', 'Seller', 'Seller', 1, 4, true, [1], 'Value 0–4.')] },
  'posted-price': { fields: [
    slots('value', "Buyer's value", 'Buyer', 1, 4, false, [3], '0–4.'),
    slots('cost', "Seller's cost", 'Seller', 1, 4, false, [1], '0–4.')] },
};

/* ---------- state ---------- */
let META = null;
let current = null;
const formState = {};
const infoCache = {};

async function api(path, body) {
  const res = await fetch(path, body ? { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) } : {});
  const data = await res.json();
  if (!res.ok) throw new Error(data.error || res.statusText);
  return data;
}

/* ---------- sidebar ---------- */
function renderSidebar() {
  const nav = document.getElementById('mechanisms');
  nav.replaceChildren(...META.mechanisms.map(m => h('button', {
    class: 'mech' + (current === m.key ? ' active' : ''), onclick: () => select(m.key) },
    h('span', { class: 'key' }, m.key), h('span', { class: 'sum' }, m.summary))));
}

function parseInfo(text) {
  const lines = text.split('\n');
  const out = { title: lines[0], rules: [], inputs: [], example: '' };
  let section = null;
  for (const line of lines.slice(1)) {
    if (/^\S.*:$/.test(line)) { section = line.slice(0, -1); continue; }
    if (!line.trim()) continue;
    if (section === 'Rules') out.rules.push(line.trim());
    else if (section === 'Inputs') out.inputs.push(line.replace(/^  /, ''));
    else if (section === 'Example') out.example = line.trim();
  }
  return out;
}

async function select(key) {
  current = key;
  location.hash = key;
  renderSidebar();
  const main = document.getElementById('main');
  main.replaceChildren(h('p', { class: 'muted' }, 'Loading…'));
  const info = infoCache[key] || (infoCache[key] = parseInfo((await api('/api/info?m=' + encodeURIComponent(key))).text));
  if (current !== key) return;
  const formCard = h('section', { class: 'card', id: 'formcard' }, buildForm(key));
  main.replaceChildren(
    h('section', { class: 'card' },
      h('h2', {}, info.title),
      h('ul', { class: 'rules' }, info.rules.map(r => h('li', {}, r))),
      h('details', {}, h('summary', {}, 'Inputs, as documented by the program'),
        h('pre', { class: 'out' }, info.inputs.join('\n') + (info.example ? '\n\nExample:\n  ' + info.example : '')))),
    formCard,
    h('div', { id: 'result' }));
}

/* ---------- form ---------- */
function buildForm(key) {
  const spec = FORMS[key];
  const st = formState[key] || (formState[key] = initialState(spec));
  // novalidate: the executable is the only validator, so its error message is always shown.
  const form = h('form', { novalidate: true, onsubmit: e => { e.preventDefault(); run(key); } });
  const redraw = () => document.getElementById('formcard').replaceChildren(buildForm(key));

  const fieldsRow = h('div', { class: 'row' });
  for (const f of spec.fields) {
    if (f.showIf && !f.showIf(st.values)) continue;
    fieldsRow.append(renderField(f, st, redraw));
  }
  const modeRow = h('div', { class: 'row' },
    h('div', { class: 'field' }, h('label', {}, 'Mode'),
      h('select', { onchange: e => { st.mode = e.target.value; } },
        h('option', { value: 'offline', selected: st.mode === 'offline' ? 'selected' : null }, 'offline'),
        h('option', { value: 'online', selected: st.mode === 'online' ? 'selected' : null }, 'online (not available yet: runs offline)')),
      h('span', { class: 'help' }, 'Offline: one person enters every participant\'s input.')),
    h('div', { class: 'field' }, h('label', {}, 'Label (optional)'),
      h('input', { type: 'text', value: st.name, placeholder: 'e.g. Demo', oninput: e => { st.name = e.target.value; } })));

  form.append(fieldsRow, modeRow);
  if (spec.example) {
    const forced = spec.jsonWhen && spec.jsonWhen(st.values);
    const box = h('details', { open: forced || st.useJson },
      h('summary', {}, forced ? 'Inputs as JSON' : 'Advanced: inputs as JSON (same as --input FILE)'),
      h('p', { class: 'help' }, spec.exampleNote || 'Edit the example or paste your own.'),
      forced ? null : h('label', { class: 'check' },
        h('input', { type: 'checkbox', checked: st.useJson, onchange: e => { st.useJson = e.target.checked; } }),
        'Use this JSON instead of the form fields'),
      h('textarea', { spellcheck: 'false', oninput: e => { st.json = e.target.value; } }, st.json));
    form.append(box);
  }
  form.append(h('div', { class: 'actions' },
    h('button', { class: 'run', type: 'submit', id: 'runbtn' }, 'Run'),
    h('button', { class: 'link', type: 'button', onclick: () => { formState[key] = initialState(spec); redraw(); } }, 'Reset to defaults')));
  return form;
}

// Fields shown only under a condition get their own slot ('bids@2'), because
// cost-sharing has a preset 'bids' field and a custom 'bids' field.
const fieldId = (fields, f) => f.showIf ? f.key + '@' + fields.indexOf(f) : f.key;

function initialState(spec) {
  const values = {};
  for (const f of spec.fields) {
    if (f.type === 'slots') values[f.key] = f.def.slice();
    else if (f.type === 'check') values[f.key] = false;
    else values[fieldId(spec.fields, f)] = f.def;
  }
  return { values, mode: 'offline', name: '', useJson: false, json: spec.example || '' };
}

function renderField(f, st, redraw) {
  const spec = FORMS[current].fields;
  const id = fieldId(spec, f);
  if (f.type === 'slots') {
    const vals = st.values[f.key];
    const boxes = vals.map((v, i) => {
      const slot = h('div', { class: 'slot' + (v === null ? ' abstained' : '') },
        h('div', { class: 'who' }, f.n > 1 ? `${f.who} ${i}` : f.who),
        h('input', { type: 'number', min: 0, max: f.max, step: 1, value: v === null ? '' : v,
          disabled: v === null, 'aria-label': `${f.who} ${i}`,
          oninput: e => { vals[i] = e.target.value === '' ? '' : Number(e.target.value); } }),
        f.abstain ? h('label', { class: 'abst' },
          h('input', { type: 'checkbox', checked: v === null,
            onchange: e => { vals[i] = e.target.checked ? null : 0; redraw(); } }), 'abstain') : null);
      return slot;
    });
    return h('div', { class: 'field wide' }, h('span', { class: 'slots-label' }, f.label),
      h('div', { class: 'slots' }, boxes), f.help ? h('span', { class: 'help' }, f.help) : null);
  }
  if (f.type === 'check') {
    return h('div', { class: 'field wide' }, h('label', { class: 'check' },
      h('input', { type: 'checkbox', checked: st.values[f.key], onchange: e => { st.values[f.key] = e.target.checked; } }), f.label));
  }
  if (f.type === 'select') {
    return h('div', { class: 'field' }, h('label', {}, f.label),
      h('select', { onchange: e => { st.values[f.key] = e.target.value; redraw(); } },
        f.choices.map(([v, label]) => h('option', { value: v, selected: st.values[f.key] === v ? 'selected' : null }, label))),
      f.help ? h('span', { class: 'help' }, f.help) : null);
  }
  return h('div', { class: 'field' + (f.type === 'text' ? ' wide' : '') }, h('label', {}, f.label),
    h('input', { type: f.type === 'number' ? 'number' : 'text', value: st.values[id] ?? '', min: f.type === 'number' ? 0 : null,
      oninput: e => { st.values[id] = e.target.value; } }),
    f.help ? h('span', { class: 'help' }, f.help) : null);
}

function collect(key) {
  const spec = FORMS[key];
  const st = formState[key];
  const options = {}, flags = [];
  const json = spec.jsonWhen && spec.jsonWhen(st.values) ? true : st.useJson;
  if (!json) {
    for (const f of spec.fields) {
      if (f.showIf && !f.showIf(st.values)) continue;
      const id = fieldId(spec.fields, f);
      if (f.type === 'slots') options[f.key] = st.values[f.key].map(v => v === null ? '-' : String(v)).join(',');
      else if (f.type === 'check') { if (st.values[f.key]) flags.push(f.key); }
      else if (f.type === 'select') { if (st.values[f.key]) options[f.key] = st.values[f.key]; }
      else options[f.key] = String(st.values[id] ?? '');
    }
  }
  return { mechanism: key, mode: st.mode, name: st.name, options, flags, input_json: json ? st.json : '' };
}

/* ---------- run and render ---------- */
async function run(key) {
  const btn = document.getElementById('runbtn');
  const out = document.getElementById('result');
  btn.disabled = true; btn.textContent = 'Running…';
  try {
    const res = await api('/api/run', collect(key));
    if (current === key) out.replaceChildren(renderResult(key, res));
  } catch (e) {
    out.replaceChildren(h('section', { class: 'card' }, h('div', { class: 'error' }, e.message)));
  } finally {
    btn.disabled = false; btn.textContent = 'Run';
  }
}

const quote = a => /^[\w.,:/@=+-]+$/.test(a) ? a : `"${a.replace(/(["\\$`])/g, '\\$1')}"`;
const show = v => v === null || v === undefined ? '—' : String(v);
const bid = v => v === null ? 'abstained' : String(v);
const sum = xs => xs.reduce((a, b) => a + b, 0);
const ordinal = n => ['no slot', 'second slot (1 click)', 'top slot (2 clicks)'][n] ?? `${n} clicks`;

// Each view returns { headline, columns, rows: [{ hl, cells }], facts: [[label, value]] }.
const VIEWS = {
  'sealed': r => ({
    headline: r.winner === null || r.admitted_bids.every(b => b === null) ? 'No admitted bids: nothing is sold'
      : `Bidder ${r.winner} wins and pays ${r.price} (second-highest bid)`,
    columns: ['Bidder', 'Admitted bid', 'Balance'],
    rows: r.admitted_bids.map((b, i) => ({ hl: i === r.winner && b !== null, cells: [`Bidder ${i}`, bid(b), r.bidder_balances[i]] })),
    facts: [['Seller balance', r.seller_balance], ['Total money', sum(r.bidder_balances) + r.seller_balance],
            ['Command slots executed', r.command_slots], ['Clock', r.clock]] }),
  'vickrey': r => ({
    headline: `Bidder ${r.winner} wins and pays ${r.price} (critical price)`,
    columns: ['Bidder', 'Bid', 'Outcome'],
    rows: r.bids.map((b, i) => ({ hl: i === r.winner, cells: [`Bidder ${i}`, b, i === r.winner ? `wins, pays ${r.price}` : '—'] })),
    facts: [] }),
  'procurement': r => ({
    headline: r.winner === null ? 'No supplier: nothing is bought' : `Supplier ${r.winner} wins and is paid ${r.payment}`,
    columns: ['Supplier', 'Reported cost', 'Balance'],
    rows: r.costs.map((c, i) => ({ hl: i === r.winner, cells: [`Supplier ${i}`, bid(c), r.supplier_balances[i]] })),
    facts: [['Buyer balance', r.buyer_balance], ['Payment', show(r.payment)]] }),
  'sponsored': r => ({
    headline: `Platform revenue ${r.platform}`,
    columns: ['Advertiser', 'Value per click', 'Slot', 'VCG charge', ...(r.gsp_charges ? ['GSP charge (comparison)'] : []), 'Wallet'],
    rows: r.values.map((v, i) => ({ hl: r.clicks[i] === 2, cells: [`Advertiser ${i}`, bid(v), ordinal(r.clicks[i]), r.charges[i],
      ...(r.gsp_charges ? [r.gsp_charges[i]] : []), r.wallets[i]] })),
    facts: [['Platform', r.platform], ['Total money', sum(r.wallets) + r.platform]] }),
  'combinatorial': r => ({
    headline: `Reported welfare ${r.welfare}`,
    columns: ['Bidder', 'Receives', 'Pays'],
    rows: r.bundles.map((b, i) => ({ hl: b.length > 0, cells: [`Bidder ${i}`, b.length ? 'items ' + b.join(', ') : 'nothing', r.payments[i]] })),
    facts: [['Bidders', r.bidders], ['Items', r.items], ['Value bound', r.bound],
            ['Assignment', r.assignment.map((b, k) => `item ${k} → ${b === null ? 'nobody' : 'bidder ' + b}`).join(' · ')]] }),
  'cost-sharing': r => ({
    headline: r.served.length ? `Served: ${r.served.join(', ')}` : 'Nobody is served',
    columns: ['Participant', 'Bid', 'Served', 'Pays'],
    rows: r.bids.map((b, i) => ({ hl: r.served.includes(i), cells: [`Participant ${i}`, bid(b), r.served.includes(i) ? 'yes' : 'no', r.payments[i]] })),
    facts: [['Cost of the used resources', r.total_cost], ['Participants', r.participants], ['Resources', r.resources], ['Bid bound', r.bound]] }),
  'bandwidth': r => ({
    headline: `Revenue ${r.revenue}`,
    columns: ['Client', 'Bid', 'Share', 'Pays', 'Utility', 'Wallet'],
    rows: r.bids.map((b, i) => ({ hl: false, cells: [`Client ${i}`, bid(b), r.shares[i], r.payments[i], r.utilities[i], r.wallets[i]] })),
    facts: [['Total money', sum(r.wallets) + r.revenue]] }),
  'public-project': r => ({
    headline: r.build ? 'The project is built (cost 4)' : 'The project is not built',
    columns: ['Resident', 'Reported value', 'Charge', 'Balance'],
    rows: r.values.map((v, i) => ({ hl: r.charges[i] > 0, cells: [`Resident ${i}`, bid(v), r.charges[i], r.resident_balances[i]] })),
    facts: [['Sponsor subsidy', r.subsidy], ['Sponsor balance', r.sponsor_balance], ['Operator balance', r.operator_balance]] }),
  'bilateral': r => ({
    headline: r.trade ? 'Trade at price 2' : 'No trade',
    columns: ['Trader', 'Reported value', 'Money', 'Items'],
    rows: [{ hl: r.trade, cells: ['Buyer', bid(r.buyer), r.buyer_money, r.buyer_items] },
           { hl: r.trade, cells: ['Seller', bid(r.seller), r.seller_money, r.seller_items] }],
    facts: [] }),
  'posted-price': r => ({
    headline: r.trade ? 'Trade at the posted price of 2' : 'No trade',
    columns: ['Trader', 'Value / cost', 'Recommended choice', 'Utility'],
    rows: [{ hl: r.trade, cells: ['Buyer', r.value, r.buyer_accepts ? 'accept' : 'reject', r.utilities[0]] },
           { hl: r.trade, cells: ['Seller', r.cost, r.seller_accepts ? 'accept' : 'reject', r.utilities[1]] }],
    facts: [] }),
};

function renderResult(key, res) {
  const cmd = h('div', { class: 'cmd' }, '$ ' + res.command.map(quote).join(' '));
  if (!res.json) {
    return h('section', { class: 'card' }, h('h3', {}, 'The program rejected the input'), cmd,
      h('div', { class: 'error' }, res.error || res.stderr || 'unknown error'));
  }
  const j = res.json;
  let view;
  try { view = VIEWS[key](j.result); } catch (e) { view = null; }
  const check = j.consistency_check;
  const proved = j.guarantees.filter(g => g.kind === 'proved');
  const limits = j.guarantees.filter(g => g.kind !== 'proved');
  const glist = (gs, cls, icon) => h('ul', { class: 'guarantees' }, gs.map(g => h('li', { class: cls },
    h('span', { class: 'icon' }, icon), h('span', {}, g.text),
    h('div', { class: 'thms' }, g.theorems.map(t => h('span', { class: 'thm', title: t }, t.split('.').slice(-1)[0]))))));
  return h('div', {},
    h('section', { class: 'card' },
      h('h3', {}, 'Result' + (j.name ? ` · ${j.name}` : '') + ` · ${j.mode}` + (j.requested_mode !== j.mode ? ` (requested ${j.requested_mode})` : '')),
      view ? [
        h('p', { class: 'headline' }, view.headline),
        h('table', {}, h('thead', {}, h('tr', {}, view.columns.map(c => h('th', {}, c)))),
          h('tbody', {}, view.rows.map(r => h('tr', { class: r.hl ? 'hl' : null }, r.cells.map(c => h('td', {}, show(c))))))),
        view.facts.length ? h('div', { class: 'facts' }, view.facts.map(([k, v]) =>
          h('div', { class: 'fact' }, h('span', { class: 'k' }, k), h('span', { class: 'v' }, show(v))))) : null,
      ] : h('p', { class: 'muted' }, 'No view for this result; see the program output below.'),
      h('p', {}, h('span', { class: 'badge ' + (check.passed ? 'ok' : 'bad') },
        check.passed ? '✓ run-time check passed' : '✗ run-time check FAILED'), ' ', h('span', { class: 'muted' }, check.check)),
      res.stderr ? h('p', { class: 'muted' }, 'Note from the program: ' + res.stderr) : null),
    h('section', { class: 'card' },
      h('h3', {}, 'Proved in Lean for this code'), glist(proved, 'proved', '✓'),
      limits.length ? [h('h3', {}, 'Proved limits'), glist(limits, 'limit', '!')] : null,
      h('p', { class: 'help' }, j.not_proved)),
    h('section', { class: 'card' },
      h('h3', {}, "The executable's own output"),
      h('p', { class: 'help' }, 'Printed by the verified executable itself, for comparison with the view above (which this unverified page renders).'),
      cmd, h('pre', { class: 'out' }, res.text),
      h('details', {}, h('summary', {}, 'JSON output'), h('pre', { class: 'out' }, JSON.stringify(j, null, 2)))));
}

/* ---------- start ---------- */
(async function start() {
  try {
    META = await api('/api/meta');
  } catch (e) {
    document.getElementById('main').replaceChildren(h('div', { class: 'error' }, 'Cannot reach the local server: ' + e.message));
    return;
  }
  document.getElementById('version').textContent = META.version;
  const hash = document.getElementById('hash');
  hash.textContent = 'sha256 ' + META.sha256.slice(0, 12) + '…';
  hash.title = `SHA-256 of ${META.binary}, computed by the web server:\n${META.sha256}`;
  const fromHash = location.hash.slice(1);
  select(META.mechanisms.some(m => m.key === fromHash) ? fromHash : META.mechanisms[0].key);
})();
