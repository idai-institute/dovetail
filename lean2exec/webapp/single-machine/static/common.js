// keep: Multi-participant auctions: shared helpers. UNVERIFIED PLUMBING.
// These pages only send bids to the server and display what the dovetail-auctions
// executable printed. They never compute a result, and never insert HTML: text only.
// biome-ignore lint/suspicious/noRedundantUseStrict: keep: loaded as a classic browser script, not a module.
'use strict';

function h(tag, attrs, ...children) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k === 'class') el.className = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (k === 'value' || k === 'disabled') el[k] = v;
    else el.setAttribute(k, v === true ? '' : v);
  }
  for (const c of children.flat()) {
    if (c === null || c === undefined || c === false) continue;
    el.append(c instanceof Node ? c : document.createTextNode(String(c)));
  }
  return el;
}

async function api(path, body) {
  const res = await fetch(path, body ? { method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(body) } : {});
  const data = await res.json().catch(() => ({ error: res.statusText }));
  if (!res.ok) throw new Error(data.error || res.statusText);
  return data;
}

async function showMeta() {
  try {
    const meta = await api('/api/meta');
    document.getElementById('version').textContent = meta.version;
    const hash = document.getElementById('hash');
    hash.textContent = `sha256 ${meta.sha256.slice(0, 12)}…`;
    hash.title = `SHA-256 of ${meta.binary}, computed by this server:\n${meta.sha256}`;
    return meta;
  } catch (e) {
    document.getElementById('main').replaceChildren(h('div', { class: 'error' }, `Cannot reach the server: ${e.message}`));
    throw e;
  }
}

const STATUS = {
  open: 'Open: waiting for bids',
  running: 'All bids are in: the executable is computing the result',
  closed: 'Closed: the result is below',
  failed: 'Failed: the executable rejected the inputs',
  cancelled: 'Cancelled by the host: there is no result',
};
const shown = v => v === null || v === undefined ? 'abstained' : String(v);
const quote = a => /^[\w.,:/@=+-]+$/.test(a) ? a : `"${a.replace(/(["\\$`])/g, '\\$1')}"`;

function statusLine(a) {
  return h('p', { class: `status ${a.status}` }, h('strong', {}, STATUS[a.status] || a.status),
    a.status === 'open' ? ` · ${a.submitted} of ${a.total} submitted` : null);
}

function seatTable(a, extra) {
  const ended = a.status === 'closed' || a.status === 'failed';
  return h('table', {},
    h('thead', {}, h('tr', {}, h('th', {}, 'Participant'), h('th', {}, 'Status'),
      ended ? h('th', {}, 'Input') : null, ...(extra ? extra.head : []))),
    h('tbody', {}, a.seats.map((s, i) => h('tr', { class: s.submitted && !ended ? 'done' : null },
      h('td', {}, s.label), h('td', {}, s.submitted ? '✓ submitted' : 'waiting…'),
      ended ? h('td', {}, shown(s.value)) : null, ...(extra ? extra.cells(s, i) : [])))));
}

function renderResult(a) {
  const r = a.result || {};
  const cmd = r.command ? h('div', { class: 'cmd' }, `$ ${r.command.map(quote).join(' ')}`) : null;
  if (a.status === 'failed') {
    return h('section', { class: 'card' }, h('h3', {}, 'No result'), cmd,
      h('div', { class: 'error' }, r.error || r.stderr || 'the executable failed'));
  }
  const check = r.json?.consistency_check;
  return h('section', { class: 'card' },
    h('h3', {}, 'Result, as printed by the verified executable'),
    check ? h('p', {}, h('span', { class: `badge ${check.passed ? 'ok' : 'bad'}` },
      check.passed ? '✓ run-time check passed' : '✗ run-time check FAILED')) : null,
    h('pre', { class: 'out result' }, r.text || ''),
    h('h3', {}, 'Check it yourself'),
    h('p', { class: 'help' }, 'This page and its server are not verified. Run the same command on a ' +
      'dovetail-auctions whose hash you checked (see lean2exec/README.md): it must print the same result.'),
    cmd,
    r.json ? h('details', {}, h('summary', {}, 'JSON output'), h('pre', { class: 'out' }, JSON.stringify(r.json, null, 2))) : null);
}

/** Polls `load` every 1.5 s while the auction can still change. */
function poll(load) {
  let timer = null;
  const tick = async () => {
    clearTimeout(timer);
    let a = null;
    try { a = await load(); } catch (e) { a = null; }
    if (!a || a.status === 'open' || a.status === 'running') timer = setTimeout(tick, 1500);
  };
  tick();
  return tick;
}
