// keep: Multi-participant auctions: a participant's private page. UNVERIFIED PLUMBING.
// biome-ignore lint/suspicious/noRedundantUseStrict: keep: loaded as a classic browser script, not a module.
'use strict';

const token = location.pathname.split('/')[2];
const main = document.getElementById('main');

/** The rules section of `dovetail-auctions info`, as the program prints it. */
function rulesOf(text) {
  const out = [];
  let inRules = false;
  for (const line of text.split('\n')) {
    if (/^\S.*:$/.test(line)) { inRules = line === 'Rules:'; continue; }
    if (inRules && line.trim()) out.push(line.trim());
  }
  return { title: text.split('\n')[0], rules: out };
}

let refresh = null;
let draft = '';

function bidForm(a) {
  const you = a.you;
  const input = h('input', { type: 'number', min: 0, max: you.max, step: 1, value: draft, required: true,
    oninput: e => { draft = e.target.value; } });
  const err = h('div');
  const send = async value => {
    err.replaceChildren();
    const what = value === null ? 'abstain' : `submit ${value}`;
    if (!confirm(`Really ${what}? It is final: you cannot change it.`)) return;
    try { await api(`/api/bid/${token}`, { value }); refresh(); }
    catch (e) { err.replaceChildren(h('div', { class: 'error' }, e.message)); }
  };
  return h('form', { onsubmit: e => {
      e.preventDefault();
      const v = input.value.trim();
      if (!/^\d+$/.test(v)) { err.replaceChildren(h('div', { class: 'error' }, `Enter a whole number from 0 to ${you.max}.`)); return; }
      send(Number(v));
    } },
    h('div', { class: 'row' }, h('div', { class: 'field' },
      h('label', {}, `Your ${you.noun} (0 to ${you.max})`), input,
      h('span', { class: 'help' }, 'Nobody else sees it until the auction ends. Then all inputs are shown to everyone.'))),
    h('div', { class: 'actions' },
      h('button', { class: 'run', type: 'submit' }, 'Submit'),
      you.abstain ? h('button', { class: 'link', type: 'button', onclick: () => send(null) }, 'Abstain instead') : null),
    err);
}

function draw(a) {
  const you = a.you;
  const info = rulesOf(a.rules);
  const parts = [
    h('section', { class: 'card' },
      h('p', { class: 'muted' }, info.title),
      h('h2', {}, `You are ${you.label}${a.name ? ` · ${a.name}` : ''}`),
      statusLine(a),
      a.status === 'open' && !you.submitted ? bidForm(a) : null,
      you.submitted ? h('p', { class: 'mine' }, `Your ${you.noun}: `, h('strong', {}, shown(you.value)), ' (final)') : null,
      a.status === 'cancelled' && !you.submitted ? h('p', {}, 'The host cancelled the auction before you submitted.') : null,
      h('details', {}, h('summary', {}, 'Rules, as the program states them'),
        h('ul', { class: 'rules' }, info.rules.map(r => h('li', {}, r))))),
  ];
  if (a.status !== 'open' || you.submitted) {
    parts.push(h('section', { class: 'card' }, h('h3', {}, 'Participants'), seatTable(a)));
  }
  if (a.status === 'closed' || a.status === 'failed') parts.push(renderResult(a));
  main.replaceChildren(...parts);
}

(async function start() {
  await showMeta();
  refresh = poll(async () => {
    try {
      const a = await api(`/api/bid/${token}`);
      // keep: redraw only when something changed, so typing is not interrupted.
      const key = JSON.stringify([a.status, a.submitted, a.you.submitted]);
      if (key !== draw.last) { draw.last = key; draw(a); }
      return a;
    } catch (e) {
      main.replaceChildren(h('div', { class: 'error' }, e.message === 'unknown link'
        ? 'Unknown link: it is wrong, or the server was restarted (auctions are kept in memory only).' : e.message));
      return { status: 'gone' };
    }
  });
})();
