// keep: Multi-participant auctions: the host's pages. UNVERIFIED PLUMBING.
// biome-ignore lint/suspicious/noRedundantUseStrict: keep: loaded as a classic browser script, not a module.
'use strict';

const STORE = 'dovetail-lan-auctions';
const mine = () => { try { return JSON.parse(localStorage.getItem(STORE)) || []; } catch (e) { return []; } };
const remember = entry => localStorage.setItem(STORE, JSON.stringify([entry, ...mine()].slice(0, 50)));
const main = () => document.getElementById('main');
const KEY = 'dovetail-host-key';
(function takeKey() {
  const key = new URLSearchParams(location.search).get('key');
  if (key) {
    localStorage.setItem(KEY, key);
    history.replaceState(null, '', location.pathname);
  }
})();

async function home(meta) {
  let game = meta.games[0].key;
  const seatsOf = key => meta.games.find(g => g.key === key).seats.join(', ');
  const who = h('p', { class: 'help' }, `Participants: ${seatsOf(game)}`);
  const name = h('input', { type: 'text', placeholder: 'e.g. Friday demo', maxlength: 100 });
  const err = h('div');
  const form = h('form', { onsubmit: async e => {
      e.preventDefault();
      err.replaceChildren();
      try {
        const res = await api('/api/auctions', { game, name: name.value, key: localStorage.getItem(KEY) || '' });
        const g = meta.games.find(x => x.key === game);
        remember({ id: res.id, host: res.host, title: g.title, name: name.value, created: Date.now() });
        location.href = res.host;
      } catch (e2) { err.replaceChildren(h('div', { class: 'error' }, e2.message)); }
    } },
    h('div', { class: 'row' },
      h('div', { class: 'field' }, h('label', {}, 'Auction'),
        h('select', { onchange: e => { game = e.target.value; who.textContent = `Participants: ${seatsOf(game)}`; } },
          meta.games.map(g => h('option', { value: g.key }, `${g.title} (${g.seats.length} participants)`))),
        who),
      h('div', { class: 'field' }, h('label', {}, 'Label (optional)'), name)),
    h('div', { class: 'actions' }, h('button', { class: 'run', type: 'submit' }, 'Create auction')),
    err);

  const list = h('div', {}, h('p', { class: 'muted' }, 'None yet.'));
  const noKey = meta.host_key_required && !localStorage.getItem(KEY);
  main().replaceChildren(
    h('section', { class: 'card' }, h('h2', {}, 'New auction'),
      noKey ? h('div', { class: 'error' }, 'Only the host can create auctions on this server. If you are the host, ' +
        'open the host link that the server printed when it started. If you are a participant, use the private link ' +
        'the host sent you.') : form),
    h('section', { class: 'card' }, h('h2', {}, 'Your auctions'),
      h('p', { class: 'help' }, 'Auctions created in this browser. The server keeps them in memory only: they are lost when it stops.'),
      list));

  const entries = mine();
  if (!entries.length) return;
  const rows = await Promise.all(entries.map(async x => {
    let status = 'lost (the server was restarted)';
    try { const a = await api(`/api${x.host}`); status = `${a.status} · ${a.submitted} of ${a.total} submitted`; } catch (e) { status = 'lost (the server was restarted)'; }
    return h('tr', {}, h('td', {}, h('a', { href: x.host }, x.title)), h('td', {}, x.name || '—'),
      h('td', {}, new Date(x.created).toLocaleTimeString()), h('td', {}, status));
  }));
  list.replaceChildren(h('table', {},
    h('thead', {}, h('tr', {}, ['Auction', 'Label', 'Created', 'Status'].map(t => h('th', {}, t)))),
    h('tbody', {}, rows)),
    h('div', { class: 'actions' }, h('button', { class: 'link', onclick: () => { localStorage.removeItem(STORE); home(meta); } },
      'Forget this list')));
}

function copyButton(text) {
  const b = h('button', { class: 'small', type: 'button', onclick: async () => {
    try { await navigator.clipboard.writeText(text); b.textContent = 'Copied'; }
    catch (e) { b.textContent = 'Copy failed'; }
    setTimeout(() => { b.textContent = 'Copy link'; }, 1500);
  } }, 'Copy link');
  return b;
}

let online = false;

function dashboard() {
  const token = location.pathname.split('/')[2];
  const card = h('section', { class: 'card' }, h('p', { class: 'muted' }, 'Loading…'));
  const result = h('div');
  main().replaceChildren(card, result);
  let refresh = null;
  const draw = a => {
    const open = a.status === 'open';
    card.replaceChildren(
      h('p', {}, h('a', { href: '/' }, '← All auctions')),
      h('h2', {}, a.title + (a.name ? ` · ${a.name}` : '')),
      statusLine(a),
      open ? h('p', { class: 'help' }, `Send each participant their own link${online ? ' (copy it and send it by ' +
        'chat or email)' : '; for this demo, open each link in a separate browser window'}. Bids stay hidden until the auction ends; then everyone sees all of them.`) : null,
      seatTable(a, open ? {
        head: [h('th', {}, 'Private link')],
        cells: s => [h('td', { class: 'link-cell' },
          h('a', { href: s.link, target: '_blank', rel: 'noopener' }, 'open'), ' ', copyButton(location.origin + s.link))],
      } : null),
      open ? h('div', { class: 'actions' }, h('button', { class: 'danger', type: 'button', onclick: async () => {
        if (!confirm('Cancel this auction? It will have no result.')) return;
        try { await api(`/api/host/${token}/cancel`, {}); } catch (e) { alert(e.message); }
        draw.last = null; refresh();
      } }, 'Cancel auction')) : null);
    result.replaceChildren(a.status === 'closed' || a.status === 'failed' ? renderResult(a) : '');
  };
  refresh = poll(async () => {
    try {
      const a = await api(`/api/host/${token}`);
      // keep: redraw only when something changed, so the copy buttons keep their feedback.
      const key = JSON.stringify([a.status, a.seats.map(s => s.submitted)]);
      if (key !== draw.last) { draw.last = key; draw(a); }
      return a;
    }
    catch (e) { card.replaceChildren(h('div', { class: 'error' }, e.message === 'unknown link'
      ? 'Unknown auction: the link is wrong, or the server was restarted (auctions are kept in memory only).' : e.message));
      return { status: 'gone' }; }
  });
}

(async function start() {
  const meta = await showMeta();
  online = meta.where === 'online';
  if (online) {
    document.getElementById('where').textContent = 'This server is reachable on the internet through a Cloudflare ' +
      'tunnel (HTTPS): send each participant their link by any channel, and they open it on their own device.';
  }
  if (location.pathname.startsWith('/host/')) dashboard(); else home(meta);
})();
