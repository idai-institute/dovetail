import { executionInfo, runAuction } from './execution.js';

const $ = (selector) => document.querySelector(selector);
$('#runtime-label').textContent = executionInfo.label;
$('#execution-hint').textContent = executionInfo.hint;
$('#proof-boundary').textContent = executionInfo.boundary;

const presets = {
  truthful: { values: [3, 1, 2, 0], bids: [3, 1, 2, 0] },
  tie: { values: [2, 2, 1, 0], bids: [2, 2, 1, 0] },
  overbid: { values: [1, 3, 2, 0], bids: [3, 2, 2, 0] },
  invalid: { values: [3, 1, 2, 0], bids: [4, 1, 2, 0] },
};
let lastRun = null;
let cursor = 0;
let timer = null;

for (let i = 0; i < 4; i++) {
  const card = document.createElement('div');
  card.className = 'bidder';
  card.innerHTML = `<div class="bidder-heading"><span class="avatar">${i}</span><h3>Bidder ${i}</h3><span>NODE 0${i + 1}</span></div>
    <label class="value-label" for="value-${i}">Private value <select id="value-${i}" name="value-${i}">${[0, 1, 2, 3].map(v => `<option>${v}</option>`).join('')}</select></label>
    <label class="bid-label" for="bid-${i}">Submitted bid <output id="bid-output-${i}" for="bid-${i}">0</output></label>
    <input id="bid-${i}" name="bid-${i}" type="range" min="0" max="4" step="1" value="0" aria-describedby="strategy-${i}">
    <div class="range-labels" aria-hidden="true"><span>0 credits</span><span>4 = invalid</span></div><p id="strategy-${i}" class="strategy"></p>`;
  $('#bidders').append(card);
  const node = document.createElement('div');
  node.className = 'bidder-node';
  node.dataset.node = String(i + 1);
  node.innerHTML = `<span class="avatar">${i}</span><strong>Bidder ${i}</strong><small>Ready</small>`;
  $('#network-bidders').append(node);
}

function inputs() {
  return {
    bids: Array.from({ length: 4 }, (_, i) => Number($(`#bid-${i}`).value)),
    values: Array.from({ length: 4 }, (_, i) => Number($(`#value-${i}`).value)),
  };
}

function updateStrategies() {
  const { bids, values } = inputs();
  bids.forEach((bid, i) => {
    $(`#bid-output-${i}`).value = bid;
    const label = $(`#strategy-${i}`);
    label.textContent = bid > 3 ? 'Outside the allowed bid range' : bid === values[i] ? 'Truthful bid' : bid > values[i] ? 'Bidding above private value' : 'Bidding below private value';
    label.classList.toggle('warning', bid > 3 || bid > values[i]);
  });
}

function preset(name) {
  presets[name].bids.forEach((bid, i) => {
    $(`#bid-${i}`).value = bid;
    $(`#value-${i}`).value = presets[name].values[i];
  });
  updateStrategies();
}

$('#strategies').addEventListener('input', updateStrategies);
for (const button of document.querySelectorAll('[data-preset]')) {
  button.addEventListener('click', () => preset(button.dataset.preset));
}
$('#truthful').addEventListener('click', () => {
  inputs().values.forEach((value, i) => { $(`#bid-${i}`).value = value; });
  updateStrategies();
});

const nodeName = (node) => node === 0 ? 'Auctioneer' : `Bidder ${node - 1}`;
const outcomeText = (encoded) => encoded === 16 ? 'auction aborted' : `bidder ${Math.floor(encoded / 4)} wins, price ${encoded % 4}`;

function eventText(event) {
  const who = nodeName(event.node);
  switch (event.kind) {
    case 'hello': return `${who} connected`;
    case 'sent': return event.channel < 4 ? `${who} sent bid ${event.value} → auctioneer` : `Auctioneer sent settlement → bidder ${event.channel - 10}: ${outcomeText(event.value)}`;
    case 'delivered': return event.channel < 4 ? `Auctioneer received bid ${event.value} from ${nodeName(event.sender).toLowerCase()}` : `${who} received settlement: ${outcomeText(event.value)}`;
    case 'emitted': return `Auctioneer published: ${outcomeText(event.value)}`;
    case 'complete': return `${who} returned: ${outcomeText(event.status.value)}`;
    default: return `${who}: ${event.kind}`;
  }
}

function pause() {
  clearInterval(timer);
  timer = null;
  $('#play').textContent = 'Play replay';
}

function nextEvent() {
  if (!lastRun || cursor >= lastRun.trace.events.length) return;
  const event = lastRun.trace.events[cursor++];
  for (const node of document.querySelectorAll('[data-node]')) node.classList.remove('active');
  const node = $(`[data-node="${event.node}"]`);
  node.classList.add('active');
  node.querySelector('small').textContent = event.kind === 'complete' ? (event.status.value === 16 ? 'Aborted' : 'Returned') : event.kind === 'hello' ? 'Connected' : event.kind === 'sent' ? 'Message sent' : event.kind === 'delivered' ? 'Message received' : 'Result published';
  const item = document.createElement('li');
  const number = document.createElement('span');
  number.textContent = String(cursor).padStart(2, '0');
  item.append(number, document.createTextNode(eventText(event)));
  $('#events').append(item);
  $('#events').scrollTop = $('#events').scrollHeight;
  $('#event-count').textContent = `${cursor} / ${lastRun.trace.events.length} events`;
  if (cursor === lastRun.trace.events.length) {
    pause();
    $('#play').disabled = true;
    $('#step').disabled = true;
    $('#run-status').textContent = 'Execution complete · replay finished';
    for (const node of document.querySelectorAll('[data-node]')) node.classList.remove('active');
  }
}

function play() {
  if (!lastRun || timer || cursor >= lastRun.trace.events.length) return;
  $('#play').textContent = 'Pause replay';
  $('#run-status').textContent = 'Execution complete · replaying trace';
  timer = setInterval(nextEvent, 220);
}

function resetReplay() {
  pause();
  cursor = 0;
  $('#events').replaceChildren();
  for (const node of document.querySelectorAll('[data-node]')) {
    node.classList.remove('active');
    node.querySelector('small').textContent = 'Ready';
  }
  $('#event-count').textContent = `0 / ${lastRun.trace.events.length} events`;
  $('#play').disabled = false;
  $('#step').disabled = false;
  $('#run-status').textContent = 'Execution complete · replay ready';
}

function showResult(result) {
  const { winner, price, utilities, status } = result.settlement;
  $('#result').classList.toggle('aborted', status === 'aborted');
  $('#outcome-title').textContent = status === 'aborted' ? 'Invalid bid. Auction aborted.' : `Bidder ${winner} wins for ${price} ${price === 1 ? 'credit' : 'credits'}.`;
  $('#outcome-detail').textContent = status === 'aborted' ? 'All five machines returned abort code 16. No settlement was emitted.' : `Recorded bids: ${result.bids.join(', ')}. The winning bidder’s private value is ${result.values[winner]}; their utility is ${result.values[winner]} − ${price} = ${utilities[winner]}.`;
  $('#utilities').replaceChildren();
  utilities.forEach((utility, i) => {
    const card = document.createElement('div');
    card.className = `utility${i === winner ? ' winner' : ''}${utility < 0 ? ' negative' : ''}`;
    const name = document.createElement('span');
    name.textContent = `BIDDER ${i}`;
    const value = document.createElement('strong');
    value.textContent = status === 'aborted' ? '—' : utility > 0 ? `+${utility}` : String(utility);
    const caption = document.createElement('small');
    caption.textContent = status === 'aborted' ? 'no settlement' : 'utility';
    card.append(name, value, caption);
    $('#utilities').append(card);
  });
}

$('#play').addEventListener('click', () => timer ? pause() : play());
$('#step').addEventListener('click', () => { pause(); nextEvent(); });
$('#replay').addEventListener('click', () => { resetReplay(); if (!matchMedia('(prefers-reduced-motion: reduce)').matches) play(); });
$('#download').addEventListener('click', () => {
  if (!lastRun) return;
  const url = URL.createObjectURL(new Blob([JSON.stringify(lastRun, null, 2)], { type: 'application/json' }));
  const link = document.createElement('a');
  link.href = url; link.download = 'dovetail-auction-trace.json'; link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
});

$('#auction-form').addEventListener('submit', async event => {
  event.preventDefault();
  pause();
  $('#error').hidden = true;
  for (const button of document.querySelectorAll('button')) button.disabled = true;
  $('#strategies').disabled = true;
  $('#run-status').textContent = 'Running the Rust auction…';
  try {
    const result = await runAuction(inputs());
    lastRun = result;
    showResult(result);
    resetReplay();
    if (!matchMedia('(prefers-reduced-motion: reduce)').matches) play();
  } catch (error) {
    $('#error').textContent = error.message;
    $('#error').hidden = false;
    $('#run-status').textContent = 'Run failed';
  } finally {
    $('#strategies').disabled = false;
    for (const button of document.querySelectorAll('#auction-form button')) button.disabled = false;
    $('#replay').disabled = !lastRun;
    $('#download').disabled = !lastRun;
  }
});

preset('truthful');
