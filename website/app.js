import {decisions, dropped} from './data.js';
import {ledger, coalition, participation, auctionParticipation, accounting, adaptive, retained} from './models.mjs';
const $ = s => document.querySelector(s);
const escapeHtml = s => String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const state = {lab:'ledger', price:2, swap:false, baseline:'decline', size:1, benchmark:'zero', participationCase:'abstention', outside:0, claimed:7, burned:1, early:true, resample:false};
const evidence = (path, label='View Lean evidence ↗') => `<button class="text-button" data-source="${escapeHtml(path)}">${label}</button>`;
const result = (pass, title, text, tag='') => `<div class="check ${pass?'pass':'fail'}"><span class="check-icon">${pass?'✓':'×'}</span><div><strong>${title}</strong><p>${text}</p></div><span class="check-tag">${tag || (pass?'PASSES':'FAILS')}</span></div>`;
const configs = {
  ledger:{tag:'R1 / IMPLEMENTED NOW', title:'The sum is right.\nThe payer is wrong.', description:'Four bidders start with 3 each. A bids 3, B bids 2, and A pays the second price. Swap their final accounts: the total stays 12.', controls:()=>`<label class="range-label" for="price">B’s bid / second price <output id="price-value">${state.price}</output></label><input id="price" type="range" min="0" max="2" value="${state.price}"><div class="range-ends"><span>0</span><span>2 units</span></div><label class="switch-row"><span><strong>Swap A & B’s accounts</strong><small>Introduce the wrong-payer mutation</small></span><input id="swap" type="checkbox" role="switch" ${state.swap?'checked':''}></label>`, source:'audits/ThirdOrderAuditChecks.lean', note:'The new named requirement checks both bidder balances and seller receipts against the abstract auction state. This does not verify a real storage service.'},
  coalitions:{tag:'R3 / COVERAGE BOUNDARY', title:'A stronger test can\nraise a false alarm.', description:'The actual Assurance game needs all four players to pledge. The outcome model lets even one player select a funded outcome.', controls:()=>`<label class="field-label" for="baseline">Starting profile</label><select id="baseline"><option value="decline" ${state.baseline==='decline'?'selected':''}>Everyone declines · utility 0</option><option value="join" ${state.baseline==='join'?'selected':''}>Everyone joins · utility 6</option></select><label class="range-label" for="size">Coalition size <output id="size-value">${state.size}</output></label><input id="size" type="range" min="1" max="4" value="${state.size}"><div class="range-ends"><span>1 player</span><span>4 players</span></div>`, source:'Dovetail/Examples/AssuranceCoverage.lean', note:'This browser calculation enumerates pure choices. The production bridge separately covers actual randomized arena attacks with arbitrary retained memory and bounded terminal utility.'},
  participation:{tag:'R9 + GDOC 3 / PARTICIPATION', title:'Change the alternative.\nDoes participation survive?', description:'Compare actual abstention in the subsidized-report witness, or raise the reservation utility in the existing auction while keeping its execution and incentives fixed.', controls:()=>`<label class="field-label" for="participationCase">Example</label><select id="participationCase"><option value="abstention" ${state.participationCase==='abstention'?'selected':''}>Subsidized abstention</option><option value="auction" ${state.participationCase==='auction'?'selected':''}>Auction execution and outside option</option></select>${state.participationCase==='abstention'?`<label class="field-label" for="benchmark">Participation benchmark</label><select id="benchmark"><option value="zero" ${state.benchmark==='zero'?'selected':''}>The fixed benchmark: 0</option><option value="abstain" ${state.benchmark==='abstain'?'selected':''}>The available abstention payoff: 1</option></select>`:`<label class="range-label" for="outside">Reservation utility <output id="outside-value">${state.outside}</output></label><input id="outside" type="range" min="0" max="2" value="${state.outside}"><div class="range-ends"><span>0</span><span>2 units</span></div>`}`, get source(){return state.participationCase==='auction'?'tests/GDocFollowupRegressions.lean':'tests/FinalAuditRegressions.lean'}, note:'A declared reservation utility and an available abstention action are distinct. The auction certificate reads its context’s outside option; the regression changes only that field.'},
  adaptive:{tag:'R4 / EXECUTION HISTORY', title:'A later corruption\ndoes not erase history.', description:'Process 0 is corrupted before round two. Compare a decision it made while honest with garbage emitted after corruption.', controls:()=>`<label class="switch-row"><span><strong>Process 0 decides false in round one</strong><small>Before its corruption; process 1 later decides true</small></span><input id="early" type="checkbox" role="switch" ${state.early?'checked':''}></label>`, source:'Dovetail/Examples/AuditRepairs/AdaptiveAgreement.lean', note:'Both cases are reachable in the checked adaptive runtime. Honest-at-decision agreement is a stronger variant than agreement among forever-correct processes. Neither alone is a full consensus specification.'},
  memory:{tag:'R10 / FIXED-INTERFACE CERTIFICATE', title:'Sample once.\nRemember the bit.', description:'The request requires two uses of the same private fair bit. Fresh sampling preserves each round’s marginal distribution but changes their correlation.', controls:()=>`<label class="switch-row"><span><strong>Resample in round two</strong><small>Replace retained memory with a fresh coin</small></span><input id="resample" type="checkbox" role="switch" ${state.resample?'checked':''}></label>`, source:'Dovetail/Examples/AuditRepairs/RetainedCoin.lean', note:'The controller lift proves equality of original histories and memory laws for scheduled controllers with the fixed initialization law. The certificate checks this example’s two-round output distribution.'},
  accounting:{tag:'R12 / PREVIOUSLY IMPLEMENTED', title:'Every unit has\na place in the equation.', description:'An illustrative accepted block starts with 20 units, adds 6 subsidy and collects 2 fees. Move value between the UTXO set, burns and unclaimed reward.', controls:()=>`<label class="range-label" for="claimed">Coinbase claimed <output id="claimed-value">${state.claimed}</output></label><input id="claimed" type="range" min="0" max="8" value="${state.claimed}"><div class="range-ends"><span>0</span><span>8 units available</span></div><label class="range-label" for="burned">Burned from claimed outputs <output id="burned-value">${state.burned}</output></label><input id="burned" type="range" min="0" max="${state.claimed}" value="${state.burned}">`, source:'Dovetail/Consensus/Bitcoin/Chain.lean', note:'Illustrates connect_accounting in arbitrary units, assuming an accepted block. It does not validate Bitcoin blocks, prove no double spend, or run the chain theorem in your browser.'}
};
function renderLab(name) {
  state.lab = name;
  for (const b of document.querySelectorAll('[data-lab]')) {const selected=b.dataset.lab===name; b.setAttribute('aria-selected',selected); b.tabIndex=selected?0:-1;}
  $('#lab').setAttribute('aria-labelledby',`tab-${name}`);
  const c=configs[name];
  $('#lab').innerHTML=`<div class="lab-copy"><span class="eyebrow">${c.tag}</span><h3>${c.title.replace('\n','<br>')}</h3><p>${c.description}</p><div class="controls">${c.controls()}</div><div class="lab-source">${evidence(c.source)}</div></div><div class="lab-demo"><div class="demo-topline"><span>INTERACTIVE MODEL</span><button class="reset" id="reset-lab">↺ Reset</button></div><div id="visual-area"></div><div id="lab-results" aria-live="polite"></div><p class="scope-note">${c.note}</p></div>`;
  updateLab();
}
function updateLab() {
  let visual='';
  let checks='';
  if (state.lab==='ledger') {
    const m=ledger(state.price,state.swap); $('#price-value').value=state.price;
    visual=`<div class="ledger-caption"><span>AFTER SETTLEMENT</span><span>Seller receives <b>${m.seller}</b></span></div><div class="wallets">${m.actual.map((amount,i)=>`<div class="wallet ${amount!==m.expected[i]?'wrong':''}"><span class="wallet-person">${'ABCD'[i]}</span><div class="coins">${Array.from({length:3},(_,j)=>`<i class="${j<amount?'filled':''}"></i>`).join('')}</div><strong>${amount}</strong><small>${i===0?'Winner':i===1?'Other bidder':'No bid'}</small><span class="expected">Expected ${m.expected[i]}</span></div>`).join('')}</div><div class="total-line"><span>Total including seller</span><strong>${m.total}<small> / 12</small></strong></div>`;
    checks=result(m.total===12,'Total conservation','All balances and seller receipts sum to 12.','EXISTING')+result(m.consistent,'Per-account consistency',m.consistent?(state.swap?'At price 0 the accounts are equal, so swapping changes nothing.':'Each materialized balance matches the modeled settlement.'):'A keeps the payment; B is charged instead. The new requirement rejects this.', 'ADDED');
  } else if(state.lab==='coalitions') {
    const m=coalition(state.baseline,state.size); $('#size-value').value=state.size;
    visual=`<div class="ledger-caption"><span>FOUR PLAYERS · ALL MUST PLEDGE</span></div><div class="people">${[0,1,2,3].map(i=>`<div class="person ${i<state.size?'in':''}"><span>${'ABCD'[i]}</span><small>${i<state.size?'Coalition':'Fixed choice'}</small></div>`).join('')}</div><div class="comparison"><div><span>Starting utility</span><strong>${m.payoff}</strong></div><div><span>Feasible best</span><strong>${m.feasibleBest}</strong></div><div><span>Outcome-model best</span><strong>${m.wideBest}</strong></div></div>`;
    checks=result(m.feasibleSafe,'Feasible pure deviations',m.feasibleSafe?'No member can gain under the coalition’s actual choices.':'All four can switch from declining to funding and gain 6.')+result(m.wideSafe,'Outcome over-approximation',m.wideSafe?'Even the larger outcome space cannot beat utility 6.':m.feasibleSafe?'The larger space rejects this profile using an unreachable funded outcome.':'The funded outcome offers a gain of 6.');
  } else if(state.lab==='participation') {
    if(state.participationCase==='auction') {
      const m=auctionParticipation(state.outside); $('#outside-value').value=state.outside;
      visual=`<div class="payoff-choice"><div><span>HONEST AUCTION EXECUTION</span><strong>0</strong><small>All bidders value the item at zero</small></div><div class="alternative"><span>RESERVATION UTILITY</span><strong>${m.outside}</strong><small>Declared context outside option</small></div></div><div class="equation"><span>${m.outside}</span><b>≤</b><span>0</span><small>outside option ≤ expected execution payoff</small></div>`;
      checks=result(m.passes,'Execution individual rationality',m.passes?'The expected payoff covers the zero outside option.':'The reservation utility exceeds the unchanged execution payoff.')+result(true,'Unilateral incentives unchanged','The same arbitrary-private-memory incentive proof applies: execution utility and deviation choices have not changed.');
    } else {
      const m=participation(state.benchmark);
      visual=`<div class="payoff-choice"><div><span>SUBMIT A REPORT</span><strong>0</strong><small>Recommended payoff</small></div><div class="alternative"><span>ABSTAIN</span><strong>1</strong><small>Available alternative</small></div></div><div class="equation"><span>${m.outside}</span><b>≤</b><span>0</span><small>outside option ≤ recommended payoff</small></div>`;
      checks=`${result(m.passes,'Individual rationality',m.passes?'True against zero. This says nothing about beating the available abstention.':'False against the abstention payoff: 1 is greater than 0.')}<div class="insight">The generic IR predicate compares what you provide. Choosing the alternative is part of the specification.</div>`;
    }
  } else if(state.lab==='adaptive') {
    const m=adaptive(state.early);
    visual=`<div class="ledger-caption"><span>DECISION EVENTS · CORRUPT PROCESS 0 BEFORE ROUND 2</span></div><div class="event-list">${m.events.map(e=>`<div class="event-row"><span>Round ${e.round}</span><strong>Process ${e.player} → ${e.value}</strong><span>${e.honest?'Honest at decision':'Already corrupt'}</span></div>`).join('')}</div>`;
    checks=result(m.atDecision,'Honest-at-decision agreement',m.atDecision?'Only the honest true decision counts.':'The earlier honest false decision still counts after corruption.')+result(m.foreverCorrect,'Forever-correct agreement','Only process 1 stays correct throughout this execution. This variant excludes process 0.');
  } else if(state.lab==='memory') {
    const m=retained(state.resample);
    visual=`<div class="ledger-caption"><span>COMPLETE TWO-ROUND OUTPUT LAW</span></div><div class="event-list">${m.outcomes.map(pair=>`<div class="event-row"><strong>${pair.map(b=>b?'1':'0').join(' → ')}</strong><span>Probability ${m.probability}</span></div>`).join('')}</div><div class="total-line"><span>Probability of different outputs</span><strong>${m.mixed}</strong></div>`;
    checks=result(m.matchesRequest,'Matches the requested correlated law',m.matchesRequest?'One fair seed, retained and reused: the bits always agree.':'Fresh sampling creates mixed pairs with total probability ½.')+result(true,'Each individual bit is fair','Equal marginals alone do not establish the requested joint behavior.');
  } else {
    const m=accounting(state.claimed,state.burned); $('#claimed-value').value=state.claimed; $('#burned-value').value=state.burned; $('#burned').max=state.claimed; $('#burned').value=state.burned;
    visual=`<div class="ledger-caption"><span>26 UNITS TO ACCOUNT FOR</span><span>20 prior + 6 subsidy</span></div><div class="supply-bar"><div style="flex:${m.balance}" class="balance-segment">${m.balance}</div>${m.burned?`<div style="flex:${m.burned}" class="burn-segment">${m.burned}</div>`:''}${m.unclaimed?`<div style="flex:${m.unclaimed}" class="unclaimed-segment">${m.unclaimed}</div>`:''}</div><div class="legend"><span><i class="balance-segment"></i>UTXO ${m.balance}</span><span><i class="burn-segment"></i>Burned ${m.burned}</span><span><i class="unclaimed-segment"></i>Unclaimed ${m.unclaimed}</span></div><div class="equation"><span>${m.balance} + ${m.burned} + ${m.unclaimed}</span><b>=</b><span>${m.total}</span><small>balance + burns + unclaimed = prior balance + subsidy</small></div>`;
    checks=`${result(m.valid && m.total===26,'Exact block accounting','The fees redistribute existing value; only the subsidy adds scheduled issuance.')}<div class="insight">The production chain theorem telescopes accepted block accounts. Coin identity is a separate obligation.</div>`;
  }
  $('#visual-area').innerHTML=visual; $('#lab-results').innerHTML=checks;
}
function renderRegister() {
  const q=$('#search').value.toLowerCase();
  const d=$('#decision-filter').value;
  const s=$('#status-filter').value;
  const selected=decisions.filter(r=>(d==='all'||r.decision===d)&&(s==='all'||r.status===s)&&`${r.id} ${r.title} ${r.summary} ${r.scope} ${r.type}`.toLowerCase().includes(q));
  $('#result-count').textContent=`${selected.length} of ${decisions.length} decisions`;
  $('#register').innerHTML=selected.length?selected.map(r=>`<details class="decision-row"><summary><span class="row-id">${r.id}</span><span class="row-title">${r.title}<small>${r.type}</small></span><span class="verdict ${r.decision.toLowerCase()}">${r.decision}</span><span class="progress ${r.status==='Implemented now'?'implemented':''}">${r.status}</span><span class="expand" aria-hidden="true">+</span></summary><div class="row-body"><p>${r.summary}</p><div class="boundary"><strong>Boundary</strong><p>${r.scope}</p></div><div class="row-sources">${r.evidence.map(p=>evidence(p,`${p.split('/').at(-1)} ↗`)).join('')}${r.lab?`<button class="text-button" data-open-lab="${r.lab}">Try the experiment →</button>`:''}</div></div></details>`).join(''):'<div class="empty">No matching decisions. Try a different search or filter.</div>';
}
async function openSource(path) {
  const dialog=$('#source-dialog'); $('#source-title').textContent=path; $('#source-raw').href=`/source/${path}`; $('#source-content').textContent='Loading source…'; dialog.showModal();
  try { const response=await fetch(`/source/${path}`); if(!response.ok) throw Error(`Source unavailable (${response.status})`); const text=await response.text(); if($('#source-title').textContent===path) $('#source-content').textContent=text; }
  catch(error) {$('#source-content').textContent=error.message;}
}
document.addEventListener('click',e=>{
  const source=e.target.closest('[data-source]'); if(source) openSource(source.dataset.source);
  const tab=e.target.closest('[data-lab]'); if(tab) {renderLab(tab.dataset.lab); history.replaceState(null,'',`#lab-${tab.dataset.lab}`);}
  const lab=e.target.closest('[data-open-lab]'); if(lab) {renderLab(lab.dataset.openLab); $('#explore').scrollIntoView({behavior:'smooth'});}
  if(e.target.closest('#reset-lab')) {Object.assign(state,{price:2,swap:false,baseline:'decline',size:1,benchmark:'zero', participationCase:'abstention', outside:0,claimed:7,burned:1, early:true, resample:false}); renderLab(state.lab);}
});
$('#lab').addEventListener('input',e=>{
  const id=e.target.id;
  if(id==='participationCase') {state.participationCase=e.target.value; renderLab('participation'); return;}
  if(['price','size','claimed','burned','outside'].includes(id)) state[id]=Number(e.target.value);
  else if(['swap','early','resample'].includes(id)) state[id]=e.target.checked;
  else if(['baseline','benchmark'].includes(id)) state[id]=e.target.value;
  else return;
  state.burned=Math.min(state.burned,state.claimed); updateLab();
});
$('.tabs').addEventListener('keydown',e=>{
  if(!['ArrowLeft','ArrowRight','Home','End'].includes(e.key)) return;
  e.preventDefault(); const names=[...document.querySelectorAll('[data-lab]')].map(b=>b.dataset.lab);
const index=names.indexOf(state.lab);
  const next=e.key==='Home'?0:e.key==='End'?names.length-1:(index+(e.key==='ArrowRight'?1:names.length-1))%names.length;
  renderLab(names[next]); $(`#tab-${names[next]}`).focus();
});
for(const id of ['search','decision-filter','status-filter']) $(`#${id}`).addEventListener('input',renderRegister);
$('#close-source').addEventListener('click',()=>$('#source-dialog').close());
$('#source-dialog').addEventListener('click',e=>{if(e.target===$('#source-dialog')) {const r=e.target.getBoundingClientRect(); if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom) e.target.close();}});
$('#dropped').innerHTML=dropped.map(t=>`<li><span>×</span>${t}</li>`).join('');
const initial=location.hash.replace('#lab-',''); renderLab(configs[initial]?initial:'ledger'); renderRegister();
