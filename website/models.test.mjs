import test from 'node:test';
import assert from 'node:assert/strict';
import {ledger,coalition,participation,accounting,adaptive,retained} from './models.mjs';
test('wrong-account witness preserves total but fails account correctness',()=>{
  for(let price=0;price<=2;price++) for(const swap of [false,true]) {
    const m=ledger(price,swap); assert.equal(m.total,12);
    assert.equal(m.consistent,!swap||price===0);
  }
  assert.deepEqual(ledger(2,true).actual,[3,1,3,3]);
});
test('coalition illustration matches exhaustive pure-choice deviations',()=>{
  for(const baseline of ['decline','join']) for(let size=1;size<=4;size++) {
    let best=0;
    for(let mask=0;mask<2**size;mask++) {
      const choices=Array.from({length:4},(_,i)=>i<size?Boolean(mask&(1<<i)):baseline==='join');
      best=Math.max(best,choices.every(Boolean)?6:0);
    }
    const m=coalition(baseline,size); assert.equal(m.feasibleBest,best);
    if(m.wideSafe) assert.equal(m.feasibleSafe,true);
  }
  assert.equal(coalition('decline',1).feasibleSafe,true);
  assert.equal(coalition('decline',1).wideSafe,false);
});
test('abstention witness changes result when benchmark is pinned to the action',()=>{
  assert.equal(participation('zero').passes,true);
  assert.equal(participation('abstain').passes,false);
});
test('all slider states satisfy the accepted-block illustrative equation',()=>{
  for(let claim=0;claim<=8;claim++) for(let burn=0;burn<=claim;burn++) {
    const m=accounting(claim,burn); assert.equal(m.valid,true);
    assert.equal(m.total,26); assert.equal(m.balance,18+claim-burn);
  }
});

test('adaptive variants distinguish a prior honest decision from corrupt garbage',()=>{
  assert.equal(adaptive(true).atDecision,false);
  assert.equal(adaptive(false).atDecision,true);
  assert.equal(adaptive(true).foreverCorrect,true);
  assert.equal(adaptive(false).foreverCorrect,true);
});
test('retained coin requires correlation, which fresh fair marginals do not preserve',()=>{
  for(const resample of [false,true]) {
    const m=retained(resample);
    for(const i of [0,1]) assert.equal(m.outcomes.filter(pair=>pair[i]).length*m.probability,0.5);
    assert.equal(m.outcomes.filter(pair=>pair[0]!==pair[1]).length*m.probability,m.mixed);
  }
  assert.equal(retained().mixed,0);
  assert.equal(retained(true).mixed,0.5);
});
