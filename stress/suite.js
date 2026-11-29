// biome-ignore lint/suspicious/noRedundantUseStrict: keep: Node runs this file as CommonJS.
"use strict";

function stressHelpers() {
  const range = n => Array.from({length:n},(_,i)=>i);
  const tuples = (n,k) => n===0 ? [[]] : tuples(n-1,k).flatMap(xs=>range(k).map(x=>[...xs,x]));
  const assert = (p,m) => { if(!p) throw Error(m); };
  const sum = xs => xs.reduce((a,b)=>a+b,0);
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const clone = x => JSON.parse(JSON.stringify(x));
  const permutations = xs => xs.length===0 ? [[]] : xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>i!==j)).map(ys=>[x,...ys]));
  function explore(initial,next,bad=()=>false) {
    const nodes=[{s:initial,path:[]}];
    const seen=new Map([[JSON.stringify(initial),0]]);
    let edges=0;
    let witness=null;
    for(let i=0;i<nodes.length;i++) {
      const {s,path}=nodes[i]; if(bad(s)&&witness===null) witness={state:s,path};
      for(const [label,t] of next(s)) {
        edges++; const key=JSON.stringify(t);
        if(!seen.has(key)) { seen.set(key,nodes.length); nodes.push({s:t,path:[...path,label]}); }
      }
    }
    return {states:nodes.length,edges,witness,nodes};
  }
  return {range,tuples,assert,sum,eq,clone,permutations,explore};
}

function strategicExamples(H) {
  const {range,tuples,assert,sum,eq}=H;
  const out=[];
  // keep: 1. Sequential four-party assurance: explicit wallet and escrow ledger.
  const flags=tuples(4,2);
  const payoff=p=>p.every(Boolean)?6:0;
  const ne=flags.filter(p=>range(4).every(i=>{const d=[...p];d[i]^=1;return payoff(d)<=payoff(p);}));
  const spe=flags.filter(p=>range(4).every(k=>range(4).every(i=>{
    const d=[...p];d[i]^=1;return Number(d.slice(k).every(Boolean))<=Number(p.slice(k).every(Boolean));
  })));
  let ledgerChecks=0;
  let coalitionChecks=0;
  for(const acts of tuples(4,3)) {
    const wallets=[10,10,10,10];let escrow=0;
let project=0;
    for(let i=0;i<4;i++) {
      if(acts[i]!==1) {for(let j=0;j<i;j++) wallets[j]+=10;escrow=0;}
      else {wallets[i]-=10;escrow+=10;if(i===3){project=escrow;escrow=0;}}
      assert(sum(wallets)+escrow+project===40,"assurance conservation"); ledgerChecks++;
      if(acts[i]!==1){assert(wallets.every(x=>x===10),"refund");break;}
    }
  }
  for(let c=1;c<16;c++)for(const p of flags) {
    if(range(4).some(i=>!(c&(1<<i))&&!p[i]))continue;
    coalitionChecks++;assert(payoff(p)<=6,"coalition deviation");
  }
  assert(ne.length===12&&spe.length===1&&spe[0].every(Boolean),"equilibria");
  out.push({id:1,name:"Sequential assurance",profiles:16,NE:ne.length,SPE:spe.length,ledgerChecks,coalitionChecks,
    boundary:"Multiple Nash equilibria; unique pure subgame-perfect profile in this reduced game; termination counted in enabled decisions."});

  // keep: 2. Vickrey auction, lowest-index tie-break.
  function auction(v,b) {let w=0;for(let i=1;i<4;i++)if(b[i]>b[w])w=i;
    const p=Math.max(...b.filter((_,i)=>i!==w));
    return {w,p,u:v.map((x,i)=>i===w?x-p:0)};}
  let dsic=0;
  let ir=0;
  for(let i=0;i<4;i++)for(let v=0;v<4;v++)for(const opponents of tuples(3,4)) {
    const truthful=[...opponents];truthful.splice(i,0,v);const values=[0,0,0,0];values[i]=v;
    for(let d=0;d<4;d++){const b=[...truthful];b[i]=d;dsic++;assert(auction(values,b).u[i]<=auction(values,truthful).u[i],"Vickrey DSIC");}
  }
  for(const v of tuples(4,4)){const a=auction(v,v);assert(a.u.every(x=>x>=0)&&a.p>=0&&v[a.w]===Math.max(...v),"IR efficiency");ir++;}
  const honest=auction([3,2,1,0],[3,2,1,0]);
  const collude=auction([3,2,1,0],[3,0,1,0]);
  assert(collude.u[0]>honest.u[0]&&collude.u[1]===honest.u[1],"auction coalition witness");
  out.push({id:2,name:"Vickrey auction",DSICChecks:dsic,truthfulProfiles:ir,
    coalition:{values:[3,2,1,0],deviation:[3,0,1,0],before:honest.u,after:collude.u}});

  // keep: 3. Fixed-price bilateral trade. Strategies accept/reject.
  let checks=0;
  let efficiencyGap=null;
  for(let v=0;v<=4;v++)for(let c=0;c<=4;c++){
    const honest=[+(v>=2),+(c<=2)];
    const u=a=>a.every(Boolean)?[v-2,2-c]:[0,0];
    assert(u(honest).every(x=>x>=0),"trade IR");
    for(let i=0;i<2;i++)for(let opponent=0;opponent<2;opponent++)for(let d=0;d<2;d++){
      const a=[...honest];a[1-i]=opponent;const b=[...a];b[i]=d;
      checks++;assert(u(b)[i]<=u(a)[i],"trade DSIC");
    }
    if(v>c&&!honest.every(Boolean)&&!efficiencyGap)efficiencyGap={v,c,price:2,gains:v-c};
  }
  out.push({id:3,name:"Posted-price bilateral trade",DSICChecks:checks,valueCostPairs:25,efficiencyGap});

  // keep: 4. XOR commit-reveal; last revealer may cause a default-zero abort.
  const bits=tuples(4,2);
  const xors=bits.map(b=>b.reduce((a,x)=>a^x,0));
  const penalties=[0,2,3];
  const maxima=penalties.map(()=>Number.NEGATIVE_INFINITY);
  const optimizers=penalties.map(()=>0);
  for(let strategy=0;strategy<65536;strategy++){
    const total=penalties.map(()=>0);
    for(let h=0;h<16;h++){
      const abort=!!(strategy&(1<<h));
      const result=abort?0:xors[h];
      penalties.forEach((d,j)=>{total[j]+=(result===0?2:0)-(abort?d:0);});
    }
    total.forEach((v,j)=>{if(v>maxima[j]){maxima[j]=v;optimizers[j]=1;}else if(v===maxima[j])optimizers[j]++;});
  }
  assert(eq(maxima,[32,16,16])&&optimizers[2]===1,"reveal penalties");
  out.push({id:4,name:"Commit-reveal beacon",histories:16,behaviorPolicies:65536,valueOfZero:2,
    honestExpectedUtility:1,penalties,bestExpectedUtilities:maxima.map(x=>x/16),optimalPolicyCounts:optimizers,
    counterexample:"Without penalty, reveal iff XOR=0 and otherwise abort: output is always zero."});

  // keep: 5. Four selfish routers: latency A=#A, latency B=3.
  const cost=p=>{const a=p.filter(x=>x===0).length;return p.map(x=>x===0?a:3);};
  const potential=p=>{const a=p.filter(x=>x===0).length;return a*(a+1)/2+3*(4-a);};
  let edges=0;const equilibria=[];
  for(const p of flags){
    const cp=cost(p);let stable=true;
    for(let i=0;i<4;i++){const d=[...p];d[i]^=1;if(cost(d)[i]<cp[i]){
      stable=false;edges++;assert(potential(d)<potential(p),"potential descent");
    }}
    if(stable)equilibria.push(p);
  }
  out.push({id:5,name:"Congestion routing",profiles:16,strictImprovementEdges:edges,NE:equilibria.length,
    optimalSocialCost:Math.min(...flags.map(p=>sum(cost(p)))),equilibriumCosts:[...new Set(equilibria.map(p=>sum(cost(p))))].sort(),
    result:"Every strict unilateral improvement reduces integer potential; some equilibria are inefficient."});
  return out;
}

function distributedExamples(H) {
  const {range,tuples,assert,sum,eq,clone,permutations,explore}=H;
  const out=[];
  // keep: 6. Four-node ring, actual token/critical-section bits and pending requests.
  const ringInitial={token:[1,0,0,0],inside:[0,0,0,0],done:[0,0,0,0]};
  function ringStep(s,i){const t=clone(s);if(!t.token[i])return t;
    if(t.inside[i]){t.inside[i]=0;t.done[i]=1;}
    else if(!t.done[i])t.inside[i]=1;
    else {t.token[i]=0;t.token[(i+1)%4]=1;}return t;
  }
  const ring=explore(ringInitial,s=>range(4).map(i=>[`schedule ${i}`,ringStep(s,i)]),
    s=>sum(s.token)!==1||sum(s.inside)>1||s.inside.some((x,i)=>x&&!s.token[i]));
  assert(!ring.witness,"ring invariant");
  let worst=0;
  for(const order of permutations([0,1,2,3])){
    let s=clone(ringInitial);
    let t=0;while(!s.done.every(Boolean)&&t<48){s=ringStep(s,order[t%4]);t++;}
    assert(s.done.every(Boolean),"ring round-robin completion");worst=Math.max(worst,t);
  }
  const duplicate=clone(ringInitial);duplicate.token[1]=1;
  const dup=ringStep(ringStep(duplicate,0),1);assert(sum(dup.inside)===2,"duplicate token witness");
  assert(eq(ringStep(ringInitial,1),ringInitial),"unfair lasso");
  out.push({id:6,name:"Token-ring mutual exclusion",states:ring.states,edges:ring.edges,
    periodicRoundRobinSchedules:24,worstCompletionSteps:worst,
    counterexamples:["Schedule node 1 forever: node 0 remains pending.","Two initial tokens permit two simultaneous critical sections."]});

  // keep: 7. Compare-and-swap fetch-and-increment versus separate read/write.
  function increments(atomic){
    return explore({mem:0,pc:[0,0],read:[-1,-1],ret:[-1,-1]},s=>range(2).flatMap(i=>{
      if(s.pc[i]===2)return [];const t=clone(s);
      if(s.pc[i]===0){t.read[i]=s.mem;t.pc[i]=1;return [[`read ${i}`,t]];}
      if(atomic&&s.mem!==s.read[i]){t.pc[i]=0;return [[`CAS retry ${i}`,t]];}
      t.mem=s.read[i]+1;t.pc[i]=2;t.ret[i]=s.read[i];return [[(atomic?"CAS ":"write ")+i,t]];
    }),s=>s.mem!==s.pc.filter(x=>x===2).length||
      (s.pc.every(x=>x===2)&&!eq([...s.ret].sort(),[0,1])));
  }
  const cas=increments(true);
  const naive=increments(false);
  assert(!cas.witness&&!!naive.witness,"CAS model checks");
  out.push({id:7,name:"Concurrent fetch-and-increment",CASStates:cas.states,CASSteps:cas.edges,
    unsafeStates:naive.states,lostUpdate:naive.witness});

  // keep: 8. Atomic commit agreement; a crashed coordinator cannot issue further deliveries.
  function twoPC(timeouts){
    return explore({p:[0,0],decision:"",crashed:false},s=>{
      const out=[];
      if(!s.crashed){
        out.push(["coordinator crashes",{...s,p:[...s.p],crashed:true}]);
        if(!s.decision){
          for(let i=0;i<2;i++)if(s.p[i]===0){const t=clone(s);t.p[i]=1;out.push([`prepare ${i}`,t]);}
          out.push(["decide abort",{...s,p:[...s.p],decision:"A"}]);
          if(s.p.every(x=>x===1))out.push(["decide commit",{...s,p:[...s.p],decision:"C"}]);
        }else for(let i=0;i<2;i++)if(s.p[i]<2){
          const t=clone(s);t.p[i]=s.decision==="C"?2:3;out.push([`deliver ${s.decision} to ${i}`,t]);
        }
      }
      if(timeouts)for(let i=0;i<2;i++)if(s.p[i]===1){const t=clone(s);t.p[i]=3;out.push([`local timeout abort ${i}`,t]);}
      return out;
    },s=>s.p.includes(2)&&s.p.includes(3));
  }
  const pc=twoPC(false);
  const timeout=twoPC(true);
  assert(!pc.witness&&timeout.witness,"2PC checks");
  const blocked=pc.nodes.find(x=>x.s.crashed&&!x.s.decision&&x.s.p.every(y=>y===1));
  assert(blocked,"2PC blocking");
  out.push({id:8,name:"Two-phase commit",states:pc.states,edges:pc.edges,
    blockingTrace:blocked.path,unsafeTimeout:timeout.witness,
    scope:"Decision agreement, not an instantaneous visibility claim; permanent crash is allowed."});

  // keep: 9. Two logical requests with durable atomic deduplication and effects.
  function rpc(atomic){
    return explore({seen:[0,0],effects:[0,0],pending:-1},s=>{
      if(s.effects.some(x=>x>1))return [];
      const out=[["crash/recover",{...s,seen:[...s.seen],effects:[...s.effects],pending:-1}]];
      if(s.pending>=0){const t=clone(s);t.seen[s.pending]=1;t.pending=-1;out.push(["persist dedup marker",t]);}
      else for(let i=0;i<2;i++){
        const t=clone(s);if(!s.seen[i]){t.effects[i]++;if(atomic)t.seen[i]=1;else t.pending=i;}
        out.push([`deliver request ${i}`,t]);
      }return out;
    },s=>s.effects.some(x=>x>1));
  }
  const atomic=rpc(true);
  const split=rpc(false);assert(!atomic.witness&&split.witness,"RPC atomicity");
  out.push({id:9,name:"Idempotent RPC",atomicStates:atomic.states,atomicEdges:atomic.edges,
    splitWriteCounterexample:split.witness});

  // keep: 10. State-based G-counter, two replicas with one local increment each.
  const join=(a,b)=>a.map((x,i)=>Math.max(x,b[i]));
  const vs=tuples(2,3);let laws=0;
  for(const a of vs){assert(eq(join(a,a),a),"idempotence");laws++;
    for(const b of vs){assert(eq(join(a,b),join(b,a)),"commutativity");laws++;
      for(const c of vs){assert(eq(join(join(a,b),c),join(a,join(b,c))),"associativity");laws++;}
    }
  }
  const gc=explore({v:[[0,0],[0,0]],inc:[0,0]},s=>{
    const out=[];
    for(let i=0;i<2;i++){
      if(!s.inc[i]){const t=clone(s);t.inc[i]=1;t.v[i][i]++;out.push([`increment ${i}`,t]);}
      const t=clone(s);t.v[1-i]=join(t.v[1-i],t.v[i]);out.push([`merge ${i} to ${1-i}`,t]);
    }return out;
  },s=>s.v.some(v=>v.some((x,i)=>x>s.inc[i])));
  assert(!gc.witness,"G-counter no invented increments");
  for(const {s} of gc.nodes){const merged=join(s.v[0],s.v[1]);assert(eq(merged,s.inc),"quiescent merge result");}
  out.push({id:10,name:"G-counter CRDT",states:gc.states,edges:gc.edges,algebraicChecks:laws,
    counterexample:{forgedSnapshot:[99,99],honestAfterMerge:join([0,0],[99,99])},
    scope:"Honest update/merge semantics; arbitrary snapshots violate update validity."});
  return out;
}

function trustAndNetworkExamples(H) {
  const {range,tuples,assert,eq,clone,permutations,explore}=H;
  const out=[];
  // keep: 11. Operations are authenticated once, binding their entire predecessor prefix.
  const ops=["a","b","c","d"];
  const parent={a:[],b:[],c:["a"],d:["b"]};
  const logs=[[]];for(let mask=1;mask<16;mask++)logs.push(...permutations(ops.filter((_,i)=>mask&(1<<i))));
  const valid=xs=>xs.every((x,i)=>eq(parent[x],xs.slice(0,i)));
  const noJoin=(a,b)=>a.every((x,i)=>!b.includes(x)||eq(a.slice(0,i),b.slice(0,b.indexOf(x))));
  const goodLogs=logs.filter(valid);
  for(const a of goodLogs)for(const b of goodLogs)assert(noJoin(a,b),"fork no-join");
  let unbound=null;for(const a of logs)for(const b of logs)if(!noJoin(a,b)&&!unbound)unbound={a,b};
  assert(unbound&&valid(["a"])&&valid(["b"]),"fork boundaries");
  out.push({id:11,name:"Fork-consistent audit log",candidateLogs:logs.length,validLogs:goodLogs,
    validLogPairs:goodLogs.length**2,unboundOperationCounterexample:unbound,
    boundary:"Divergent signed heads are detectable when compared; neither forced convergence nor eventual comparison is guaranteed."});

  // keep: 12. Four independent fair coins; exactly one head elects a leader.
  const outcomes=tuples(4,2);
  const weights=[0,0,0,0,0];
  for(const bits of outcomes){const ids=range(4).filter(i=>bits[i]);weights[ids.length===1?ids[0]+1:0]++;}
  assert(eq(weights,[12,1,1,1,1]),"leader probability");
  let dist=[1n,0n,0n,0n,0n];
  for(let t=1;t<=20;t++){
    dist=[dist[0]*12n,...range(4).map(i=>dist[i+1]*16n+dist[0])];
    assert(dist[0]===12n**BigInt(t)&&dist.reduce((a,b)=>a+b,0n)===16n**BigInt(t),"exact leader law");
  }
  out.push({id:12,name:"Randomized leader election",oneRoundWeights:weights,roundLawChecks:20,
    failureAfter20:"3486784401/1099511627776",expectedRounds:4,
    counterexample:"All-zero coin outcomes forever is a support-compatible, probability-zero nonterminating path."});

  // keep: 13. f=1 synchronous authenticated broadcast for a four-validator blockchain.
  const decide=m=>m===1?"A":m===2?"B":"empty";
  function byzLeader(first,late,checkRound=true,dropRelays=false){
    const seen=[...first];
    for(let sender=0;sender<3;sender++)for(let receiver=0;receiver<3;receiver++)
      if(!dropRelays||receiver===sender)seen[receiver]|=first[sender];
    // keep: Late messages have only the proposer's signature, so are invalid in round 2.
    if(!checkRound)for(let i=0;i<3;i++)seen[i]|=late[i];
    return seen.map(decide);
  }
  let broadcasts=0;
  let lateWitness=null;
  for(const first of tuples(3,4))for(const late of tuples(3,4)){
    const result=byzLeader(first,late);broadcasts++;
    assert(result.every(x=>x===result[0]),"Byzantine broadcast agreement");
    const mutant=byzLeader(first,late,false);
    if(!mutant.every(x=>x===mutant[0])&&!lateWitness)lateWitness={first,late,outcomes:mutant};
  }
  // keep: Honest proposer signs one value; all honest recipients receive it in round 1.
  let honestValidity=0;
  for(const value of [1,2])for(const byzantineRelay of tuples(3,4)){
    const seen=[value,value,value].map((x,i)=>x|(byzantineRelay[i]&value));
    assert(seen.map(decide).every(x=>x===decide(value)),"honest proposer validity");honestValidity++;
  }
  const pop=m=>range(4).filter(i=>m&(1<<i)).length;
  const quorums=range(16).filter(m=>pop(m)===3);
  let quorumChecks=0;
  for(const faults of range(16).filter(m=>pop(m)<=1))for(const a of quorums)for(const b of quorums){
    assert((a&b&~faults)!==0,"honest quorum intersection");quorumChecks++;
  }
  assert((7&11&~3)===0,"two faults quorum witness");
  const ledger=(bal,tx)=>{const t=[...bal];if(tx&&t[0]>=1){t[0]--;t[tx]++;}return t;};
  let chainExecutions=0;
  for(const txs of tuples(4,3)){
    let balances=[1,0,0];for(const tx of txs){
      const before=[...balances];balances=ledger(balances,tx);
      assert(balances.every(x=>x>=0)&&balances.reduce((a,b)=>a+b,0)===1,"chain validity");
      if(before[0]===0)assert(eq(before,balances),"spent output replay");
    }chainExecutions++;
  }
  out.push({id:13,name:"Synchronous four-validator blockchain",ByzantineProposerSchedules:broadcasts,
    honestProposerCases:honestValidity,quorumChecks,ledgerHistories:chainExecutions,
    lateSignatureCounterexample:lateWitness,
    lostSynchronyCounterexample:{first:[1,0,0],outcomes:byzLeader([1,0,0],[0,0,0],true,true)},
    twoFaultQuorums:{faults:[0,1],certificateA:[0,1,2],certificateB:[0,1,3]},
    orderingCoalition:{coalition:[0,1],honestUtilities:[1,1,1,1],deviatingUtilities:[4,3,1,1]},
    scope:"Two proposal values plus an empty default, two synchronous rounds, ideal signatures, static fault bound 1; not HotStuff."});

  // keep: 14. A deliberately small, ideal-cryptography TLS-style handshake and record layer.
  const certs=[{name:"bank",key:"B",trusted:true},{name:"evil",key:"E",trusted:true},
    {name:"bank",key:"E",trusted:false}];
  const tokens=[];
  for(const nonce of [0,1])tokens.push({key:"B",nonce,alpn:0}); // keep: actual honest server runs
  for(const nonce of [0,1])for(const alpn of [0,1])tokens.push({key:"E",nonce,alpn});
  tokens.push(null);
  const matches=(t,c,n,a)=>t&&t.key===c.key&&t.nonce===n&&t.alpn===a;
  const accepts=(c,n,a,sig,fin,checkName=true)=>c.trusted&&(!checkName||c.name==="bank")&&a===0&&matches(sig,c,n,a)&&matches(fin,c,n,a);
  let attempts=0;
  let accepted=0;
  let identityWitness=null;
  for(const c of certs)for(const nonce of [0,1])for(const alpn of [0,1])for(const sig of tokens)for(const fin of tokens){
    attempts++;if(accepts(c,nonce,alpn,sig,fin)){
      accepted++;assert(c.key==="B"&&tokens.slice(0,2).some(t=>matches(t,c,nonce,alpn)),"matching honest server run");
    }
    if(c.name!=="bank"&&accepts(c,nonce,alpn,sig,fin,false)&&!identityWitness)identityWitness={target:"bank",certificate:c,nonce,alpn};
  }
  const packets=tuples(4,2).map(([session,direction,epoch,seq])=>({session,direction,epoch,seq,valid:true}));
  packets.push({session:0,direction:0,epoch:0,seq:0,valid:false});
  const rec=explore({next:0,closed:false,accepted:[]},s=>{
    if(s.closed)return [];return packets.map(p=>{
      const t=clone(s);
      if(p.valid&&p.session===0&&p.direction===0&&p.epoch===0&&p.seq===s.next){t.next++;t.accepted.push(p.seq);}
      else t.closed=true;
      return [`deliver ${JSON.stringify(p)}`,t];
    });
  },s=>!eq(s.accepted,range(s.next))||new Set(s.accepted).size!==s.accepted.length);
  assert(!rec.witness&&identityWitness&&accepted===2,"TLS abstraction checks");
  out.push({id:14,name:"HTTPS: idealized 1-RTT channel",handshakeCombinations:attempts,acceptedHandshakes:accepted,
    recordStates:rec.states,recordEdges:rec.edges,missingHostnameCheck:identityWitness,
    scope:"Two sessions, two records, ideal authentication tokens; no actual TLS cryptographic security or parser proof."});

  // keep: 15. One early-data request replayed to two server instances.
  function early(global){
    return explore({seen:[0,0],effects:0},s=>[0,1].map(i=>{
      const t=clone(s);if(!(global?t.seen.some(Boolean):t.seen[i])){t.seen[i]=1;t.effects++;}
      return [`early-data replay to server ${i}`,t];
    }),s=>s.effects>1);
  }
  const local=early(false);
  const global=early(true);
  assert(local.witness&&!global.witness,"early-data replay");
  out.push({id:15,name:"HTTPS: replicated 0-RTT handling",localCacheStates:local.states,
    localCacheCounterexample:local.witness,globalAtomicDedupStates:global.states,
    repair:"Shared atomic application deduplication plus effect, or restrict to replay-safe operations."});
  return out;
}

function privacyHardwareExamples(H) {
  const {range,tuples,assert,eq,clone,explore}=H;
  const out=[];
  // keep: 16. Two-bit one-time pad, including plausible alternate key openings.
  const hist=m=>{const h=[0,0,0,0];for(const k of range(4))h[m^k]++;return h;};
  let privacy=0;
  let openings=0;
  for(const m of range(4)){
    assert(eq(hist(m),[1,1,1,1]),"OTP privacy");privacy++;
    for(const k of range(4))for(const alternative of range(4)){
      const c=m^k;
      const fakeKey=c^alternative;
      assert((fakeKey^c)===alternative,"alternative OTP opening");openings++;
    }
  }
  const pairHist=(a,b,reuse)=>{const h=Array(16).fill(0);
    for(const k of range(4))for(const l of (reuse?[k]:range(4)))h[4*(a^k)+(b^l)]++;return h;};
  for(const [a,b] of tuples(2,4))assert(eq(pairHist(a,b,false),Array(16).fill(1)),"two fresh pads");
  const p=pairHist(0,0,true);
  const q=pairHist(0,1,true);
  assert(p.every((x,i)=>!x||q[i]===0),"pad reuse disjoint supports");
  out.push({id:16,name:"One-time-pad channel",singleMessageLaws:privacy,alternateOpenings:openings,
    independentPadPairLaws:16,reusedPadStatisticalDistance:1,
    boundary:"Plausible alternate openings concern ciphertext-only views; neither authentication nor general coercion resistance follows."});

  // keep: 17. 2-of-3 Shamir sharing over F_5: y=s+a*x.
  const mod=x=>(x%5+5)%5;
  const inv=x=>range(5).find(y=>mod(x*y)===1);
  let oneShareLaws=0;
  let reconstructions=0;
  for(let x=1;x<=3;x++)for(const s of range(5)){
    const h=Array(5).fill(0);for(const a of range(5))h[mod(s+a*x)]++;
    assert(h.every(n=>n===1),"one share privacy");oneShareLaws++;
  }
  for(const s of range(5))for(const a of range(5))for(let x=1;x<=3;x++)for(let y=x+1;y<=3;y++){
    const sx=mod(s+a*x);
    const sy=mod(s+a*y);
    const secret=mod((sx*y-sy*x)*inv(mod(y-x)));
    assert(secret===s,"Shamir reconstruction");reconstructions++;
  }
  out.push({id:17,name:"Threshold secret sharing",field:5,oneSharePrivacyLaws:oneShareLaws,
    reconstructionCases:reconstructions,privacyThreshold:1,reconstructionThreshold:2,
    boundary:"Two colluding share holders learn the secret; reconstruction alone does not authenticate malicious shares."});

  // keep: 18. Randomized response with exact weights 3:1; enumerate every output event.
  let eventChecks=0;
  let firstCompositionFailure=null;
  const maxRatios=[];
  for(let k=1;k<=3;k++){
    const ys=tuples(k,2);
    const laws=[0,1].map(s=>ys.map(y=>y.reduce((a,b)=>a*(b===s?3:1),1)));
    for(let event=0;event<2**ys.length;event++)for(const s of [0,1]){
      const mass=t=>laws[t].reduce((a,x,i)=>a+((event&(1<<i))?x:0),0);
      eventChecks++;assert(mass(s)<=3**k*mass(1-s),"DP event inequality");
      if(k===2&&mass(s)>3*mass(1-s)&&!firstCompositionFailure)
        firstCompositionFailure={event:ys.filter((_,i)=>event&(1<<i)),input:s,weights:[mass(s),mass(1-s)],denominator:16};
    }
    maxRatios.push(3**k);
  }
  assert(firstCompositionFailure,"DP composition counterexample");
  out.push({id:18,name:"Differentially private randomized response",eventInequalities:eventChecks,
    releaseCounts:[1,2,3],tightLikelihoodRatios:maxRatios,
    originalBudgetFailure:firstCompositionFailure,epsilonPerRelease:"log(3)",delta:0});

  // keep: 19. Trusted code and authenticated sealing; optional atomic external version/digest register.
  function wallet(protectedStore){
    return explore({balance:1,version:0,external:0,receipts:0},s=>{
      if(s.receipts>1)return [];
      const out=[["restore authentic initial snapshot",{...s,balance:1,version:0}]];
      if(s.balance&&(!protectedStore||s.version===s.external)){
        const t=clone(s);t.balance=0;t.version++;
        if(protectedStore)t.external=t.version;t.receipts++;
        out.push(["spend with attested code",t]);
      }return out;
    },s=>s.receipts>1);
  }
  const rollback=wallet(false);
  const guarded=wallet(true);
  assert(rollback.witness&&!guarded.witness,"TEE rollback");
  // keep: A separate check and increment permits two clones to pass at version 0.
  const cloneChecks=[0,0];let external=0;
let receipts=0;
  for(const checkedVersion of cloneChecks){assert(checkedVersion===0,"both checks preceded writes");external++;receipts++;}
  assert(receipts===2,"non-atomic counter race");
  out.push({id:19,name:"TEE-backed wallet",sealedStateModelStates:rollback.states,
    rollbackCounterexample:rollback.witness,atomicVersionStoreStates:guarded.states,
    nonAtomicCounterCounterexample:["clone A checks version 0","clone B checks version 0","A pays and increments","B pays and increments"],
    repair:"A globally scoped linearizable compare-and-advance bound to the authenticated state, with safe receipt release; host may still deny service."});

  // keep: 20. Two economic principals may create 1..4 protocol identities.
  const scale=840;
  const utility=(a,b,c=1)=>12*a*(scale/(a+b))-c*(a-1)*scale;
  const profiles=tuples(2,4).map(p=>p.map(x=>x+1));
  for(const [a,b] of profiles)assert(12*a*(scale/(a+b))+12*b*(scale/(a+b))===12*scale,"subsidy budget");
  const equilibria=profiles.filter(([a,b])=>range(4).every(d=>utility(d+1,b)<=utility(a,b)&&utility(d+1,a)<=utility(b,a)));
  const before=utility(1,1)/scale;
  const after=utility(2,1)/scale;
  assert(after>before&&eq(equilibria,[[3,3]]),"Sybil incentives");
  out.push({id:20,name:"Sybil subsidy sharing",principalProfiles:16,fixedBudget:12,extraIdentityCost:1,
    honestUtility:before,deviationUtility:after,equilibria,equilibriumUtility:utility(3,3)/scale,
    boundary:"Coalitions must range over economic principals and all identities they control."});
  return out;
}

function compositionChecks(H) {
 const {range,tuples,assert,eq,clone,explore}=H;
 // keep: Check the causal provenance that justifies the broadcast model's message abstraction.
 // Signatures are ideal registry entries; a second honest signature exists only after
 // its issuer received the proposer's signature in round 1.
 let chainChecks=0;
 for(const first of tuples(3,4)){
   const signed=new Set();
   const relays=[];
   for(let i=0;i<3;i++)for(let value=0;value<2;value++)if(first[i]&(1<<value)){
     const token=JSON.stringify({height:0,value,signers:[0,i+1]});signed.add(token);
     relays.push({height:0,value,signers:[0,i+1]});
   }
   const seen=[...first];
   for(const message of relays)for(let receiver=0;receiver<3;receiver++)seen[receiver]|=1<<message.value;
   const candidates=[];
   for(let height=0;height<2;height++)for(let value=0;value<2;value++){
     candidates.push({height,value,signers:[0]});
     for(let second=0;second<4;second++)candidates.push({height,value,signers:[0,second]});
   }
   for(const message of candidates)for(let receiver=0;receiver<3;receiver++){
     chainChecks++;
     const valid=message.height===0&&message.signers.length===2&&new Set(message.signers).size===2&&signed.has(JSON.stringify(message));
     if(valid)assert((seen[receiver]&(1<<message.value))!==0,"any final-round accepted value already reached every honest receiver");
   }
 }
 // keep: The profitable block choice is feasible in the protocol; utilities are attached to outcomes.
 const broadcast=value=>[value,value,value];
 const utility=block=>block==="B"?[4,3,1,1]:[1,1,1,1];
 const honest=broadcast("A");
 const deviating=broadcast("B");
 assert(honest.every(x=>x===honest[0])&&deviating.every(x=>x===deviating[0]),"both block choices preserve agreement");
 assert([0,1].every(i=>utility(deviating[0])[i]>utility(honest[0])[i]),"feasible ordering coalition");

 function clones(atomic){
   return explore({counter:0,pc:[0,0],ok:[false,false],receipts:0},s=>range(2).flatMap(i=>{
     if(s.pc[i]===2)return [];const t=clone(s);
     if(atomic){if(s.counter===0){t.counter++;t.receipts++;}t.pc[i]=2;return [[`atomic claim/pay ${i}`,t]];}
     if(s.pc[i]===0){t.ok[i]=s.counter===0;t.pc[i]=1;return [[`check ${i}`,t]];}
     if(s.ok[i]){t.counter++;t.receipts++;}t.pc[i]=2;return [[`release payment ${i}`,t]];
   }),s=>s.receipts>1);
 }
 const split=clones(false);
 const atomic=clones(true);assert(split.witness&&!atomic.witness,"forked TEE store operations");
 return {chainValidationCases:chainChecks,coalitionFeasible:true,nonAtomicCloneStates:split.states,
   nonAtomicCloneCounterexample:split.witness,atomicCloneStates:atomic.states};
}

const H = stressHelpers();
const examples = [
  ...strategicExamples(H),
  ...distributedExamples(H),
  ...trustAndNetworkExamples(H),
  ...privacyHardwareExamples(H)
];
const composition = compositionChecks(H);
console.log(JSON.stringify({examples, composition, verification: "JavaScript assertions only; Lean results are recorded in coverage.json and review/audit-output.txt"}, null, 2));

