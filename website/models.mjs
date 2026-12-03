// keep: Illustrative finite calculations, not a replacement for the Lean checker.
export function ledger(price = 2, swap = false) {
  const expected = [3 - price, 3, 3, 3];
  const actual = [...expected];
  if (swap) [actual[0], actual[1]] = [actual[1], actual[0]];
  return {expected, actual, seller: price, total: actual.reduce((a,b) => a+b, price),
    consistent: actual.every((value,i) => value === expected[i])};
}
export function coalition(baseline = 'decline', size = 1) {
  const payoff = baseline === 'join' ? 6 : 0;
  const feasibleBest = baseline === 'join' || size === 4 ? 6 : 0;
  return {payoff, feasibleBest, wideBest:6, feasibleSafe:feasibleBest <= payoff, wideSafe:6 <= payoff};
}
export function participation(benchmark = 'zero') {
  const recommended = 0;
  const abstention = 1;
  const outside = benchmark === 'zero' ? 0 : abstention;
  return {recommended, abstention, outside, passes:outside <= recommended};
}
// keep: All-zero truthful auction values give utility zero; only the reservation
// benchmark changes. The incentive proof is linked separately in the UI.
export function auctionParticipation(outside = 0) {
  return {recommended:0, outside, passes:outside <= 0};
}
export function accounting(claimed = 7, burned = 1) {
  const previous = 20;
  const subsidy = 6;
  const fees = 2;
  const unclaimed = subsidy + fees - claimed;
  const balance = previous + subsidy - burned - unclaimed;
  return {previous, subsidy, fees, claimed, burned, unclaimed, balance,
    total:balance + burned + unclaimed, valid:claimed >= 0 && claimed <= subsidy+fees && burned >= 0 && burned <= claimed};
}

export function adaptive(early = true) {
  const events = [...(early ? [{round:1,player:0,value:false,honest:true}] : []),
    {round:2,player:0,value:false,honest:false}, {round:2,player:1,value:true,honest:true}];
  const agree = records => new Set(records.map(e=>e.value)).size <= 1;
  return {events, atDecision:agree(events.filter(e=>e.honest)), foreverCorrect:agree(events.filter(e=>e.player===1))};
}
export function retained(resample = false) {
  const outcomes = resample ? [[false,false],[false,true],[true,false],[true,true]] : [[false,false],[true,true]];
  return {outcomes, probability:1/outcomes.length, mixed:resample ? 0.5 : 0, matchesRequest:!resample};
}
