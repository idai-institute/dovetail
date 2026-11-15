export const executionInfo = {
  label: 'NATIVE RUST · LOCAL TCP',
  hint: 'Each run executes five Rust processes. The animation replays their recorded TCP events.',
  boundary: 'Those claims assume authenticated, binding bids and completed communication. This demo exercises native execution; it does not prove the web server, TCP transport, or real payments. The invalid-bid scenario exercises a runtime abort outside the 256-profile theorem.',
};

export async function runAuction(payload) {
  const response = await fetch('./api/auction', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(payload) });
  const result = await response.json();
  if (!response.ok) throw new Error(result.error || 'The auction could not be executed.');
  return result;
}
