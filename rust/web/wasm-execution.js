export const executionInfo = {
  label: 'RUST → WEBASSEMBLY · IN YOUR BROWSER',
  hint: 'Five Rust machine states exchange messages through bounded FIFO queues in your browser. The animation replays their recorded events. No server or network participants are involved.',
  boundary: 'Those claims assume authenticated, binding bids and completed communication. This demo compiles the Rust interpreter to WebAssembly and simulates communication. The Wasm backend, browser scheduler and real payments are outside the proof. The invalid-bid scenario exercises an abort outside the 256-profile theorem.',
};

let loading;
async function load() {
  const response = await fetch(new URL('./auction.wasm', import.meta.url));
  if (!response.ok) throw new Error('Unable to load auction.wasm. Serve the complete site over HTTP or HTTPS.');
  const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {});
  return instance.exports;
}

export async function runAuction({ bids, values }) {
  for (const [items, maximum] of [[bids, 4], [values, 3]]) {
    if (!Array.isArray(items) || items.length !== 4 || items.some(n => !Number.isInteger(n) || n < 0 || n > maximum)) {
      throw new Error('Supply four bids from 0–4 and four private values from 0–3.');
    }
  }
  loading ??= load();
  const wasm = await loading;
  const pointer = wasm.run_auction(...bids, ...values);
  const result = JSON.parse(new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, pointer, wasm.result_len())));
  if (result.error) throw new Error(result.error);
  return result;
}
