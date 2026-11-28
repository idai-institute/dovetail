// keep: Run after build_auction_site.py: node tests/test_auction_wasm.mjs SITE_DIRECTORY
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { resolve, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { createHash } from 'node:crypto';

const directory = resolve(process.argv[2]);
const bytes = await readFile(join(directory, 'auction.wasm'));
const module = await WebAssembly.compile(bytes);
assert.deepEqual(WebAssembly.Module.imports(module), [], 'Static build must not require host services');
const wasm = (await WebAssembly.instantiate(module, {})).exports;
function run(bids, values) {
  const pointer = wasm.run_auction(...bids, ...values);
  return JSON.parse(new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, pointer, wasm.result_len())));
}

let count = 0;
for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) for (let c = 0; c < 5; c++) for (let d = 0; d < 5; d++) {
  const bids = [a, b, c, d];
  const values = bids.map(n => Math.min(n, 3));
  const result = run(bids, values);
  assert.equal(result.error, undefined);
  assert.equal(result.trace.transport, 'wasm-fifo');
  assert.deepEqual(result.trace.faults, []);
  const completions = result.trace.events.filter(e => e.kind === 'complete');
  assert.equal(completions.length, 5);
  const aborted = bids.includes(4);
  const winner = bids.indexOf(Math.max(...bids));
  const price = [...bids].sort((x, y) => y - x)[1];
  assert.deepEqual(result.settlement, aborted ? { status: 'aborted', winner: null, price: null, utilities: [0, 0, 0, 0] } : {
    status: 'settled', winner, price, utilities: values.map((value, i) => i === winner ? value - price : 0),
  });
  assert.ok(completions.every(e => e.status.value === (aborted ? 16 : winner * 4 + price)));
  assert.equal(result.trace.events.filter(e => e.kind === 'delivered').length, 8);
  assert.equal(result.trace.events.filter(e => e.kind === 'emitted').length, aborted ? 0 : 1);
  count++;
}
assert.deepEqual(run([3, 2, 2, 0], [1, 3, 2, 0]).settlement.utilities, [-1, 0, 0, 0]);
assert.ok(run([5, 0, 0, 0], [0, 0, 0, 0]).error);
assert.ok(run([0, 0, 0, 0], [4, 0, 0, 0]).error);

// keep: Exercise the actual browser transport adapter, including lazy loading and
// validation, without requiring a browser or substituting auction arithmetic.
let fetches = 0;
globalThis.fetch = async url => {
  assert.equal(String(url), pathToFileURL(join(directory, 'auction.wasm')).href);
  fetches++;
  return new Response(bytes);
};
const { runAuction } = await import(pathToFileURL(join(directory, 'execution.js')));
for (let repeat = 0; repeat < 3; repeat++) {
  const result = await runAuction({ bids: [3, 1, 2, 0], values: [3, 1, 2, 0] });
  assert.equal(result.settlement.price, 2);
}
assert.equal(fetches, 1);
await assert.rejects(runAuction({ bids: [-1, 0, 0, 0], values: [0, 0, 0, 0] }));
const manifest = JSON.parse(await readFile(join(directory, 'build.json'), 'utf8'));
for (const [file, sha] of Object.entries(manifest.files)) {
  assert.equal(createHash('sha256').update(await readFile(join(directory, file))).digest('hex'), sha);
}
const html = await readFile(join(directory, 'index.html'), 'utf8');
assert.ok(!/(?:href|src)="\//.test(html), 'Assets must work under a GitHub project prefix');
assert.ok(!(await readFile(join(directory, 'execution.js'), 'utf8')).includes('/api/'));
console.log(`Passed ${count} real Wasm executions, browser adapter, validation, artifact hashes and relative URLs.`);
