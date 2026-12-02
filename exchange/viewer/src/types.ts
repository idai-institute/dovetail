export type Json = null | boolean | number | string | Json[] | { [k: string]: Json };
// biome-ignore lint/suspicious/noExplicitAny: keep: heterogeneous protocol audit records have no common field schema.
export type Obj = { [k: string]: any };

export interface RunSummary {
  name: string; scenario: string | null; state: string | null; expected_state: string | null;
  passed: boolean | null; title: string | null; negotiations: number; modified: number;
}

export interface Negotiation extends Obj {
  neg_id: string; client: string; provider: string; title: string; state: string; deadline_at: string | null;
  spec_version: number; round: number; decline: Obj | null; created_at: string; updated_at: string;
  specs: Obj[]; proposals: Obj[]; messages: Obj[]; reviews: Obj[]; agreement: Obj | null; events: Obj[]; runs?: Obj[];
}

export interface Party extends Obj {
  agent_id: string; role: "client" | "provider"; config: Obj;
  receipts: Obj[]; seals: Obj[]; audit: Obj[]; turns: Obj[]; tasks: Obj[]; inputs: Obj;
}

export interface Run {
  kind?: "ethereum"; ethereum?: Obj; terminal_sessions?: Obj[]; audience?: boolean;
  path: string; evidence: Obj; host: Obj;
  exchanges: { exchange_id: string; negotiations: Negotiation[]; providers: Obj[] }[];
  parties: Party[]; executor: { runs: Obj[]; reports: Obj[] };
  bench?: Obj | null;  // keep: pxbench record (result.json) when the world is a benchmark episode
}

/** One negotiation with the exchange it lives on. */
export interface Selected { exchange_id: string; neg: Negotiation }
