import { useEffect, useState } from "react";
import { api } from "../api";
import type { Obj } from "../types";
import { Digest, Tree } from "./common";

/** Bind observed chain activity to each participant's independently recorded deployment evidence. */
export function EthereumShowcase({ runName, state }: { runName: string; state: Obj }) {
  const [transaction, setTransaction] = useState(new URLSearchParams(location.search).get("transaction") ?? "");
  const [chain, setChain] = useState<Obj | null>(null);
  const [error, setError] = useState("");
  useEffect(() => {
    let active = true;
    let timer: ReturnType<typeof setTimeout>;
    setChain(null);
    const query = new URLSearchParams(location.search);
    if (transaction) query.set("transaction", transaction); else query.delete("transaction");
    history.replaceState(null, "", `?${query}`);
    const refresh = async () => {
      try {
        const value = await api.chain(runName, transaction || undefined);
        if (active) { setChain(value); setError(""); }
      } catch (problem) { if (active) setError(String(problem)); }
      if (active) timer = setTimeout(refresh, 2000);
    };
    void refresh();
    return () => { active = false; clearTimeout(timer); };
  }, [runName, transaction]);
  const txLink = (hash: string) => <button type="button" className="link mono" onClick={() => setTransaction(hash)}>{hash}</button>;
  return <>
    <section className="card"><h2>Live Ethereum ballot</h2><p>{state.goal}</p>
      <p className="muted">{state.boundary}</p><p>Profile: {state.profile} · recorded evidence refreshed {new Date(state.observed_at * 1000).toLocaleTimeString()}</p>
    </section>
    {state.participants.map((participant: Obj) => <section className="card" key={participant.actor}>
      <h3>{participant.actor} · verification and deployment</h3>
      {!participant.projects.length && <p>Waiting for this agent to create or import a proposal.</p>}
      {participant.projects.map((project: Obj) => <details key={project.id}><summary>{project.id} · specification <Digest sha={project.spec_digest} /></summary><Tree value={project.specification} /></details>)}
      {participant.jobs.map((job: Obj) => <div key={job.id}>
        <p><b>{job.kind}: {job.state}</b>{job.progress && <> · {job.progress.stage} {job.progress.completed_modules ?? ""}{job.progress.total_modules ? `/${job.progress.total_modules}` : ""}</>}</p>
        {job.result?.receipt?.axes?.["host-cache"] && <p><b>Proof source: trusted host cache.</b> Generic proofs were reused; this participant did not independently replay them.</p>}
        <details><summary>Proof receipt, progress and errors</summary><Tree value={job} /></details>
      </div>)}
      {participant.deployments.map((deployment: Obj) => <p key={deployment.id}>Local deployment: {deployment.state} · <Digest sha={deployment.release_digest} /></p>)}
      {participant.contracts.map((contract: Obj) => <div key={contract.address}><p>Checked contract: <code>{contract.address}</code></p><p>Deployment transaction: {txLink(contract.transaction_hash)}</p><details><summary>Exact chain binding</summary><Tree value={contract.anchor} /></details></div>)}
      {participant.transactions.map((tx: Obj) => <p key={tx.transaction_hash}>Submitted transaction: {txLink(tx.transaction_hash)}</p>)}
      {participant.sessions.map((session: Obj) => <details key={session.context}><summary>Ballot certificate: {session.certificate ? "recorded" : "pending"}</summary><Tree value={session} /></details>)}
    </section>)}
    <section className="card"><h3>Agent communication</h3>
      <div style={{ maxHeight: "30rem", overflowY: "auto" }}>{state.messages.map((message: Obj) => <article key={message.sequence}><p><b>{message.sender} → {message.recipient}</b> · {new Date(message.at * 1000).toLocaleTimeString()}</p><p style={{ whiteSpace: "pre-wrap" }}>{message.text}</p>
        {Object.keys(message.payload).length > 0 && <details><summary>Shared artifact</summary><Tree value={message.payload} /></details>}
      </article>)}</div>
    </section>
    <section className="card"><h3>Local block explorer</h3>
      <p className="muted">Read-only RPC observations of chain 31337. Select a transaction to inspect its receipt, contract code hash and events.</p>
      {transaction && <p><button type="button" className="link" onClick={() => setTransaction("")}>← recent blocks</button></p>}
      {error && <p className="err-box">{error}</p>}
      {!chain ? <p>Loading chain…</p> : chain.state !== "available" ? <p>Chain {chain.state}. {chain.error?.message}</p> : <>
        <p>Latest block: {chain.chain.block_number} · {chain.chain.rpc_url}</p>
        {chain.blocks?.map((block: Obj) => <details key={block.hash} open><summary>Block {Number.parseInt(block.number, 16)} · {block.transactions.length} transactions</summary>
          {block.transactions.map((tx: Obj) => <p key={tx.hash}>{txLink(tx.hash)} · {tx.to ? "call" : "contract creation"}</p>)}
        </details>)}
        {chain.transaction && <><p>Transaction: <code>{chain.transaction.hash}</code></p><p>Receipt: {chain.receipt ? chain.receipt.status === "0x1" ? "succeeded" : "reverted" : "pending"}</p>
          <p>Contract: <code>{chain.contract_address}</code></p><p>Runtime keccak256: <code>{chain.runtime_code_hash}</code></p>
          <details><summary>Transaction and receipt</summary><Tree value={{ transaction: chain.transaction, receipt: chain.receipt }} /></details>
          {chain.events.map((event: Obj, index: number) => <details key={index}><summary>{event.name}</summary><Tree value={event} open={2} /></details>)}</>}
      </>}
    </section>
    <section className="card"><h3>Recent Dovetail operations</h3>{state.calls.map((call: Obj) => <details key={call.sequence}>
      <summary>{call.actor} · {call.tool} · {call.response.ok ? "completed" : "failed"}</summary><Tree value={call.response} />
    </details>)}</section>
  </>;
}
