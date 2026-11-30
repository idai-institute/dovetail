const set = (id, value) => {
	document.getElementById(id).textContent = value;
};
function render(state) {
	set(
		"scenario",
		`${state.demo} · ${state.scenario === "ethereum" ? "Signed voting + local Ethereum" : "Signed public voting"}`,
	);
	set("phase", state.phase);
	const age = Math.max(0, Math.floor(Date.now() / 1000 - state.updated_at));
	set(
		"updated",
		`Last recorded step ${age}s ago${age > 30 ? " · waiting for operator or build" : ""}`,
	);
	const nodes = document.getElementById("nodes");
	nodes.replaceChildren();
	for (const [name, value] of Object.entries(state.nodes)) {
		const card = document.createElement("article");
		for (const [tag, text] of [
			["h2", name],
			["p", value.state],
			[
				"p",
				value.choice === null
					? "Ballot pending"
					: `Ballot: ${state.choices[value.choice]}`,
			],
			[
				"p",
				value.release_digest
					? `Verified release: ${value.release_digest}`
					: "Independent verification pending",
			],
		]) {
			const element = document.createElement(tag);
			element.textContent = text;
			if (text.startsWith("Verified release:")) element.className = "digest";
			card.append(element);
		}
		nodes.append(card);
	}
	set(
		"winner",
		state.certificate
			? `${state.choices[state.certificate.winner]} wins`
			: "No certified result yet",
	);
	set(
		"certificate",
		state.certificate
			? `Certificate: ${state.certificate.certificate_digest}`
			: "Every participant must attest the same complete set of signed ballots.",
	);
	set(
		"chain",
		state.chain
			? `Local EVM · chain ${state.chain.chain_id} · ${state.chain.finalized ? `finalized result ${state.chain.result_root}` : "awaiting contract finalization"}`
			: "",
	);
	set(
		"error",
		state.error ? `${state.error.code}: ${state.error.message}` : "",
	);
	set("boundary", state.boundary);
	const events = document.getElementById("events");
	events.replaceChildren();
	for (const event of state.events) {
		const row = document.createElement("li");
		row.textContent = `${new Date(event.at * 1000).toLocaleTimeString()} — ${event.message}`;
		events.append(row);
	}
}
async function poll() {
	try {
		const response = await fetch("/status", { cache: "no-store" });
		if (!response.ok) throw new Error("Demo snapshot is unavailable.");
		render(await response.json());
	} catch (error) {
		set("error", `${error.message} Retrying…`);
	}
	setTimeout(poll, 1500);
}
poll();
