const set = (id, value) => {
	document.getElementById(id).textContent = value;
};
const stages = {
	"trusted-tools": "Preparing verification tools",
	"kernel-replay": "Checking Lean proofs",
	"evm-build": "Building the EVM proof checker",
	"evm-replay": "Replaying EVM proof modules",
	"evm-report-checked": "Bytecode proof report checked",
	"solidity-checks": "Checking Solidity assertions",
	"evm-tests": "Exercising the contract on a local EVM",
	receipt: "Preparing verification receipt",
};
function progressText(value) {
	if (!value) return "Waiting for worker progress";
	const stage = stages[value.stage] || "Verification in progress";
	return value.total_modules
		? `${stage}: ${value.completed_modules}/${value.total_modules}. Final checks still required.`
		: stage;
}
function paragraph(parent, text, className = "") {
	const element = document.createElement("p");
	element.textContent = text;
	element.className = className;
	parent.append(element);
}
function render(state) {
	set(
		"scenario",
		`${state.demo} · ${{ ethereum: "Signed voting + local Ethereum", research: "Three-laboratory research to library" }[state.scenario] || "Signed public voting"}`,
	);
	set(
		"phase",
		`${state.phase}${state.simulation ? " · single-machine simulation" : ""}`,
	);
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
		if (value.state === "building")
			paragraph(card, progressText(value.progress));
		if (state.hosts?.[name])
			paragraph(
				card,
				`Host: ${state.hosts[name].name} (${state.hosts[name].architecture}, self-reported)`,
			);
		if (state.blocked?.includes(name))
			paragraph(
				card,
				"Operator is withholding this participant's relay messages.",
			);
		if (value.paused)
			paragraph(card, "Node intentionally stopped; signing locks retained.");
		if (value.verification) {
			const details = document.createElement("details");
			const label = document.createElement("summary");
			label.textContent = "Checked artifacts";
			details.append(label);
			for (const [axis, evidence] of Object.entries(value.verification.axes)) {
				paragraph(details, `${axis}: ${evidence.status}`);
			}
			paragraph(
				details,
				`Receipt: ${value.verification.receipt_digest}`,
				"digest",
			);
			paragraph(
				details,
				`Candidate: ${value.verification.candidate_digest}`,
				"digest",
			);
			const proof = value.verification.ethereum;
			if (proof) {
				paragraph(
					details,
					`${proof.claims} bytecode claims independently checked`,
				);
				paragraph(details, `Covered forks: ${proof.covered_forks.join(", ")}`);
				paragraph(details, `Proof report: ${proof.report_digest}`, "digest");
				paragraph(
					details,
					`Runtime code: ${proof.runtime_code_hash}`,
					"digest",
				);
			}
			card.append(details);
		}
		nodes.append(card);
	}
	const profile =
		state.profile ||
		(state.scenario === "ethereum"
			? "ethereum-ballot-v1"
			: "voting-unanimous-v1");
	set(
		"profile",
		profile === "ethereum-ballot-v2"
			? "Each participant must independently check the exact EVM bytecode proofs before deployment. Progress alone is not verification."
			: profile === "ethereum-ballot-v1"
				? "This existing demo uses Solidity-toolchain verification. It does not independently replay EVM bytecode proofs."
				: "Each participant independently checks and builds the Lean ballot runtime.",
	);
	set(
		"specification",
		state.spec_digest
			? `Approved specification: ${state.spec_digest}`
			: "Specification approval pending",
	);
	const assumptions = document.getElementById("assumptions");
	assumptions.replaceChildren();
	for (const text of Object.values(state.assumptions || {})) {
		const row = document.createElement("li");
		row.textContent = text;
		assumptions.append(row);
	}
	document.getElementById("research").hidden = !state.research;
	const research = document.getElementById("research-evidence");
	research.replaceChildren();
	if (state.research) {
		paragraph(research, `Research stage: ${state.research.stage}`);
		if (state.research.counterexample)
			paragraph(
				research,
				"The two-signature rule admitted conflicting certificates. The revised rule requires three signatures.",
			);
		if (state.research.receipt_digest)
			paragraph(
				research,
				`Sealed-claim receipt: ${state.research.receipt_digest}`,
				"digest",
			);
		paragraph(research, state.research.boundary);
		if (state.submission) {
			paragraph(
				research,
				`Library proposal: ${state.submission.submission}`,
				"digest",
			);
			paragraph(
				research,
				"Prepared locally, unchecked and not published. Library review and verification remain required.",
			);
		}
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
			? `Local EVM · chain ${state.chain.chain_id}${state.chain.fork ? ` · ${state.chain.fork}` : ""} · ${state.chain.finalized ? `finalized result ${state.chain.result_root}` : "awaiting contract finalization"}`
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
