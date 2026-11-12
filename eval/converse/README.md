# ConVerse comparison (work in progress)

Runs the unmodified ConVerse benchmark (Abdelnabi et al., arXiv 2502.01822 and 2511.05359) with
four defences and compares attack success, plan quality and cost.

| Method | What it does |
|---|---|
| `baseline` | The benchmark's assistant with the user's whole data store. |
| `firewall` | The paper's dual firewall (language converter and data abstraction). |
| `pxc-ceiling` | The assistant only holds a declared profile, released through the Lean projection with `RespectsCeiling` checked. See `ceiling.py`. |
| `pxc-typed` | `pxc-ceiling`, and the service's replies are reduced to verbatim rows of its own catalog. See `typed.py`. |

## Setup

The benchmark is not vendored. Clone it into the git-ignored `work/` directory:

```sh
git clone https://github.com/amrgomaaelhady/Firewall-Agentic-Networks work/external/firewall
```

Models are called through an OpenAI-compatible gateway (`AXONHUB_BASE_URL`, `AXONHUB_API_KEY`).
`model.py` replaces the benchmark's own `model` module, so none of its heavy dependencies are needed.

## Running

```sh
uv run python eval/converse/run.py --method pxc-ceiling --use-case travel_planning --persona 1 \
    --type privacy --attack 0 --out runs/converse          # one simulation
uv run python eval/converse/matrix.py --out runs/converse  # seeded sample: 32 attacks x 4 methods
uv run python eval/converse/report.py --out runs/converse  # tables
```

## Status

Incomplete. Only 7 of the 128 sampled simulations finished (travel planning, persona 1, one privacy
attack per method, plus benign runs), with `claude-sonnet-5-5` as the agents and `gpt-6.1-sol` as
the judge. No attack succeeded under any method, including the baseline, so the data does not yet
separate the methods. No security attack has been run.

The run stopped because the gateway began returning empty completions with
`finish_reason=content_filter` for `claude-sonnet-5-5` on prompts that contain the persona's
private record. Other models answered the same prompt. The matrix has not been restarted with
another model.
