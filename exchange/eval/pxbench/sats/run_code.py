"""Run an author's mechanism file on many requests, in a separate process (`python -I`).

    python -I run_code.py <mechanism.py> <requests.json> <out.json>

Each request is {"others": [...], "bid": [...]}; the file must define run(request) -> {"bundle", "payment"}.
Writes a list with one entry per request: the output, or {"error": "..."}."""
import json
import runpy
import sys


def main() -> None:
    path, requests_path, out_path = sys.argv[1:4]
    try:
        mod = runpy.run_path(path)
        run = mod["run"]
    except Exception as error:  # noqa: BLE001 - report any load failure
        json.dump([{"error": f"load: {type(error).__name__}: {error}"}], open(out_path, "w"))
        return
    out = []
    for req in json.load(open(requests_path)):
        try:
            got = run(req)
            out.append({"bundle": list(got["bundle"]), "payment": str(got["payment"])})
        except Exception as error:  # noqa: BLE001
            out.append({"error": f"{type(error).__name__}: {error}"[:300]})
    json.dump(out, open(out_path, "w"))


if __name__ == "__main__":
    main()
