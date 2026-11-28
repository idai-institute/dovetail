# Dovetail proof explorer

Local interactive companion to the [fifth-order audit](../audits/FIFTH_ORDER_META_AUDIT_2026-10-12.md).
It includes six experiments, the R1–R18 decision register, progress filters,
search, and source inspection. It uses no CDN, frontend dependency, build step,
remote API, or browser persistence.

Run from the repository root:

```sh
python3 website/serve.py --port 8765
```

Open `http://127.0.0.1:8765`. The server binds to loopback by default and only
serves the site assets and allowlisted repository source files. From another
machine, forward the port over SSH (`ssh -N -L 8765:127.0.0.1:8765 <host>`).

The team server also hosts a static copy at `http://docs.idai.internal/explorer/`,
built by `website/build_site.py` with the same allowlist.

The experiments are illustrative JavaScript calculations. They are not Lean
checking in the browser or a deployment attestation. The auction requirement
and its proof are in the repository; the [implementation record](../audits/IMPLEMENTATION_2026-10-12.md) records validation scope.
The exact Bitcoin accounting theorem was implemented in the previous round; this follow-up adds its named certificate requirement. New experiments cover adaptive decision timing and retained private randomness.

Check the finite calculations:

```sh
node --test website/models.test.mjs
```

The browser smoke test accepts an installed Playwright module path and an
optional URL; see `browser.test.cjs`. No package installation is needed when
Playwright and Chromium are already available on the host.
