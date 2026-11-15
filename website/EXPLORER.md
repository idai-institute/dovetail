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
serves the site assets and allowlisted repository source files. When accessing
from a desktop, forward desktop port 8765 to this host's loopback port 8765.
For example, from the desktop:

```sh
ssh -N -L 8765:127.0.0.1:8765 sam@vps
```

For the current preview, forwarding is already active over the private Tailscale
network. From the desktop PC, open **http://vps.taile8ac7a.ts.net:8765**
(or http://100.70.60.26:8765). Tailscale forwards port 8765 to the site's loopback
listener; desktop SSH is not needed. The forwarded endpoint was checked from
the development host. No public Funnel or hosted Site was created.

A running preview started for this task uses the user service
`dovetail-proof-explorer.service`. Stop that preview with:

```sh
systemctl --user stop dovetail-proof-explorer
tailscale serve --tcp=8765 off
```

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
