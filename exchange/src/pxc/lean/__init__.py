"""Party-side Lean toolkit: the only area that runs Lean (see docs/lean.md).

`LeanToolkit` implements `pxc.core.lean_api.LeanToolkit` over the `work/dovetail` tree created
by `pxc setup-dovetail` (`pxc.lean.workspace`).
"""
from .toolkit import LeanToolkit

__all__ = ["LeanToolkit"]
