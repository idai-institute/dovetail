"""No-network Lean workers with read-only toolchains and no access to node secrets."""
from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

from .errors import require


class LeanSandbox:
    def __init__(self, repository: Path):
        self.repository = repository.resolve()
        require(shutil.which("bwrap") is not None, "sandbox_unavailable",
                "Bubblewrap is required for untrusted Lean. Install it before running authored candidates.")
        result = subprocess.run(["elan", "which", "lean"], cwd=self.repository, capture_output=True, text=True, timeout=10, check=True)
        self.lean = Path(result.stdout.strip()).resolve()
        self.toolchain = self.lean.parent.parent
        self.libraries = sorted({path.resolve() for path in (repository / ".lake/packages").glob("*/.lake/build/lib/lean")
                                 if path.is_dir()}) + [(repository / ".lake/build/lib/lean").resolve()]
        self.checker = (repository / ".lake/build/bin/dovetail-audit").resolve()

    def command(self, workspace: Path, arguments: list[str], *, checker: bool = False,
                sealed: Path | None = None) -> list[str]:
        command = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv"]
        for path in (Path("/usr"), Path("/lib"), Path("/lib64"), self.toolchain, *self.libraries):
            if path.exists():
                command += ["--ro-bind", str(path), str(path)]
        command += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--dir", "/empty-home",
                    "--setenv", "HOME", "/empty-home", "--setenv", "PATH", str(self.toolchain / "bin") + ":/usr/bin:/bin",
                    "--setenv", "LEAN_SYSROOT", str(self.toolchain), "--setenv", "LEAN_NUM_THREADS", "1",
                    "--setenv", "LEAN_PATH", "/library:" + ":".join(map(str, self.libraries)),
                    "--setenv", "LC_ALL", "C", "--chdir", "/work"]
        if checker:
            command += ["--ro-bind", str(workspace.resolve()), "/work"]
        else:
            command += ["--ro-bind", str(workspace.resolve()), "/inputs", "--size", "134217728", "--tmpfs", "/work"]
        if sealed is not None:
            command += ["--ro-bind", str(sealed.resolve()), "/sealed"]
        # keep: Lean resolves a package root once; generated modules and trusted
        # keep: Dovetail imports must share one read-only root, never a writable overlay.
        command += ["--dir", "/library", "--dir", "/library/Dovetail", "--dir", "/library/Dovetail/Generated"]
        library = (self.repository / ".lake/build/lib/lean").resolve()
        for path in sorted(library.iterdir()):
            if path.name != "Dovetail":
                command += ["--ro-bind", str(path), "/library/" + path.name]
        for path in sorted((library / "Dovetail").iterdir()):
            if path.name != "Generated":
                command += ["--ro-bind", str(path), "/library/Dovetail/" + path.name]
        for name, root in (("Requirements", sealed), ("Requirements", workspace if checker and sealed is None else None),
                           ("Candidate", workspace if checker else None)):
            if root is not None:
                path = root / f"Dovetail/Generated/{name}.olean"
                if path.is_file():
                    require(not path.is_symlink(), "artifact_corrupt", "Generated modules must be regular files.")
                    command += ["--ro-bind", str(path.resolve()), f"/library/Dovetail/Generated/{name}.olean"]
        if checker:
            require(self.checker.is_file(), "checker_missing", "Build the trusted audit backend first.")
            command += ["--ro-bind", str(self.checker), "/trusted/checker", "--", "/trusted/checker", *arguments]
        else:
            require("-o" in arguments, "compiler_output_required", "Isolated compilation must name its one exported module.")
            output = arguments[arguments.index("-o") + 1]
            script = 'compiler=$1; output=$2; shift 2; cp -R /inputs/. /work/; "$compiler" -t0 -j1 "$@" 1>&2; base64 -w0 "$output"'
            command += ["--", "/usr/bin/prlimit", "--fsize=33554432:33554432", "--core=0:0", "--",
                        "/usr/bin/sh", "-eu", "-c", script, "dovetail-compiler", str(self.lean), output, *arguments]
        return command


def proof_lock_path() -> Path:
    root = Path(f"/run/user/{os.getuid()}")
    require(root.is_dir() and root.stat().st_uid == os.getuid(), "resource_scope_unavailable",
            "A local systemd user runtime directory is required for bounded proof jobs.")
    return root / "dovetail-proof.lock"
