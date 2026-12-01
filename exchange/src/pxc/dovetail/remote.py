"""Operator-selected SSH sessions invoke only Dovetail's typed CLI on each participant host."""
from __future__ import annotations

import shlex
from pathlib import PurePosixPath

from pydantic import Field, field_validator

from .encoding import canonical, decode
from .errors import DovetailError, require
from .models import Contract
from .process import run


class Target(Contract):
    ssh: str | None = Field(default=None, pattern=r"^[A-Za-z0-9][A-Za-z0-9_.@-]{0,253}$")
    repository: str
    python: str
    home: str

    @field_validator("repository", "python", "home")
    @classmethod
    def absolute_path(cls, value):
        require(value.startswith("/") and "\x00" not in value and "\n" not in value
                and ".." not in PurePosixPath(value).parts and len(value) <= 2048,
                "target_path_invalid", "Participant paths must be explicit absolute paths without traversal.")
        return value


class RemoteNode:
    def __init__(self, target: Target, home: str, actor: str):
        self.target, self.home, self.actor = target, home, actor

    def invoke(self, tool: str, arguments: dict | None = None):
        target = self.target
        command = ["env", "PXC_DOVETAIL_SOURCE=" + target.repository,
                   "PYTHONPATH=" + target.repository + "/exchange/src", target.python, "-m", "pxc.dovetail.cli",
                   "--home", self.home, "--identity", self.actor, "call", tool, "--json", "-"]
        if target.ssh:
            command = ["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes", "-o", "ConnectTimeout=8",
                       "--", target.ssh, shlex.join(command)]
        try:
            result = run(command, input_data=canonical(arguments or {}), timeout=60, output_limit=2_097_152)
            response = decode(result["stdout"])
            require(isinstance(response, dict) and response.get("schema_version") == "dovetail-response-v1"
                    and response.get("tool") == tool and isinstance(response.get("ok"), bool),
                    "remote_response_invalid", "The participant did not return this Dovetail tool's response.")
            payload = response.get("result" if response["ok"] else "error")
            require(isinstance(payload, dict) and (response["ok"] or
                    (isinstance(payload.get("code"), str) and isinstance(payload.get("message"), str))),
                    "remote_response_invalid", "The participant returned a malformed tool result.")
            require(not response["ok"] or result["returncode"] == 0,
                    "remote_exit_failed", "The participant exited unsuccessfully after reporting success.")
            return response
        except (DovetailError, OSError) as error:
            return {"schema_version": "dovetail-response-v1", "tool": tool, "ok": False,
                    "error": {"code": "participant_unavailable", "message": "The participant could not complete its Dovetail call.",
                              "retryable": True, "details": {"participant": self.actor,
                                  "cause": error.code if isinstance(error, DovetailError) else type(error).__name__}}}

    def close(self):
        pass
