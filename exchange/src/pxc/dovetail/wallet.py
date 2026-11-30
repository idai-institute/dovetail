"""Local testnet signing accounts. Private key bytes never enter tool responses."""
from __future__ import annotations

import os
from pathlib import Path

from eth_account import Account

from .errors import require
from .identity import KeyStore


def wallet_path(home: Path, actor: str) -> Path:
    keys = KeyStore(home)
    keys.public(actor)
    return keys.root / f"{actor}.ethereum"


def create(home: Path, actor: str) -> dict:
    path = wallet_path(home, actor)
    require(not path.exists() and not path.is_symlink(), "wallet_exists", "This identity already has a local Ethereum signing account.")
    account = Account.create()
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as handle:
        handle.write(bytes(account.key))
        handle.flush()
        os.fsync(handle.fileno())
    directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)
    return {"identity": actor, "address": account.address, "key_ref": f"local-wallet:{actor}", "usage": "testnet only"}


def account(home: Path, actor: str):
    path = wallet_path(home, actor)
    require(path.is_file() and not path.is_symlink(), "wallet_missing", "Create this identity's testnet wallet through wallet.create.")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(descriptor, "rb") as handle:
        info = os.fstat(handle.fileno())
        require(info.st_uid == os.getuid() and info.st_mode & 0o077 == 0 and info.st_size == 32,
                "wallet_unsafe", "Wallet ownership, permissions or size are invalid.")
        return Account.from_key(handle.read(33))


def public(home: Path, actor: str) -> dict:
    value = account(home, actor)
    return {"identity": actor, "address": value.address, "key_ref": f"local-wallet:{actor}", "usage": "testnet only"}
