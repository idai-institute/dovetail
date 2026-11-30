"""Local signing identities; peers supply public keys through an independently agreed roster."""
from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Literal

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat

from .encoding import canonical
from .errors import DovetailError, require
from .models import SignedRecord

Purpose = Literal["requirements", "candidate", "deployment", "ballot", "attestation", "release", "evidence"]


def signing_bytes(purpose: str, signer: str, public_key: str, subject: str, context: str) -> bytes:
    return canonical({"domain": "dovetail-signature-v1", "purpose": purpose, "signer": signer,
                      "public_key": public_key, "subject_digest": subject, "context_digest": context})


def verify(record: SignedRecord, *, purpose: Purpose, subject: str, context: str,
           trusted_keys: dict[str, str]) -> None:
    require((record.purpose, record.subject_digest, record.context_digest) == (purpose, subject, context),
            "signature_scope_mismatch", "Signature is for a different purpose, artifact or protocol instance.")
    require(trusted_keys.get(record.signer) == record.public_key, "untrusted_signer",
            "Signing key does not match the independently agreed participant roster.", signer=record.signer)
    try:
        Ed25519PublicKey.from_public_bytes(bytes.fromhex(record.public_key)).verify(
            bytes.fromhex(record.signature),
            signing_bytes(record.purpose, record.signer, record.public_key, record.subject_digest, record.context_digest))
    except (InvalidSignature, ValueError) as error:
        raise DovetailError("invalid_signature", "Signature verification failed.") from error


class KeyStore:
    def __init__(self, home: Path):
        self.root = home / "keys"
        require(not self.root.is_symlink(), "unsafe_keystore", "Keystore must not be a symbolic link.")
        self.root.mkdir(exist_ok=True, mode=0o700)
        require(self.root.stat().st_mode & 0o077 == 0, "unsafe_keystore", "Keystore must have mode 0700.")

    def _path(self, identity: str) -> Path:
        require(bool(re.fullmatch(r"[a-z][a-z0-9_-]{0,63}", identity)), "invalid_identity",
                "Identity must be a lowercase name of at most 64 characters.")
        return self.root / f"{identity}.ed25519"

    def create(self, identity: str) -> dict[str, str]:
        path = self._path(identity)
        require(not path.exists() and not path.is_symlink(), "identity_exists", "Identity already exists.")
        key = Ed25519PrivateKey.generate()
        content = key.private_bytes(Encoding.Raw, PrivateFormat.Raw, NoEncryption())
        descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(content)
            handle.flush()
            os.fsync(handle.fileno())
        return self.public(identity)

    def _key(self, identity: str) -> Ed25519PrivateKey:
        path = self._path(identity)
        require(not path.is_symlink(), "unsafe_keystore", "Signing key must not be a symbolic link.")
        require(path.is_file(), "identity_missing", "Signing identity is not available on this node.", identity=identity)
        require(path.stat().st_uid == os.getuid() and path.stat().st_mode & 0o077 == 0,
                "unsafe_keystore", "Signing key ownership or permissions are unsafe.")
        return Ed25519PrivateKey.from_private_bytes(path.read_bytes())

    def public(self, identity: str) -> dict[str, str]:
        key = self._key(identity).public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        return {"identity": identity, "public_key": key}

    def sign(self, identity: str, purpose: Purpose, subject: str, context: str) -> SignedRecord:
        key = self._key(identity)
        public = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        signature = key.sign(signing_bytes(purpose, identity, public, subject, context)).hex()
        return SignedRecord(purpose=purpose, signer=identity, public_key=public,
                            subject_digest=subject, context_digest=context, signature=signature)
