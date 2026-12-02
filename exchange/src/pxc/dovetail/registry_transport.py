"""Bounded registry downloads with GitHub private-release authentication."""
from __future__ import annotations

import json
import os
import re
import subprocess
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from tuf.api.exceptions import DownloadHTTPError
from tuf.ngclient.fetcher import FetcherInterface

from .errors import DovetailError, require


class Redirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        require(urllib.parse.urlsplit(newurl).scheme == "https", "registry_transport_unsafe", "Registry downloads cannot redirect to plaintext transport.")
        redirected = super().redirect_request(request, fp, code, message, headers, newurl)
        if redirected is not None:
            redirected.remove_header("Authorization")
        return redirected


def github_token():
    token = os.environ.get("DOVETAIL_GITHUB_TOKEN") or os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        return token
    try:
        result = subprocess.run(["gh", "auth", "token", "--hostname", "github.com"], capture_output=True, text=True, timeout=10)
        return result.stdout.strip() if result.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        return None


def validate_url(url: str):
    parsed = urllib.parse.urlsplit(url)
    require(not parsed.username and not parsed.password and not parsed.query and not parsed.fragment,
            "registry_url_invalid", "Registry locations cannot contain credentials, query strings or fragments.")
    if parsed.scheme == "github":
        require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", parsed.netloc + parsed.path) is not None,
                "registry_url_invalid", "Use github://owner/repository for a GitHub registry.")
    else:
        require(parsed.scheme == "https" and bool(parsed.netloc)
                or parsed.scheme == "file" and not parsed.netloc and Path(parsed.path).is_absolute()
                or parsed.scheme == "http" and parsed.hostname in {"127.0.0.1", "localhost", "::1"},
                "registry_url_invalid", "Use HTTPS, a local file directory, or loopback HTTP for a test registry.")


class Transport(FetcherInterface):
    def __init__(self, base: str):
        validate_url(base)
        self.base = base.rstrip("/")
        self.github = self.base.removeprefix("github://") if self.base.startswith("github://") else None
        self.token = github_token() if self.github else None
        self.release = None
        self.releases = {}

    def http(self, url: str, *, binary=False):
        headers = {"User-Agent": "dovetail-registry/1", "Accept": "application/octet-stream" if binary else "application/vnd.github+json"}
        if self.token and urllib.parse.urlsplit(url).hostname == "api.github.com":
            headers["Authorization"] = "Bearer " + self.token
        try:
            with urllib.request.build_opener(Redirect()).open(urllib.request.Request(url, headers=headers), timeout=30) as response:
                while chunk := response.read(65536):
                    yield chunk
        except urllib.error.HTTPError as error:
            raise DownloadHTTPError("Registry download failed", error.code) from None

    def api(self, suffix):
        buffer = bytearray()
        try:
            for chunk in self.http(f"https://api.github.com/repos/{self.github}/releases" + suffix):
                buffer.extend(chunk)
                require(len(buffer) <= 8_388_608, "registry_response_limit", "GitHub release metadata exceeded its size budget.")
        except DownloadHTTPError as error:
            if error.status_code in {401, 403, 404}:
                raise DovetailError("registry_access_unavailable", "GitHub refused access to this registry. For a private repository, authenticate gh or set DOVETAIL_GITHUB_TOKEN with read access; also check API rate limits.",
                                    details={"repository": self.github, "status": error.status_code}) from error
            raise
        return json.loads(buffer)

    def latest(self):
        if self.release is None:
            values = self.api("?per_page=100")
            matches = [value for value in values if not value["draft"] and not value["prerelease"]
                       and value["tag_name"].startswith("library-v")]
            require(bool(matches), "registry_unpublished", "The default repository has no published library release yet.")
            self.release = max(matches, key=lambda value: value["published_at"])
        return self.release

    def asset(self, name: str, release: str | None = None):
        if release is None:
            info = self.latest()
        else:
            require(re.fullmatch(r"library-v[A-Za-z0-9._-]+", release) is not None, "registry_release_invalid", "Unexpected library release tag.")
            if release not in self.releases:
                self.releases[release] = self.api("/tags/" + release)
            info = self.releases[release]
        found = next((value for value in info["assets"] if value["name"] == name), None)
        if found is None:
            raise DownloadHTTPError("Registry asset is absent", 404)
        require(isinstance(found["id"], int), "registry_release_invalid", "Unexpected release asset identity.")
        return self.http(f"https://api.github.com/repos/{self.github}/releases/assets/{found['id']}", binary=True)

    def _fetch(self, url):
        prefix = self.base + "/"
        require(url.startswith(prefix), "registry_transport_unsafe", "Registry request escaped its configured origin.")
        relative = url[len(prefix):]
        require(re.fullmatch(r"(?:metadata|targets)/[A-Za-z0-9._-]+", relative) is not None,
                "registry_path_invalid", "Registry download path must be a flat metadata or target filename.")
        if self.github:
            return self.asset(relative.split("/", 1)[1])
        if self.base.startswith("file://"):
            path = Path(urllib.parse.unquote(urllib.parse.urlsplit(self.base).path)) / relative
            if not path.is_file():
                raise DownloadHTTPError("Registry file is absent", 404)
            require(not path.is_symlink(), "registry_path_invalid", "Local registry downloads cannot be symbolic links.")
            return self.file(path)
        return self.http(url, binary=True)

    @staticmethod
    def file(path):
        with path.open("rb") as handle:
            while chunk := handle.read(65536):
                yield chunk

    def target(self, info, maximum: int):
        require(info.length <= maximum, "registry_target_limit", "Registry target exceeds its download budget.")
        name = info.path
        require(re.fullmatch(r"[A-Za-z0-9._-]+", name) is not None, "registry_path_invalid", "Unexpected target filename.")
        hashed = info.hashes["sha256"] + "." + name
        if self.github:
            iterator = self.asset(hashed, (info.custom or {}).get("release"))
        else:
            iterator = self.fetch(self.base + "/targets/" + hashed)
        data = bytearray()
        try:
            for chunk in iterator:
                data.extend(chunk)
                require(len(data) <= info.length, "registry_target_limit", "Registry target exceeded its authenticated length.")
        except OSError as error:
            raise DovetailError("registry_unavailable", "Registry target download failed; no artifact was installed.") from error
        info.verify_length_and_hashes(bytes(data))
        return bytes(data)
