"""Verify live academic documentation and theorem citations against the deployed artifact."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import time
import urllib.request
from pathlib import PurePosixPath
from typing import cast
from urllib.parse import quote, urlsplit


def fetch(url: str, limit: int) -> bytes:
    """Fetch bounded public content without loading any publishing credential."""
    request = urllib.request.Request(url, headers={"User-Agent": "scholarly-site-verifier/1.0"})
    with urllib.request.urlopen(request, timeout=30) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError("Deployed content exceeds its verification size limit")
    return cast(bytes, data)


def verify(base: str, manifest_sha256: str) -> int:
    """Check actual served bytes for the homepage, mathematics, registry, assets and citations."""
    parsed = urlsplit(base)
    if parsed.scheme != "https" or parsed.username or parsed.query or parsed.fragment:
        raise ValueError("Use the public HTTPS deployment URL")
    if not re.fullmatch(r"[0-9a-f]{64}", manifest_sha256):
        raise ValueError("Supply the exact build artifact manifest hash")
    base = base.rstrip("/") + "/"
    manifest_bytes = fetch(base + "site-manifest.json?build=" + manifest_sha256, 8 * 1024**2)
    if hashlib.sha256(manifest_bytes).hexdigest() != manifest_sha256:
        raise ValueError("The live deployment does not match the built academic site")
    manifest = json.loads(manifest_bytes)
    if not re.fullmatch(r"[0-9a-f]{40}", manifest.get("source_commit", "")):
        raise ValueError("Public documentation must identify its committed source snapshot")
    required = {
        "index.html",
        "mathematics.html",
        "results.html",
        "sources.html",
        "registry/index.html",
        "registry/catalogue.json",
    }
    if not required <= set(manifest["checks"]):
        raise ValueError("The deployment omits academic documentation or its permanent registry")
    for name in manifest["checks"]:
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or str(path) != name:
            raise ValueError("Invalid deployed file path")
        data = fetch(base + quote(name, safe="/") + "?build=" + manifest_sha256, 64 * 1024**2)
        if hashlib.sha256(data).hexdigest() != manifest["files"].get(name):
            raise ValueError(f"Live file differs from the verified artifact: {name}")
    return len(manifest["checks"])


def main() -> None:
    """Allow bounded CDN propagation retries after a successful Pages deployment."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    for attempt in range(6):
        try:
            count = verify(args.base, args.manifest_sha256)
            print(f"Verified {count} live academic, registry, citation and asset files.")
            return
        except (OSError, ValueError):
            if attempt == 5:
                raise
            time.sleep(10)


if __name__ == "__main__":
    main()
