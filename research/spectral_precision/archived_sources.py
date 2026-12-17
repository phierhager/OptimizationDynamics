"""Bind historical timings to original source while selected APIs acquire versions.

Only the enumerated study/commit/file triples may differ from live sources.
Their original Git blobs must still match exactly. Every other source keeps
both the live-file and immutable-blob checks.
"""

from __future__ import annotations

import hashlib
import re
import subprocess
from pathlib import Path

from verify_precision import require

PATH_FILES = frozenset(
    f"research/spectral_precision/{name}" for name in ("runner_paths.py", "verify_runner.py")
)
POLICY_FILES = frozenset(
    f"research/spectral_precision/{name}"
    for name in (
        "robust_paths.py",
        "verify_robust_paths.py",
        "robust_precision.py",
        "verify_robust_precision.py",
    )
)
ARCHIVES = {
    "selection-precision-resources-v1": (
        "45e0b58699dc53ce93740abf5a55641820cc1231",
        PATH_FILES,
    ),
    "robust-selection-resources-v1": (
        "9c61d6237569d7a2c9e814b05dc0286df0ce0252",
        PATH_FILES | POLICY_FILES,
    ),
    "squared-selection-resources-v1": (
        "59b1d32e8f157733e3cfa8cb5b6567c55eb93240",
        PATH_FILES | POLICY_FILES,
    ),
}


def admit_source(root: Path, path: str, digest: str, commit: str, protocol: str) -> None:
    """Check one project source against its live version or explicit historical API."""
    require(
        isinstance(commit, str) and bool(re.fullmatch(r"[0-9a-f]{40}", commit)),
        "invalid source commit",
    )
    require(
        isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest)),
        "invalid source digest",
    )
    archive = ARCHIVES.get(protocol)
    historical = archive is not None and commit == archive[0] and path in archive[1]
    if not historical:
        require(
            hashlib.sha256((root / path).read_bytes()).hexdigest() == digest,
            f"source differs from measurement: {path}",
        )
    blob = subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=root)
    require(hashlib.sha256(blob).hexdigest() == digest, "immutable historical source differs")
