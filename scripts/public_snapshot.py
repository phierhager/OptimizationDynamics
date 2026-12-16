"""Verify exactly the source files approved for a public snapshot."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path, PurePosixPath

RECEIPT = "release-files.json"
BUILD_DIRS = {
    ".git",
    ".lake",
    ".mypy_cache",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
}


def read_file(root: Path, name: str) -> bytes:
    """Read an ordinary descendant file, rejecting Git metadata and symlinks."""
    relative = PurePosixPath(name)
    if (
        not relative.parts
        or relative.is_absolute()
        or str(relative) != name
        or ".." in relative.parts
        or BUILD_DIRS.intersection(relative.parts)
        or "\\" in name
    ):
        raise ValueError(f"Invalid source path {name!r}")
    path = root
    for part in relative.parts:
        path /= part
        if path.is_symlink():
            raise ValueError(f"Snapshot contains a symlink at {name}")
    if not path.is_file():
        raise ValueError(f"Expected an ordinary file at {name}")
    return path.read_bytes()


def source_paths(root: Path) -> set[str]:
    """List tracked paths in Git or files in a clean local staging directory."""
    if (root / ".git").exists():
        listing = subprocess.check_output(["git", "ls-files", "-z", "--cached"], cwd=root)
        return {os.fsdecode(name) for name in listing.split(b"\0") if name}

    def fail(error: OSError) -> None:
        raise error

    result: set[str] = set()
    for directory, dirs, files in os.walk(root, onerror=fail):
        dirs[:] = [name for name in dirs if name not in BUILD_DIRS]
        for name in dirs:
            path = Path(directory, name)
            if path.is_symlink():
                raise ValueError(f"Snapshot contains a symlink at {path.relative_to(root)}")
        result.update(Path(directory, name).relative_to(root).as_posix() for name in files)
    return result


def digest(contents: bytes) -> str:
    """Hash the exact reviewed bytes."""
    return hashlib.sha256(contents).hexdigest()


def verified_files(root: Path, expected: dict[str, str]) -> dict[str, bytes]:
    """Check that the file list and contents match the reviewed manifest."""
    actual = source_paths(root) - {RECEIPT}
    extra, missing = sorted(actual - expected.keys()), sorted(expected.keys() - actual)
    if extra or missing:
        raise ValueError(f"Snapshot files differ from review (extra={extra}, missing={missing})")
    contents = {name: read_file(root, name) for name in sorted(actual)}
    for name, data in contents.items():
        if digest(data) != expected[name]:
            raise ValueError(f"{name} changed after review")
    return contents


def verify_receipt(root: Path) -> tuple[str, str]:
    """Verify the public receipt. Return its release version and repository."""
    receipt = json.loads(read_file(root, RECEIPT))
    version, repository = receipt["version"], receipt["repository"]
    if not isinstance(version, str) or not isinstance(repository, str):
        raise ValueError("Invalid version or repository in the public receipt")
    verified_files(root, receipt["files"])
    return version, repository


def verified_current(root: Path) -> str:
    """Use a clean immutable repository snapshot for continuously verified public documentation."""
    # Publicly observed ledgers are independently validated against their providers. They may
    # be ahead of a protected default branch while the data-only synchronization PR is checked.
    changed = subprocess.check_output(["git", "status", "--porcelain"], cwd=root, text=True)
    observed = {
        "registry/reviews.json",
        "registry/publications.json",
        "registry/publication-intents.json",
    }
    if any(line[3:] not in observed for line in changed.splitlines()):
        raise ValueError("Verified current documentation requires a clean committed source tree")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()


def main() -> int:
    """Verify the current public checkout."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="?", default=Path.cwd())
    args = parser.parse_args()
    try:
        version, repository = verify_receipt(args.checkout.resolve())
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"Snapshot: {error}", file=sys.stderr)
        return 1
    print(f"Verified the reviewed source snapshot for {repository} v{version}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
