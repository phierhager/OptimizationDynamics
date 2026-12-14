"""Record a private file review and generate a receipt after explicit clearance."""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
import tomllib
from pathlib import Path
from typing import Any

from public_snapshot import RECEIPT, digest, read_file, source_paths, verified_files

ROOT = Path(__file__).resolve().parent.parent
PROJECT = "docs/project.toml"
APPROVALS = ("license_approval", "release_approval")


def write_new_file(path: Path, contents: str) -> None:
    """Publish a complete file locally without overwriting an existing review or receipt."""
    with tempfile.TemporaryDirectory(dir=path.parent) as temporary:
        draft = Path(temporary) / path.name
        draft.write_text(contents, encoding="utf-8")
        path.hardlink_to(draft)


def release_metadata(root: Path) -> dict[str, str]:
    """Read the version, repository, and license of the snapshot being reviewed."""
    project = tomllib.loads(read_file(root, PROJECT).decode("utf-8"))["project"]
    metadata = {key: project[key] for key in ("version", "repository", "license")}
    if not all(isinstance(value, str) and value.strip() for value in metadata.values()):
        raise ValueError(f"{PROJECT} needs a version, repository, and license")
    return metadata


def record_review(root: Path, path: Path) -> int:
    """Write a private TOML record with every source file marked unreviewed."""
    files = sorted(source_paths(root) - {RECEIPT})
    if not {PROJECT, "LICENSE"} <= set(files):
        raise ValueError(f"Stage {PROJECT} and LICENSE with the candidate sources")
    metadata = release_metadata(root)
    lines = ["# Keep this review record private.", "[release]"]
    lines += [f"{key} = {json.dumps(value, ensure_ascii=False)}" for key, value in metadata.items()]
    lines += [f'{key} = ""' for key in APPROVALS]
    for name in files:
        lines += [
            "",
            "[[files]]",
            f"path = {json.dumps(name, ensure_ascii=False)}",
            f'sha256 = "{digest(read_file(root, name))}"',
            'disclosure = "unreviewed"',
            'evidence = ""',
            'approval = ""',
        ]
    write_new_file(path, "\n".join(lines) + "\n")
    return len(files)


def write_release_receipt(root: Path, review: dict[str, Any]) -> Path:
    """Write only approved hashes and release metadata after rechecking the exact files."""
    project = release_metadata(root)
    release = review["release"]
    if any(release[key] != value for key, value in project.items()):
        raise ValueError("The review does not match the candidate version, repository, and license")
    if not all(isinstance(release.get(key), str) and release[key].strip() for key in APPROVALS):
        raise ValueError("The release and license require explicit recorded approval")
    if project["license"] == "All rights reserved":
        raise ValueError("Set the approved public license before preparing the release receipt")

    approved: dict[str, str] = {}
    for entry in review["files"]:
        name, status = entry["path"], entry["disclosure"]
        if not isinstance(name, str) or name in approved:
            raise ValueError(f"Invalid or duplicate review entry for {name!r}")
        if status not in ("public", "public-paper") or not all(
            isinstance(entry.get(key), str) and entry[key].strip()
            for key in ("evidence", "approval")
        ):
            raise ValueError(f"{name} has not been cleared for public release")
        approved[name] = entry["sha256"]
    if not {PROJECT, "LICENSE"} <= approved.keys():
        raise ValueError(f"The review must cover {PROJECT} and LICENSE")
    verified_files(root, approved)
    receipt = {
        "version": project["version"],
        "repository": project["repository"],
        "files": approved,
    }
    output = root / RECEIPT
    write_new_file(output, json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    return output


def main(argv: list[str] | None = None) -> int:
    """Record files for review or write the receipt from a completed review."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("record", "receipt"))
    parser.add_argument("review", type=Path, help="private TOML record outside the checkout")
    args = parser.parse_args(argv)
    try:
        path = args.review.resolve()
        if path.is_relative_to(ROOT):
            raise ValueError("Keep the private review record outside the checkout")
        if args.command == "record":
            count = record_review(ROOT, path)
            print(f"Recorded {count} unreviewed files in {path}.")
        else:
            output = write_release_receipt(ROOT, tomllib.loads(path.read_text(encoding="utf-8")))
            print(f"Wrote {output.name} from the reviewed file list.")
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"Release review: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
