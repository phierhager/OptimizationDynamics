"""Generate doc-gen4 pages for the reviewed project's modules."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

from check_imports import scan_imports
from public_snapshot import (
    RECEIPT,
    digest,
    read_file,
    source_paths,
    verified_current,
    verify_receipt,
)

ROOT = Path(__file__).resolve().parent.parent
API_OUTPUT = Path("docbuild/.lake/release-api")


def inputs_fingerprint(root: Path) -> str:
    """Key API caches by mathematical sources, build pins, bibliography and generator code."""
    paths = {p for p in source_paths(root) if p.endswith(".lean")}
    paths.update(
        {
            "lean-toolchain",
            "lake-manifest.json",
            "docbuild/lakefile.toml",
            "docbuild/lake-manifest.json",
            "docs/references.bib",
            "docs/project.toml",
            "scripts/build_api.py",
        }
    )
    return digest(
        json.dumps({p: digest(read_file(root, p)) for p in sorted(paths)}, sort_keys=True).encode()
    )


def build_api(root: Path, *, preview: bool, current: bool = False) -> None:
    """Run the pinned generator on the project corpus, using a fresh index database."""
    project = tomllib.loads((root / "docs/project.toml").read_text(encoding="utf-8"))["project"]
    repository, version = project["repository"], project["version"]
    receipt_hash = None
    revision = None
    if current:
        revision = verified_current(root)
    elif not preview:
        if verify_receipt(root) != (version, repository):
            raise ValueError("The documentation inputs differ from the approved release")
        receipt_hash = digest((root / RECEIPT).read_bytes())
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()

    docbuild = root / "docbuild"
    output = root / API_OUTPUT
    if output.exists() and current:
        stamp = json.loads((output / "release-build.json").read_text())
        if stamp.get("inputs_sha256") == inputs_fingerprint(root) and stamp.get("source_commit"):
            print("Reused API documentation with matching immutable mathematical inputs.")
            return
        raise ValueError("Cached API documentation does not match the current mathematical inputs")
    if output.exists():
        raise ValueError(
            f"Move the previous generated API output aside before rebuilding: {output}"
        )
    graph = scan_imports(root)
    if not graph:
        raise ValueError("No project modules found")
    subprocess.run(["lake", "build", "--wfail"], cwd=root, check=True)
    subprocess.run(["lake", "build", "--wfail", "+OptimizationDynamics.All"], cwd=root, check=True)
    tool = json.loads(
        subprocess.check_output(["lake", "query", "--json", "doc-gen4:exe"], cwd=docbuild)
    )
    output.parent.mkdir(exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="lig-api-", dir=output.parent) as temp:
        build_dir = Path(temp) / "build"
        build_dir.mkdir()
        command = ["lake", "env", tool]
        subprocess.run(
            [*command, "bibPrepass", "--build", str(build_dir), str(root / "docs/references.bib")],
            cwd=docbuild,
            check=True,
        )
        for module in sorted(graph):
            path = module.replace(".", "/") + ".lean"
            source = (
                (root / path).as_uri()
                if preview
                else f"https://github.com/{repository}/blob/{revision}/{path}"
            )
            subprocess.run(
                [*command, "single", "--build", str(build_dir), module, "api-docs.db", source],
                cwd=docbuild,
                check=True,
            )
        subprocess.run(
            [*command, "fromDb", "--build", str(build_dir), str(build_dir / "api-docs.db")],
            cwd=docbuild,
            check=True,
        )
        (build_dir / "release-build.json").write_text(
            json.dumps(
                {
                    "receipt_sha256": receipt_hash,
                    "source_commit": revision,
                    "inputs_sha256": inputs_fingerprint(root),
                },
                sort_keys=True,
            ),
            encoding="utf-8",
        )
        (build_dir / "api-docs.db").unlink()
        build_dir.rename(output)
    print(f"Generated API pages for {len(graph)} project modules.")


def main(argv: list[str] | None = None) -> int:
    """Build the released API reference, or a strictly local private draft."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private-preview", action="store_true")
    parser.add_argument("--verified-current", action="store_true")
    parser.add_argument("--cache-key", action="store_true")
    args = parser.parse_args(argv)
    try:
        if args.cache_key:
            print(inputs_fingerprint(ROOT))
            return 0
        if args.private_preview and args.verified_current:
            raise ValueError("Choose private preview or verified current mode")
        build_api(ROOT, preview=args.private_preview, current=args.verified_current)
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        print(f"API documentation: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
