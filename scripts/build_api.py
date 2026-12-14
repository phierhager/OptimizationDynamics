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
from public_snapshot import RECEIPT, digest, verify_receipt

ROOT = Path(__file__).resolve().parent.parent
API_OUTPUT = Path("docbuild/.lake/release-api")


def build_api(root: Path, *, preview: bool) -> None:
    """Run the pinned generator on the project corpus, using a fresh index database."""
    project = tomllib.loads((root / "docs/project.toml").read_text(encoding="utf-8"))["project"]
    repository, version = project["repository"], project["version"]
    receipt_hash = None
    revision = None
    if not preview:
        if verify_receipt(root) != (version, repository):
            raise ValueError("The documentation inputs differ from the approved release")
        receipt_hash = digest((root / RECEIPT).read_bytes())
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()

    docbuild = root / "docbuild"
    output = root / API_OUTPUT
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
            json.dumps({"receipt_sha256": receipt_hash}, sort_keys=True), encoding="utf-8"
        )
        (build_dir / "api-docs.db").unlink()
        build_dir.rename(output)
    print(f"Generated API pages for {len(graph)} project modules.")


def main(argv: list[str] | None = None) -> int:
    """Build the released API reference, or a strictly local private draft."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private-preview", action="store_true")
    args = parser.parse_args(argv)
    try:
        build_api(ROOT, preview=args.private_preview)
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        print(f"API documentation: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
