"""Generate doc-gen4 pages for the reviewed project's modules."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_imports import CORE, scan_imports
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
    """Key API caches by exactly what the generated pages are made from.

    These are the documented library modules, the toolchain and dependency pins, the library's
    build options, the bibliography, the repository and version used for source links, and the
    generator. Tests, examples, executables and site text are not documented and leave the key
    unchanged.
    """
    documented = {
        path
        for path in source_paths(root)
        if path == f"{CORE}.lean" or (path.startswith(f"{CORE}/") and path.endswith(".lean"))
    }
    pins = {
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.lean",
        "docbuild/lakefile.toml",
        "docbuild/lake-manifest.json",
        "docs/references.bib",
        "scripts/build_api.py",
    }
    project = tomllib.loads(read_file(root, "docs/project.toml").decode())["project"]
    inputs: dict[str, object] = {p: digest(read_file(root, p)) for p in sorted(documented | pins)}
    inputs["docs/project.toml"] = {key: project[key] for key in ("repository", "version")}
    return digest(json.dumps(inputs, sort_keys=True).encode())


def default_jobs() -> int:
    """Choose a bounded default worker count safe for both CI runners and laptops."""
    raw = os.environ.get("DOCGEN_JOBS")
    if raw:
        value = int(raw)
        if value < 1:
            raise ValueError(f"DOCGEN_JOBS must be >= 1, got {raw!r}")
        return value
    return max(1, min(os.cpu_count() or 1, 8))


def parse_null_env(raw: bytes) -> dict[str, str]:
    """Parse NUL-delimited `KEY=VALUE` output from `lake env printenv -0`."""
    env: dict[str, str] = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        key, sep, value = entry.partition(b"=")
        if not sep:
            continue
        env[os.fsdecode(key)] = os.fsdecode(value)
    return env


def capture_lake_env(docbuild: Path) -> dict[str, str]:
    """Resolve `lake env` once instead of invoking Lake separately for every module."""
    raw = subprocess.check_output(["lake", "env", "printenv", "-0"], cwd=docbuild)
    return parse_null_env(raw)


def partition_modules(modules: list[str], jobs: int) -> list[list[str]]:
    """Split sorted module names into up to `jobs` non-empty contiguous shards."""
    if not modules:
        return []
    count = max(1, min(jobs, len(modules)))
    base, rem = divmod(len(modules), count)
    shards: list[list[str]] = []
    start = 0
    for index in range(count):
        size = base + (1 if index < rem else 0)
        shards.append(modules[start : start + size])
        start += size
    return shards


def merge_sqlite_shards(shards: list[Path], target: Path) -> None:
    """Merge independent `doc-gen4 single` SQLite shards into `target`."""
    if not shards:
        raise ValueError("No SQLite shards were produced")
    shutil.copyfile(shards[0], target)
    if len(shards) == 1:
        return
    conn = sqlite3.connect(str(target))
    try:
        for shard in shards[1:]:
            conn.execute("ATTACH DATABASE ? AS shard", (str(shard),))
            try:
                tables = [
                    row[0]
                    for row in conn.execute(
                        "SELECT name FROM shard.sqlite_master "
                        "WHERE type = 'table' AND name NOT LIKE 'sqlite_%' "
                        "ORDER BY name"
                    )
                ]
                with conn:
                    for table in tables:
                        quoted = table.replace('"', '""')
                        conn.execute(
                            f'INSERT OR REPLACE INTO main."{quoted}" SELECT * FROM shard."{quoted}"'
                        )
            finally:
                conn.execute("DETACH DATABASE shard")
    finally:
        conn.close()


def _build_shard(
    *,
    tool: str,
    docbuild: Path,
    build_dir: Path,
    shard_name: str,
    modules: list[str],
    root: Path,
    repository: str,
    revision: str | None,
    preview: bool,
    env: dict[str, str],
) -> Path:
    """Populate one worker-local SQLite shard for its assigned module slice."""
    for module in modules:
        path = module.replace(".", "/") + ".lean"
        source = (
            (root / path).as_uri()
            if preview
            else f"https://github.com/{repository}/blob/{revision}/{path}"
        )
        subprocess.run(
            [tool, "single", "--build", str(build_dir), module, shard_name, source],
            cwd=docbuild,
            env=env,
            check=True,
        )
    return build_dir / shard_name


def build_api(
    root: Path,
    *,
    preview: bool,
    current: bool = False,
    jobs: int | None = None,
) -> None:
    """Run the pinned generator on the project corpus in parallel SQLite shards."""
    worker_count = default_jobs() if jobs is None else jobs
    if worker_count < 1:
        raise ValueError(f"--jobs must be >= 1, got {worker_count}")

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
    lean_env = capture_lake_env(docbuild)
    output.parent.mkdir(exist_ok=True)

    sorted_modules = sorted(graph)
    shards = partition_modules(sorted_modules, worker_count)
    with tempfile.TemporaryDirectory(prefix="lig-api-", dir=output.parent) as temp:
        build_dir = Path(temp) / "build"
        build_dir.mkdir()
        subprocess.run(
            [tool, "bibPrepass", "--build", str(build_dir), str(root / "docs/references.bib")],
            cwd=docbuild,
            env=lean_env,
            check=True,
        )
        shard_names = [f"api-docs-{index}.db" for index in range(len(shards))]
        if len(shards) == 1:
            shard_paths = [
                _build_shard(
                    tool=tool,
                    docbuild=docbuild,
                    build_dir=build_dir,
                    shard_name=shard_names[0],
                    modules=shards[0],
                    root=root,
                    repository=repository,
                    revision=revision,
                    preview=preview,
                    env=lean_env,
                )
            ]
        else:
            with ThreadPoolExecutor(max_workers=len(shards)) as pool:
                futures = [
                    pool.submit(
                        _build_shard,
                        tool=tool,
                        docbuild=docbuild,
                        build_dir=build_dir,
                        shard_name=shard_name,
                        modules=shard_modules,
                        root=root,
                        repository=repository,
                        revision=revision,
                        preview=preview,
                        env=lean_env,
                    )
                    for shard_name, shard_modules in zip(shard_names, shards, strict=True)
                ]
                shard_paths = [future.result() for future in futures]
        db_path = build_dir / "api-docs.db"
        merge_sqlite_shards(shard_paths, db_path)
        for shard_path in shard_paths:
            shard_path.unlink()
        subprocess.run(
            [tool, "fromDb", "--build", str(build_dir), str(db_path)],
            cwd=docbuild,
            env=lean_env,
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
        db_path.unlink()
        build_dir.rename(output)
    print(f"Generated API pages for {len(graph)} project modules ({len(shards)} shards).")


def main(argv: list[str] | None = None) -> int:
    """Build the released API reference, or a strictly local private draft."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private-preview", action="store_true")
    parser.add_argument("--verified-current", action="store_true")
    parser.add_argument("--cache-key", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args(argv)
    try:
        if args.cache_key:
            print(inputs_fingerprint(ROOT))
            return 0
        if args.private_preview and args.verified_current:
            raise ValueError("Choose private preview or verified current mode")
        build_api(
            ROOT,
            preview=args.private_preview,
            current=args.verified_current,
            jobs=args.jobs,
        )
    except (OSError, KeyError, ValueError, sqlite3.Error, subprocess.CalledProcessError) as error:
        print(f"API documentation: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
