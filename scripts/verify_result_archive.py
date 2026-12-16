"""Independently reproduce an archived theorem's structural and semantic fingerprints."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any


def sha256(value: object) -> str:
    """Use the registry's documented canonical UTF-8 JSON representation."""
    encoded = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(encoded.encode()).hexdigest()


def verify(archive: Path, source: Path, extraction: dict[str, Any]) -> None:
    """Check actual Lean output, immutable source bytes, and clean upstream source pins."""
    result = json.loads((archive / "result.json").read_text())
    rev = result["revision"]
    if extraction["format"] != rev["fingerprint_algorithm"]:
        raise ValueError("Unsupported statement fingerprint algorithm")
    toolchain = (source / "lean-toolchain").read_text().strip()
    if toolchain != rev["proof"]["toolchain"] or toolchain != (
        "leanprover/lean4:v" + extraction["lean_version"]
    ):
        raise ValueError("Lean runtime differs from the archived toolchain")
    row = next(r for r in extraction["results"] if r["decl"] == rev["proof"]["declaration"])
    fingerprint = sha256(
        {"algorithm": extraction["format"], "toolchain": toolchain, "expression": row["expression"]}
    )
    if fingerprint != rev["statement_fingerprint"]:
        raise ValueError("Elaborated theorem type differs from the archived statement")
    graph = {node["decl"]: node for node in extraction["semantic_graph"]}
    pending = [name for name in row["type_constants"] if name in graph]
    seen: set[str] = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        pending.extend(graph[name]["dependencies"])
    definitions = [
        {"decl": name, "fingerprint": sha256(graph[name]["payload"])} for name in sorted(seen)
    ]
    manifest = json.loads((source / "lake-manifest.json").read_text())
    pins: list[dict[str, str]] = []
    for package in manifest["packages"]:
        name = package["name"].removeprefix("«").removesuffix("»")
        checkout = source / ".lake/packages" / name
        actual = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
        ).strip()
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=checkout, text=True)
        if package["type"] != "git" or actual != package["rev"] or dirty:
            raise ValueError("An upstream dependency differs from its clean immutable pin")
        pins.append({"package": name, "url": package["url"], "commit": package["rev"]})
    pins.sort(key=lambda pin: pin["package"])
    semantic = sha256(
        {
            "algorithm": "lean-semantic-v1",
            "type": fingerprint,
            "definitions": definitions,
            "upstream_pins": pins,
        }
    )
    if rev["semantic_algorithm"] != "lean-semantic-v1" or semantic != rev["semantic_fingerprint"]:
        raise ValueError("Underlying mathematical definitions differ from the archived semantics")
    if sorted(row["axioms"]) != rev["proof"]["axioms"] or set(row["axioms"]) - {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }:
        raise ValueError("The theorem's transitive axiom dependencies differ")
    actual_source = hashlib.sha256((source / rev["proof"]["path"]).read_bytes()).hexdigest()
    if actual_source != rev["proof"]["source_sha256"]:
        raise ValueError("The immutable proof source bytes differ")
    print(f"Verified {result['id']} v{rev['version']}: type, definitions, source pins and axioms")


def main() -> None:
    """Run from the unpacked deposit after rebuilding and exporting fresh Lean evidence."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extraction", type=Path)
    parser.add_argument("--archive", type=Path, default=Path.cwd())
    parser.add_argument("--source", type=Path, default=Path.cwd())
    args = parser.parse_args()
    verify(args.archive, args.source, json.loads(args.extraction.read_text()))


if __name__ == "__main__":
    main()
