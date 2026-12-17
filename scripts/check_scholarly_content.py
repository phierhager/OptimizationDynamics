"""Reject session-specific prose in repository documents and generated scholarly catalogues."""

from __future__ import annotations

import argparse
import re
from pathlib import Path

from public_snapshot import source_paths

# Target administrative narratives, not mathematical uses of "agent" or scholarly attribution.
PATTERNS = (
    r"\b(?:the\s+project\s+grew|research\s+collaborations\s+with|collaborates\s+on|works\s+on\s+library\s+maintenance)\b",
    r"\bfirst (?:result|theorem|publication)\b",
    r"\bcompanion (?:paper|manuscript)\b",
    r"\bpricing companion\b",
    r"\bauthor.s explicit correction\b",
    r"\bsupplied with the request\b",
    r"\b(?:private|our|previous) (?:chat|conversation|discussion)\b",
    r"\b(?:Codex|Claude)-assisted\b",
    r"\b(?:agent [123]|P0/P1 and P2) formalization\b",
)
TEXT_SUFFIXES = {".md", ".lean", ".py", ".json", ".toml", ".yml", ".yaml", ".html", ".txt"}
# Documentation quoted verbatim from pinned dependencies (for example mathlib docstrings in the
# knowledge graph) is not the project's prose; the project's own graph records stay audited.
UPSTREAM_QUOTATIONS = ("graph/data/upstream/", "data/upstream/")


def audit(root: Path, *, generated: bool = False) -> list[str]:
    """Check tracked public sources or every file in an explicitly selected generated directory."""
    paths = (
        {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        if generated
        else source_paths(root)
    )
    failures: list[str] = []
    for name in sorted(paths):
        path = root / name
        if path.suffix not in TEXT_SUFFIXES or not path.is_file():
            continue
        if generated and name.startswith(UPSTREAM_QUOTATIONS):
            continue
        for number, line in enumerate(path.read_text().splitlines(), 1):
            patterns = (
                (*PATTERNS, r"file://|/(?:workspace|home/runner)/") if generated else PATTERNS
            )
            if any(re.search(pattern, line, re.IGNORECASE) for pattern in patterns):
                failures.append(f"{name}:{number}: session-specific scholarly content")
    return failures


def main() -> None:
    """Audit the repository or a generated site without inspecting private workspace artifacts."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path.cwd())
    parser.add_argument("--generated", action="store_true")
    args = parser.parse_args()
    failures = audit(args.root, generated=args.generated)
    if failures:
        raise SystemExit("\n".join(failures))
    print("Scholarly content audit passed.")


if __name__ == "__main__":
    main()
