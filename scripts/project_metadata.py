"""Single sources of truth for project facts, and the static copies derived from them.

* `docs/project.toml` defines the title, release version, repository and license;
* `lean-toolchain` defines the Lean version;
* `lake-manifest.json` defines the Lake package name and the pinned dependencies.

Generated documentation reads these files directly. A few files must state the same facts
statically (`CITATION.cff` for GitHub and archives, the Lake package version, the README badge).
`sync` rewrites those copies from the sources; `check` reports any copy that has drifted and runs
in CI, so a version bump or toolchain upgrade cannot leave stale values behind.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROJECT = "docs/project.toml"
TOOLCHAIN = "lean-toolchain"
MANIFEST = "lake-manifest.json"
# Documentation of declarations from mathlib and its dependencies, linked from the API and graph.
MATHLIB_DOCS = "https://leanprover-community.github.io/mathlib4_docs/"


@dataclass(frozen=True)
class Facts:
    """Project facts read from their sources of truth."""

    title: str
    version: str
    repository: str
    license: str
    lean: str
    package: str

    @property
    def github(self) -> str:
        """The repository's GitHub URL."""
        return f"https://github.com/{self.repository}"


def lean_version(root: Path) -> str:
    """Return the Lean release of `lean-toolchain`, such as `v4.34.1`."""
    toolchain = (root / TOOLCHAIN).read_text(encoding="utf-8").strip()
    version = toolchain.rpartition(":")[2]
    if not re.fullmatch(r"v\d+\.\d+\.\d+(?:-[\w.]+)?", version):
        raise ValueError(f"{TOOLCHAIN} does not name a Lean release: {toolchain!r}")
    return version


def package_name(root: Path) -> str:
    """Return the root Lake package name recorded in the manifest."""
    name = json.loads((root / MANIFEST).read_text(encoding="utf-8"))["name"]
    return str(name).strip("«»")


def read_facts(root: Path) -> Facts:
    """Read and validate the project facts."""
    project = tomllib.loads((root / PROJECT).read_text(encoding="utf-8"))["project"]
    facts = Facts(
        title=project["title"],
        version=project["version"],
        repository=project["repository"],
        license=project["license"],
        lean=lean_version(root),
        package=package_name(root),
    )
    if not re.fullmatch(r"\d+\.\d+\.\d+", facts.version):
        raise ValueError(f"{PROJECT}: version must be numeric MAJOR.MINOR.PATCH")
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", facts.repository):
        raise ValueError(f"{PROJECT}: repository must be a GitHub owner/name")
    return facts


def _badge(text: str) -> str:
    """Escape a shields.io static badge segment."""
    return text.replace("-", "--").replace("_", "__").replace(" ", "_")


@dataclass(frozen=True)
class Copy:
    """A fact stated statically in a file: `pattern` captures the line to keep in step."""

    path: str
    pattern: str
    render: Callable[[Facts], str]

    def expected(self, facts: Facts, text: str) -> tuple[str | None, str]:
        """Return the current statement (or None) and the text with the expected one."""
        match = re.search(self.pattern, text, re.MULTILINE)
        if match is None:
            return None, text
        return match[0], text[: match.start()] + self.render(facts) + text[match.end() :]


COPIES = (
    Copy("CITATION.cff", r'^title: ".*"$', lambda f: f'title: "{f.title}"'),
    Copy("CITATION.cff", r'^version: ".*"$', lambda f: f'version: "{f.version}"'),
    Copy(
        "CITATION.cff",
        r'^url: ".*"$',
        lambda f: f'url: "{f.github}/releases/tag/v{f.version}"',
    ),
    Copy("CITATION.cff", r"^license: .*$", lambda f: f"license: {f.license}"),
    Copy("CITATION.cff", r'^repository-code: ".*"$', lambda f: f'repository-code: "{f.github}"'),
    Copy("lakefile.lean", r'^  version := v!".*"$', lambda f: f'  version := v!"{f.version}"'),
    Copy(
        "README.md",
        r"^\[!\[Lean [^\]]*\]\(https://img\.shields\.io/badge/Lean-[^)]*\)\]\(lean-toolchain\)",
        lambda f: (
            f"[![Lean {f.lean}](https://img.shields.io/badge/Lean-{_badge(f.lean)}-315b88)]"
            "(lean-toolchain)"
        ),
    ),
)


def check(root: Path) -> list[str]:
    """List every derived statement that differs from its source of truth."""
    facts = read_facts(root)
    problems = []
    for copy in COPIES:
        text = (root / copy.path).read_text(encoding="utf-8")
        current, updated = copy.expected(facts, text)
        if current is None:
            problems.append(f"{copy.path}: missing a line matching {copy.pattern!r}")
        elif updated != text:
            problems.append(f"{copy.path}: {current!r} should be {copy.render(facts)!r}")
    # Lake builds dependencies with the root toolchain; mathlib must have been pinned for it.
    for dependency in json.loads((root / MANIFEST).read_text(encoding="utf-8"))["packages"]:
        directory = root / ".lake/packages" / dependency["name"].strip("«»")
        pinned = directory / TOOLCHAIN
        if dependency["name"] == "mathlib" and pinned.is_file():
            theirs = pinned.read_text(encoding="utf-8").strip().rpartition(":")[2]
            if theirs != facts.lean:
                problems.append(
                    f"mathlib is pinned for Lean {theirs}, {TOOLCHAIN} has {facts.lean}"
                )
    return problems


def sync(root: Path) -> list[str]:
    """Rewrite every derived statement from its source; return the files changed."""
    facts = read_facts(root)
    changed = []
    for path in dict.fromkeys(copy.path for copy in COPIES):
        original = text = (root / path).read_text(encoding="utf-8")
        for copy in COPIES:
            if copy.path == path:
                current, text = copy.expected(facts, text)
                if current is None:
                    raise ValueError(f"{path}: missing a line matching {copy.pattern!r}")
        if text != original:
            (root / path).write_text(text, encoding="utf-8")
            changed.append(path)
    return changed


def main(argv: list[str] | None = None) -> int:
    """Command-line interface."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("command", choices=("check", "sync"))
    args = parser.parse_args(argv)
    try:
        if args.command == "sync":
            changed = sync(ROOT)
            print("Updated " + ", ".join(changed) if changed else "Project metadata is in sync.")
            return 0
        problems = check(ROOT)
    except (OSError, KeyError, ValueError) as error:
        print(f"Project metadata: {error}", file=sys.stderr)
        return 1
    for problem in problems:
        print(f"Project metadata: {problem}", file=sys.stderr)
    if problems:
        print(
            "Run `python scripts/project_metadata.py sync` to update the copies.", file=sys.stderr
        )
        return 1
    print("Project metadata is consistent.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
