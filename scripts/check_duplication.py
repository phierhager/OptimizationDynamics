"""Check for duplicate definitions and type-name collisions across Lean library modules.

Scans ``OptimizationDynamics/**/*.lean`` (or a custom directory passed via ``--root``) for
public top-level ``def``, ``abbrev``, ``structure``, ``class``, and ``inductive`` declarations,
resolving their fully-qualified names from ``namespace``/``section``/``end`` blocks while
ignoring nested block comments, line comments, and private/local declarations.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

LIB_DIR = "OptimizationDynamics"

TYPE_KINDS = frozenset({"structure", "class", "inductive"})

# Distinct, legitimately namespaced types whose short names coincide across modules.
ALLOWED_TYPE_COLLISIONS: dict[str, frozenset[str]] = {
    "AdmissibleControl": frozenset(
        {
            "OptimizationDynamics.Game.MeanField.DynamicHilbertMFG.AdmissibleControl",
            "OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl",
            "OptimizationDynamics.Probability.Multidim.AdmissibleControl",
        }
    ),
    "Entry": frozenset(
        {
            "OptimizationDynamics.Provenance.Entry",
            "OptimizationDynamics.Taxonomy.Entry",
        }
    ),
}

# Lean identifiers may contain Unicode letters, digits, subscripts, primes, and dots.
_IDENT_CHARS = r"[^\s:()\[\]{},;:=⟨⟩↦→←]+"
_ATTR_PREFIX = r"(?:@\[[^\]]*\]\s*)*"
_MODIFIER_PREFIX = r"(?:public\s+|noncomputable\s+|partial\s+|unsafe\s+|protected\s+)*"
DECL_RE = re.compile(
    rf"^{_ATTR_PREFIX}{_MODIFIER_PREFIX}(def|abbrev|structure|class|inductive)\s+({_IDENT_CHARS})"
)
NS_RE = re.compile(rf"^namespace\s+({_IDENT_CHARS})\s*$")
SEC_RE = re.compile(rf"^section(?:\s+({_IDENT_CHARS}))?\s*$")
END_RE = re.compile(rf"^end(?:\s+({_IDENT_CHARS}))?\s*$")

_SKIP_NAMES = frozenset({"in", "of", "_root_"})
_SKIP_PREFIXES = (
    "private ",
    "local ",
    "scoped ",
    "attribute ",
    "omit ",
    "open ",
    "variable ",
    "import ",
    "public import ",
    "export ",
)


@dataclass(frozen=True)
class DeclRecord:
    """One public top-level definition or type declaration found in a Lean file."""

    fqn: str
    short_name: str
    kind: str
    path: str
    line: int


def strip_nested_block_comments(text: str) -> str:
    """Replace nested Lean ``/- ... -/`` block comments with spaces while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_string:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
                continue
            if ch == "-" and nxt == "-":
                # Preserve line comments up to newline for line-level stripping.
                nl = text.find("\n", i)
                if nl == -1:
                    out.append(text[i:])
                    break
                out.append(text[i:nl])
                i = nl
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "/":
            depth -= 1
            out.append("  ")
            i += 2
        elif ch == "\n":
            out.append("\n")
            i += 1
        else:
            out.append(" ")
            i += 1
    return "".join(out)


def _strip_line_comment(line: str) -> str:
    """Remove a trailing ``--`` line comment outside string literals."""
    in_string = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        if ch == "-" and i + 1 < n and line[i + 1] == "-":
            return line[:i]
        i += 1
    return line


def _pop_scope(stack: list[tuple[str, str | None]], name: str | None) -> None:
    """Pop the matching ``namespace`` or ``section`` entry from ``stack``."""
    if not name:
        if stack:
            stack.pop()
        return
    for i in range(len(stack) - 1, -1, -1):
        kind, entry_name = stack[i]
        if entry_name == name:
            del stack[i:]
            return
        if kind == "ns" and entry_name is not None and entry_name.endswith(f".{name}"):
            del stack[i:]
            return


def _resolve_fqn(stack: list[tuple[str, str | None]], raw_name: str) -> str:
    """Resolve a declaration name relative to the active namespace stack."""
    if raw_name.startswith("_root_."):
        return raw_name.removeprefix("_root_.")
    ns_parts = [entry_name for kind, entry_name in stack if kind == "ns" and entry_name]
    return ".".join([*ns_parts, raw_name]) if ns_parts else raw_name


def scan_lean_source(text: str, rel_path: str) -> list[DeclRecord]:
    """Extract all public top-level definitions and type declarations from Lean source text."""
    cleaned = strip_nested_block_comments(text)
    stack: list[tuple[str, str | None]] = []
    decls: list[DeclRecord] = []

    for lineno, raw_line in enumerate(cleaned.splitlines(), 1):
        if raw_line[:1].isspace():
            continue
        line = _strip_line_comment(raw_line).strip()
        if not line or line.startswith(_SKIP_PREFIXES):
            continue
        if m_ns := NS_RE.match(line):
            stack.append(("ns", m_ns.group(1)))
            continue
        if m_sec := SEC_RE.match(line):
            stack.append(("sec", m_sec.group(1)))
            continue
        if m_end := END_RE.match(line):
            _pop_scope(stack, m_end.group(1))
            continue
        if m_decl := DECL_RE.match(line):
            kind, raw_name = m_decl.group(1), m_decl.group(2)
            # Strip trailing metadata characters (e.g., `extends` handled by whitespace).
            if raw_name in _SKIP_NAMES:
                continue
            fqn = _resolve_fqn(stack, raw_name)
            short_name = fqn.rsplit(".", 1)[-1]
            decls.append(
                DeclRecord(
                    fqn=fqn,
                    short_name=short_name,
                    kind=kind,
                    path=rel_path,
                    line=lineno,
                )
            )
    return decls


def scan_library(root: Path) -> list[DeclRecord]:
    """Scan every ``.lean`` file under ``root`` in deterministic path order."""
    decls: list[DeclRecord] = []
    base = root.parent if root.name == LIB_DIR else root
    for path in sorted(root.rglob("*.lean")):
        rel = str(path.relative_to(base))
        decls.extend(scan_lean_source(path.read_text(encoding="utf-8"), rel))
    return decls


def find_duplicates(
    decls: list[DeclRecord],
    *,
    allowed_type_collisions: dict[str, frozenset[str]] | None = None,
    strict: bool = False,
) -> tuple[dict[str, list[DeclRecord]], dict[str, list[DeclRecord]], dict[str, list[DeclRecord]]]:
    """Return ``(dup_fqns, all_type_collisions, unexpected_type_collisions)``.

    ``dup_fqns`` lists every fully-qualified name declared more than once.
    ``all_type_collisions`` lists every ``structure``/``class``/``inductive`` short name
    appearing in more than one module. ``unexpected_type_collisions`` filters out entries
    whose exact set of FQNs is listed in ``allowed_type_collisions`` (unless ``strict``).
    """
    by_fqn: dict[str, list[DeclRecord]] = defaultdict(list)
    by_type_short: dict[str, list[DeclRecord]] = defaultdict(list)
    for decl in decls:
        by_fqn[decl.fqn].append(decl)
        if decl.kind in TYPE_KINDS:
            by_type_short[decl.short_name].append(decl)

    dup_fqns = {fqn: recs for fqn, recs in sorted(by_fqn.items()) if len(recs) > 1}
    all_type_collisions = {
        short: recs
        for short, recs in sorted(by_type_short.items())
        if len({r.path for r in recs}) > 1
    }

    allow = {} if strict else (allowed_type_collisions or {})
    unexpected: dict[str, list[DeclRecord]] = {}
    for short, recs in all_type_collisions.items():
        fqn_set = frozenset(r.fqn for r in recs)
        if allow.get(short) != fqn_set:
            unexpected[short] = recs
    return dup_fqns, all_type_collisions, unexpected


def format_report(
    file_count: int,
    decls: list[DeclRecord],
    dup_fqns: dict[str, list[DeclRecord]],
    all_type_collisions: dict[str, list[DeclRecord]],
    unexpected_type_collisions: dict[str, list[DeclRecord]],
) -> str:
    """Format a human-readable summary of the duplication audit."""
    lines = [
        f"Scanned {file_count} Lean files, {len(decls)} public top-level defs/types.",
        f"Duplicate fully-qualified names: {len(dup_fqns)}",
    ]
    for fqn, recs in dup_fqns.items():
        locs = ", ".join(f"{r.path}:{r.line} ({r.kind})" for r in recs)
        lines.append(f"  DUP FQN {fqn}: {locs}")
    lines.append(
        "Cross-module structure/class/inductive short-name collisions: "
        f"{len(all_type_collisions)} ({len(unexpected_type_collisions)} unexpected)"
    )
    for short, recs in all_type_collisions.items():
        tag = "UNEXPECTED" if short in unexpected_type_collisions else "ALLOWED"
        locs = ", ".join(f"{r.path}:{r.line} ({r.fqn})" for r in recs)
        lines.append(f"  [{tag}] {short}: {locs}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for cross-module Lean duplicate-definition checking."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(LIB_DIR),
        help="Root directory of Lean library modules (default: OptimizationDynamics).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit with code 1 if any duplicate FQN or unexpected type collision is found.",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Ignore ALLOWED_TYPE_COLLISIONS when checking.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit the audit result as JSON.",
    )
    args = parser.parse_args(argv)

    root: Path = args.root
    file_count = sum(1 for _ in root.rglob("*.lean"))
    decls = scan_library(root)
    dup_fqns, all_coll, unexpected_coll = find_duplicates(
        decls,
        allowed_type_collisions=ALLOWED_TYPE_COLLISIONS,
        strict=args.strict,
    )

    if args.json:
        payload = {
            "files": file_count,
            "declarations": len(decls),
            "duplicate_fqns": {k: [asdict(r) for r in v] for k, v in dup_fqns.items()},
            "type_collisions": {k: [asdict(r) for r in v] for k, v in all_coll.items()},
            "unexpected_type_collisions": {
                k: [asdict(r) for r in v] for k, v in unexpected_coll.items()
            },
        }
        print(json.dumps(payload, indent=2))
    else:
        print(format_report(file_count, decls, dup_fqns, all_coll, unexpected_coll))

    if args.check and (dup_fqns or unexpected_coll):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
