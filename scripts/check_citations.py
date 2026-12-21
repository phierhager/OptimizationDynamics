"""Check provenance records and classifications against the bibliography; generate the indexes.

Usage::

    python scripts/check_citations.py            # check everything (CI mode)
    python scripts/check_citations.py --write    # also rewrite references.bib and the indexes

The records are obtained from ``lake exe citations`` (or from ``--provenance FILE``, a JSON file
produced by it). The script fails if

1. ``docs/references.bib`` violates the canonical-form rules of ``bibtex.py`` (format, key
   style, required fields, a DOI/arXiv/URL link on every entry);
2. a ``@[cite key]`` attribute uses a key that is not in the bibliography;
3. a bibliography entry is not referenced anywhere (neither by an attribute nor as ``[key]`` in a
   Lean source file);
4. a headline or classified theorem is missing a reviewed literature name or violates the
   primary naming convention;
5. a generated citation, results, or literature index differs from the current records.
"""

from __future__ import annotations

import argparse
import gzip
import json
import re
import subprocess
import sys
import tomllib
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from bibtex import KEY_PATTERN, BibError, Entry, format_bib, parse, validate

ROOT = Path(__file__).resolve().parent.parent
BIB = ROOT / "docs" / "references.bib"
CITATIONS_MD = ROOT / "docs" / "CITATIONS.md"
RESULTS_MD = ROOT / "docs" / "RESULTS_MATRIX.md"
LITERATURE_MD = ROOT / "docs" / "LITERATURE_NAMES.md"
LITERATURE_TOML = ROOT / "docs" / "literature_names.toml"
LEAN_DIRS = [ROOT / "OptimizationDynamics"]


@dataclass(frozen=True)
class Record:
    """A provenance record exported by ``lake exe citations``."""

    decl: str
    kind: str
    module: str
    summary: str
    key: str = ""
    locator: str = ""
    relation: str = ""
    note: str = ""

    @staticmethod
    def from_json(obj: dict[str, str]) -> Record:
        """Build a record from one JSON object of the ``lake exe citations`` output."""
        return Record(
            decl=obj["decl"],
            kind=obj["kind"],
            module=obj.get("module", ""),
            summary=obj.get("summary", ""),
            key=obj.get("key", ""),
            locator=obj.get("locator", ""),
            relation=obj.get("relation", ""),
            note=obj.get("note", ""),
        )


@dataclass(frozen=True)
class Classification:
    """A ``@[convergence]`` classification exported by ``lake exe citations``."""

    decl: str
    problem: str
    algorithm: str
    mode: str
    rate: str = ""


@dataclass(frozen=True)
class Alias:
    """A Lean alias or a declared deprecation replacement."""

    name: str
    target: str
    deprecated: bool


@dataclass
class Export:
    """Everything ``lake exe citations`` exports."""

    records: list[Record]
    classifications: list[Classification]
    vocabulary: dict[str, list[tuple[str, str]]]
    main_results: set[str] = field(default_factory=set)
    declarations: dict[str, str] = field(default_factory=dict)
    aliases: list[Alias] = field(default_factory=list)


def parse_export(raw: str) -> Export:
    """Parse the JSON document printed by ``lake exe citations``."""
    data = json.loads(raw)
    if not isinstance(data, dict):
        sys.exit("`lake exe citations` must print a JSON object")
    records = sorted((Record.from_json(o) for o in data["provenance"]), key=lambda r: r.decl)
    classifications = sorted(
        (
            Classification(o["decl"], o["problem"], o["algorithm"], o["mode"], o.get("rate", ""))
            for o in data["taxonomy"]
        ),
        key=lambda c: c.decl,
    )
    vocabulary = {
        kind: [(v["name"], v["description"]) for v in values]
        for kind, values in data["vocabulary"].items()
    }
    return Export(
        records,
        classifications,
        vocabulary,
        set(data.get("main_results", [])),
        data.get("declarations", {}),
        [Alias(row["name"], row["target"], row["deprecated"]) for row in data.get("aliases", [])],
    )


def load_export(path: Path | None) -> Export:
    """Load the export from ``path`` or by running ``lake exe citations``."""
    if path is not None:
        raw = path.read_text(encoding="utf-8")
    else:
        proc = subprocess.run(
            ["lake", "exe", "citations"], cwd=ROOT, capture_output=True, text=True, check=False
        )
        if proc.returncode != 0:
            sys.exit(f"`lake exe citations` failed:\n{proc.stderr}")
        # `lake exe` may print build progress before the JSON document.
        raw = proc.stdout[proc.stdout.index("{") :]
    return parse_export(raw)


def keys_mentioned_in_sources(keys: set[str], dirs: list[Path]) -> set[str]:
    """Bibliography keys that occur as ``[key]`` somewhere in the Lean sources."""
    pattern = re.compile(rf"\[({KEY_PATTERN})\]")
    found: set[str] = set()
    for d in dirs:
        for f in d.rglob("*.lean"):
            found.update(m for m in pattern.findall(f.read_text(encoding="utf-8")) if m in keys)
    return found


def _md_escape(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


def _source_cell(entry: Entry, locator: str = "") -> str:
    year = entry.fields.get("year", "n.d.")
    link = entry.link(locator)
    title = f"*{_md_escape(entry.title())}*"
    text = f"{_md_escape(entry.short_author())} ({year}), {title}"
    return f"{text} [link]({link})" if link else text


def render_citations_md(records: list[Record], bib: dict[str, Entry]) -> str:
    """Render the generated index ``docs/CITATIONS.md``."""
    cited = [r for r in records if r.kind == "cite"]
    original = [r for r in records if r.kind == "original"]
    folklore = [r for r in records if r.kind == "folklore"]
    out = [
        "# Citation index",
        "",
        "<!-- Generated by `python scripts/check_citations.py --write`. Do not edit by hand. -->",
        "",
        "Every headline result of the library records its provenance with one of the attributes",
        '`@[cite key "locator" (relation := r)]`, `@[original]` or `@[folklore]`',
        "(see `OptimizationDynamics/Meta/Provenance.lean`). The *label* of a result is its Lean"
        " name.",
        "",
        f"Summary: {len(cited)} literature results, {len(original)} tagged-original candidates, "
        f"{len(folklore)} folklore facts.",
        "",
        "## Results from the literature",
        "",
    ]
    if cited:
        out += [
            "| Label | Statement | Source | Locator | Relation |",
            "|---|---|---|---|---|",
        ]
        for r in cited:
            src = _source_cell(bib[r.key], r.locator) if r.key in bib else f"`{r.key}` (missing!)"
            out.append(
                f"| `{r.decl}` | {_md_escape(r.summary)} | {src} | {_md_escape(r.locator)} "
                f"| {r.relation} |"
            )
    else:
        out.append("_None yet._")
    out += [
        "",
        "## Declarations tagged original",
        "",
        "Novelty and theorem authorship require separate review in the "
        "[result registry](RESULT_REGISTRY.md). This tag is not a priority claim.",
        "",
    ]
    if original:
        out += ["| Label | Statement | Note |", "|---|---|---|"]
        out += [
            f"| `{r.decl}` | {_md_escape(r.summary)} | {_md_escape(r.note)} |" for r in original
        ]
    else:
        out.append("_None yet._")
    out += ["", "## Folklore", ""]
    if folklore:
        out += ["| Label | Statement |", "|---|---|"]
        out += [f"| `{r.decl}` | {_md_escape(r.summary)} |" for r in folklore]
    else:
        out.append("_None yet._")
    by_key: dict[str, list[str]] = defaultdict(list)
    for r in cited:
        by_key[r.key].append(r.decl)
    out += ["", "## Bibliography", ""]
    for key in sorted(bib):
        labels = ", ".join(f"`{d}`" for d in by_key.get(key, [])) or "—"
        out.append(f"- **[{key}]** {_source_cell(bib[key])}. Cited by: {labels}")
    if not bib:
        out.append("_Empty._")
    return "\n".join(out) + "\n"


def algorithm_family(algorithm: str) -> str:
    """Group the Euclidean extragradient variants under the two-step prox family."""
    return "mirrorProx" if algorithm in {"extragradient", "extragradientPlus"} else algorithm


def classification_label(key: str) -> str:
    """Readable labels for the mathematical classifications."""
    labels = {
        "minty": "Minty",
        "weakMinty": "Weak Minty",
        "strongMinty": "Strong Minty",
        "mirrorProx": "Mirror-Prox",
        "extragradientPlus": "Two-step extragradient (EG+)",
        "convexConcave": "Convex-concave",
        "gradientDescentAscent": "Gradient descent\u2013ascent",
        "fista": "FISTA",
        "frankWolfe": "Frank\u2013Wolfe",
        "krasnoselskiiMann": "Krasnosel'skiĭ\u2013Mann",
        "forwardBackward": "Forward\u2013backward",
        "forwardBackwardForward": "Forward\u2013backward\u2013forward",
        "douglasRachford": "Douglas\u2013Rachford",
        "davisYin": "Davis\u2013Yin",
        "chambollePock": "Chambolle\u2013Pock",
        "robbinsMonro": "Robbins\u2013Monro",
        "polyakLojasiewicz": "Polyak\u2013Łojasiewicz",
        "kurdykaLojasiewicz": "Kurdyka\u2013Łojasiewicz",
        "linearSpanFirstOrder": "Linear-span first-order",
    }
    return labels.get(key, re.sub(r"(?<=[a-z])(?=[A-Z])", " ", key).capitalize())


def render_results_md(export: Export, bib: dict[str, Entry]) -> str:
    """Render ``docs/RESULTS_MATRIX.md`` by problem class and algorithm class."""
    sources = {r.decl: r for r in export.records}
    vocab = export.vocabulary
    problems = [name for name, _ in vocab.get("problem", [])]
    algorithms = [a for a, _ in vocab.get("algorithm", [])]
    cells: dict[tuple[str, str], list[Classification]] = defaultdict(list)
    families: dict[tuple[str, str], set[str]] = defaultdict(set)
    for c in export.classifications:
        cells[(c.problem, c.algorithm)].append(c)
        families[(c.problem, algorithm_family(c.algorithm))].add(c.mode)
    used_families = [a for a in algorithms if any((problem, a) in families for problem in problems)]
    out = [
        "# Results matrix",
        "",
        "<!-- Generated by `python scripts/check_citations.py --write`. Do not edit by hand. -->",
        "",
        "The matrix groups convergence results by problem and algorithm family. Mirror-Prox",
        "includes projected extragradient and the two-step Euclidean variant EG+. The",
        "`@[convergence (problem := …) (algorithm := …) (mode := …)]` attribute",
        "records each classification in `OptimizationDynamics/Meta/Taxonomy.lean`.",
        "",
        f"Summary: {len(export.classifications)} classified results.",
        "",
        "## Overview",
        "",
    ]
    if used_families:
        out.append(
            "| Problem class | " + " | ".join(map(classification_label, used_families)) + " |"
        )
        out.append("|---|" + "---|" * len(used_families))
        for problem in problems:
            if not any((problem, a) in families for a in used_families):
                continue
            row = [
                ", ".join(map(classification_label, sorted(families[(problem, a)])))
                for a in used_families
            ]
            out.append(f"| {classification_label(problem)} | " + " | ".join(row) + " |")
    else:
        out.append("_No classified results yet._")
    out += ["", "## Results", ""]
    for problem in problems:
        entries = [c for a in algorithms for c in cells.get((problem, a), [])]
        if not entries:
            continue
        out += [f"### `{problem}`", ""]
        for c in entries:
            rate = f", {c.rate}" if c.rate else ""
            src = sources.get(c.decl)
            if src is None:
                origin = "provenance missing"
            elif src.kind == "cite":
                loc = f", {src.locator}" if src.locator else ""
                origin = f"[{src.key}]{loc}"
            else:
                origin = src.kind
            out.append(f"- **{c.algorithm}**, {c.mode}{rate}: `{c.decl}` ({origin})")
        out.append("")
    out += ["## Vocabulary", ""]
    for kind, title in (
        ("problem", "Problem classes"),
        ("algorithm", "Algorithms"),
        ("mode", "Modes"),
    ):
        out += [f"**{title}.**", ""]
        out += [f"- `{n}`: {d}" for n, d in vocab.get(kind, [])]
        out.append("")
    return "\n".join(out).rstrip("\n") + "\n"


@dataclass(frozen=True)
class LiteratureNames:
    """Reviewed titles and fields for the canonical declarations in the literature index."""

    results: dict[str, str]
    interfaces: dict[str, dict[str, str]]
    fields: dict[str, str]
    former: dict[str, list[str]]

    @staticmethod
    def from_toml(text: str) -> LiteratureNames:
        """Read the reviewed metadata used to generate the index."""
        data = tomllib.loads(text)
        return LiteratureNames(data["results"], data["interfaces"], data["fields"], data["former"])


# Legacy aliases can use these forms. Indexed statements use the mathematical outcome.
PROOF_SHAPED_RESULT = re.compile(
    r"^(?:exists_lt_|tendsto_|ae_|le_pow_|sum_mul_)"
    r"|(?:^|_)(?:measureReal_not_|sub_le_div(?:_|$)|sub_le_pow(?:_|$)|norm_sub_sq_le(?:_|$)"
    r"|gt_le$)"
)
# A classified name may begin with a lowerCamelCase subject, such as proximalGradient.
CLASSIFIED_NAME = re.compile(r"(?:[a-z][a-z0-9]*|[a-z][A-Za-z0-9]*(?:_[a-z0-9]+)+)'*")
# These phrases also occur in headline lemmas and as the first component of methods.
CAMEL_OUTCOME = re.compile(
    r"[aA]lmostSure|[bB]estIterate|[cC]lusterPoint|[cC]umulativeLoss|[dD]istanceBound"
    r"|[dD]istanceContraction|[dD]ualityGap|[eE]nergy(?:Dissipation|Growth|Nonincrease)"
    r"|[eE]rgodicGap|[eE]xpectedRegret|[eE]xponential(?:Contraction|Decay)"
    r"|[fF]inite(?:ImprovementProperty|Length)|[fF]lowTracking|[gG]eometricDecay|[gG]radientNorm"
    r"|[hH]alvingRate|[hH]ighProbability|[iI]nExpectation|[lL]astIterate"
    r"|[lL]inear(?:Convergence|Energy)|[lL]owerBound|[mM]eanSquare|[oO]bjectiveGap"
    r"|[pP]rimalRate|[rR]egretBound|[rR]esidual(?:Convergence|Sum)|[sS]trongConvergence"
    r"|[sS]ufficientDecrease|[wW]eak(?:Convergence|lyConvergent)|[wW]eightedRegret|[wW]orstCase"
)
THEOREM_IN_NAME = re.compile(r"Theorem(?:[A-Z_]|$)|(?:^|_)theorem(?:_|$)")


def render_literature_names_md(
    export: Export, bib: dict[str, Entry], names: LiteratureNames
) -> tuple[str | None, list[str]]:
    """Check the reviewed names against Lean and render the complete terminology index."""
    classified = {c.decl for c in export.classifications}
    expected = export.main_results | classified
    indexed = names.results.keys() | names.interfaces.keys()
    records = {record.decl: record for record in export.records}
    aliases = {alias.name for alias in export.aliases}
    errors = [
        f"literature_names.toml: missing reviewed result name for `{decl}`"
        for decl in sorted(expected - names.results.keys())
    ]
    errors += [
        f"literature_names.toml: `{decl}` is no longer a headline or classified result"
        for decl in sorted(names.results.keys() - expected)
    ]
    errors += [
        f"literature_names.toml: `{decl}` belongs in [results] rather than [interfaces]"
        for decl in sorted(expected & names.interfaces.keys())
    ]
    errors += [
        f"literature_names.toml: `{decl}` has no provenance"
        for decl in sorted(expected - records.keys())
    ]
    errors += [
        f"literature_names.toml: `{decl}` needs a primary name describing the mathematical result"
        for decl in sorted(expected)
        if PROOF_SHAPED_RESULT.search(decl.rsplit(".", 1)[-1])
    ]
    for decl in sorted(expected):
        name = decl.rsplit(".", 1)[-1]
        if CAMEL_OUTCOME.search(name) or (
            decl in classified and not CLASSIFIED_NAME.fullmatch(name)
        ):
            errors.append(f"literature_names.toml: `{decl}` must use snake_case outcome phrases")
    deprecated = {alias.name for alias in export.aliases if alias.deprecated}
    errors += [
        f"literature_names.toml: omit 'theorem' from the public name `{decl}`"
        for decl in sorted((export.declarations.keys() | aliases) - deprecated)
        if THEOREM_IN_NAME.search(decl.rsplit(".", 1)[-1])
    ]
    errors += [
        f"literature_names.toml: `{decl}` must name a canonical public declaration"
        for decl in sorted((indexed - export.declarations.keys()) | (indexed & aliases))
    ]
    errors += [
        f"literature_names.toml: former name `{former}` for `{decl}` does not resolve in Lean"
        for decl, former_names in sorted(names.former.items())
        for former in former_names
        if former not in export.declarations and former not in aliases
    ]
    errors += [
        f"literature_names.toml: no indexed declaration `{decl}` for [former]"
        for decl in sorted(names.former.keys() - indexed)
    ]
    if errors:
        return None, errors

    common: defaultdict[str, set[str]] = defaultdict(set)
    former_by_target = defaultdict(set, {decl: set(old) for decl, old in names.former.items()})
    for alias in export.aliases:
        (former_by_target if alias.deprecated else common)[alias.target].add(alias.name)
    fields = sorted(names.fields, key=len, reverse=True)
    out = [
        "# Literature names",
        "",
        "<!-- Generated by `python scripts/check_citations.py --write`. Do not edit by hand. -->",
        "",
        "This index covers every `@[main_result]` and `@[convergence]` declaration, along with",
        "selected algorithm interfaces. The Canonical Lean name column defines the v0.1 result",
        "names. Standard synonyms are Lean aliases of those results.",
        "The Source column gives the reference and locator recorded for the specific statement.",
        "",
        "| Canonical Lean name | Literature name | Common aliases | Field/community | "
        "Source | Module | Deprecated/former name |",
        "|---|---|---|---|---|---|---|",
    ]
    for decl in sorted(indexed):
        module = export.declarations[decl]
        community = next(
            (
                names.fields[prefix]
                for prefix in fields
                if module == prefix or module.startswith(prefix + ".")
            ),
            "",
        )
        if not community.strip():
            errors.append(f"literature_names.toml: no field for module `{module}`")
        if decl in names.results:
            title = names.results[decl]
            record = records[decl]
            kind, key, locator = record.kind, record.key, record.locator
        else:
            interface = names.interfaces[decl]
            title = interface.get("name", "")
            kind, key, locator = "cite", interface.get("source", ""), interface.get("locator", "")
        if not title.strip():
            errors.append(f"literature_names.toml: empty literature name for `{decl}`")
        if kind == "cite" and key not in bib:
            errors.append(f"literature_names.toml: unknown source `{key}` for `{decl}`")
        source = (
            _source_cell(bib[key], locator) if kind == "cite" and key in bib else kind.capitalize()
        )
        if locator:
            source = f"{_md_escape(locator)} · {source}"
        old = former_by_target[decl]
        current_names = ", ".join(f"`{a}`" for a in sorted(common[decl] - old)) or "—"
        old_names = ", ".join(f"`{a}`" for a in sorted(old)) or "—"
        module_link = f"[{module}](../{module.replace('.', '/')}.lean)"
        out.append(
            f"| `{decl}` | {_md_escape(title)} | {current_names} | {_md_escape(community)} | "
            f"{source} | {module_link} | {old_names} |"
        )
    return (None if errors else "\n".join(out) + "\n"), errors


@dataclass
class CheckResult:
    """The outcome of ``run_checks``: errors and the canonical/generated file contents."""

    errors: list[str]
    bib: str
    citations_md: str
    results_md: str
    literature_md: str | None = None


def run_checks(
    export: Export,
    bib_text: str,
    citations_md: str | None,
    results_md: str | None,
    lean_dirs: list[Path],
    *,
    paper_keys: set[str] | None = None,
    registry_keys: set[str] | None = None,
    literature: LiteratureNames | None = None,
    literature_md: str | None = None,
) -> CheckResult:
    """Run all checks against the given file contents."""
    records = export.records
    errors: list[str] = []
    try:
        entries = parse(bib_text)
    except BibError as e:
        return CheckResult([f"references.bib: {e}"], bib_text, citations_md or "", results_md or "")
    errors += [f"references.bib: {msg}" for msg in validate(entries)]
    canonical = format_bib(entries) if entries else ""
    if bib_text != canonical:
        errors.append(
            "references.bib is not in canonical form; run "
            "`python scripts/check_citations.py --write`"
        )
    bib = {e.key: e for e in entries}
    for r in records:
        if r.kind == "cite" and r.key not in bib:
            errors.append(f"{r.decl}: cites unknown key `{r.key}` (add it to docs/references.bib)")
    associated = paper_keys or set()
    errors.extend(
        f"project.toml: unknown paper key `{key}`" for key in sorted(associated - bib.keys())
    )
    used = (
        {r.key for r in records if r.kind == "cite"}
        | keys_mentioned_in_sources(set(bib), lean_dirs)
        | associated
        | (registry_keys or set())
    )
    errors += [
        f"references.bib: entry `{k}` is not referenced by any declaration or docstring"
        for k in sorted(set(bib) - used)
    ]
    generated = render_citations_md(records, bib)
    if citations_md != generated:
        errors.append("docs/CITATIONS.md is stale; run `python scripts/check_citations.py --write`")
    matrix = render_results_md(export, bib)
    if results_md != matrix:
        errors.append(
            "docs/RESULTS_MATRIX.md is stale; run `python scripts/check_citations.py --write`"
        )
    literature_index = None
    if literature is not None:
        literature_index, literature_errors = render_literature_names_md(export, bib, literature)
        errors.extend(literature_errors)
        if literature_index is not None and literature_index != literature_md:
            errors.append(
                "docs/LITERATURE_NAMES.md is stale. Run `python scripts/check_citations.py --write`"
            )
    return CheckResult(errors, canonical, generated, matrix, literature_index)


def _read(path: Path) -> str | None:
    return path.read_text(encoding="utf-8") if path.exists() else None


def main(argv: list[str] | None = None) -> int:
    """Command-line entry point."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--provenance", type=Path, help="JSON output of `lake exe citations`")
    parser.add_argument(
        "--write", action="store_true", help="rewrite references.bib and the generated indexes"
    )
    args = parser.parse_args(argv)
    export = load_export(args.provenance)
    project = _read(ROOT / "docs" / "project.toml")
    paper_keys = set(tomllib.loads(project).get("papers", {})) if project else set()
    registry_path = ROOT / "registry/catalogue.json"
    registry_gz_path = ROOT / "registry/catalogue.json.gz"
    registry_keys = set()
    if registry_path.exists() or registry_gz_path.exists():
        raw_catalogue = (
            registry_path.read_bytes()
            if registry_path.exists()
            else gzip.decompress(registry_gz_path.read_bytes())
        )
        catalogue = json.loads(raw_catalogue.decode("utf-8"))
        registry_keys = {
            reference["key"]
            for result in catalogue["results"]
            for revision in result["revisions"]
            for reference in revision["novelty"]["literature"]
        }
    try:
        literature = LiteratureNames.from_toml(LITERATURE_TOML.read_text(encoding="utf-8"))
    except (OSError, KeyError, tomllib.TOMLDecodeError) as error:
        print(f"error: {LITERATURE_TOML.name}: {error}", file=sys.stderr)
        return 1

    def check_files() -> CheckResult:
        return run_checks(
            export,
            _read(BIB) or "",
            _read(CITATIONS_MD),
            _read(RESULTS_MD),
            LEAN_DIRS,
            paper_keys=paper_keys,
            registry_keys=registry_keys,
            literature=literature,
            literature_md=_read(LITERATURE_MD),
        )

    result = check_files()
    if args.write:
        BIB.write_text(result.bib, encoding="utf-8")
        CITATIONS_MD.write_text(result.citations_md, encoding="utf-8")
        RESULTS_MD.write_text(result.results_md, encoding="utf-8")
        if result.literature_md is not None:
            LITERATURE_MD.write_text(result.literature_md, encoding="utf-8")
        result = check_files()
    for msg in result.errors:
        print(f"error: {msg}", file=sys.stderr)
    if result.errors:
        return 1
    print(
        f"citations: {len(export.records)} provenance records, "
        f"{len(export.classifications)} classified results; bibliography and indexes consistent."
    )
    print(f"literature names: all {len(export.main_results)} tagged headline results are indexed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
