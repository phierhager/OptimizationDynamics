from pathlib import Path

from bibtex import format_bib, parse
from check_citations import (
    Alias,
    Classification,
    Export,
    LiteratureNames,
    Record,
    keys_mentioned_in_sources,
    parse_export,
    render_citations_md,
    render_literature_names_md,
    render_results_md,
    run_checks,
)

BIB = format_bib(
    parse(
        """@Article{korpelevich1976, author={G. M. Korpelevich}, title={The extragradient method},
        journal={Matecon}, year={1976}, url={https://example.org/k}}
        @Misc{tseng1995, author={P. Tseng}, title={On linear convergence}, year={1995},
        doi={10.1016/0377-0427(95)00031-3}}"""
    )
)

REC = [
    Record("A.eg", "cite", "M", "Extragradient converges.", "korpelevich1976", "Thm 1", "exact"),
    Record("A.new", "original", "M", "A new result.", note="draft"),
    Record("A.folk", "folklore", "M", "A standard fact."),
]

VOCAB = {
    "problem": [("monotone", "monotone operators"), ("weakMinty", "weak Minty")],
    "algorithm": [("extragradient", "EG"), ("mirrorProx", "MP")],
    "mode": [("ergodic", "averages"), ("lastIterate", "last iterate")],
}

CLS = [Classification("A.eg", "monotone", "extragradient", "lastIterate", "o(1)")]


def export(records: list[Record] = REC, cls: list[Classification] = CLS) -> Export:
    return Export(records, cls, VOCAB)


def lean_dir_mentioning(tmp_path: Path, text: str) -> list[Path]:
    (tmp_path / "X.lean").write_text(text, encoding="utf-8")
    return [tmp_path]


def test_same_year_multi_letter_source_references_are_detected(tmp_path: Path) -> None:
    keys = {"paperlib2026z", "paperlib2026aa", "paperlib2026ab"}
    dirs = lean_dir_mentioning(tmp_path, "/-- See [paperlib2026aa] and [paperlib2026ab]. -/")
    assert keys_mentioned_in_sources(keys, dirs) == {"paperlib2026aa", "paperlib2026ab"}


def test_consistent(tmp_path: Path) -> None:
    dirs = lean_dir_mentioning(tmp_path, "/-- see [tseng1995] -/")
    bib = {e.key: e for e in parse(BIB)}
    md = render_citations_md(REC, bib)
    matrix = render_results_md(export(), bib)
    result = run_checks(export(), BIB, md, matrix, dirs)
    assert result.errors == []
    assert result.bib == BIB
    assert "| `A.eg` | Extragradient converges. | Korpelevich (1976)" in md
    assert "Cited by: `A.eg`" in md
    assert "| Problem class | Mirror-Prox |" in matrix
    assert "| Monotone | Last iterate |" in matrix
    assert "- **extragradient**, lastIterate, o(1): `A.eg` ([korpelevich1976], Thm 1)" in matrix


def test_unknown_unused_stale_noncanonical(tmp_path: Path) -> None:
    dirs = lean_dir_mentioning(tmp_path, "")
    recs = [*REC, Record("A.bad", "cite", "M", "s", "nobody2020", "", "exact")]
    result = run_checks(export(recs), BIB.replace("  ", " "), "stale", "stale", dirs)
    text = "\n".join(result.errors)
    assert "A.bad: cites unknown key `nobody2020`" in text
    assert "entry `tseng1995` is not referenced" in text
    assert "CITATIONS.md is stale" in text
    assert "RESULTS_MATRIX.md is stale" in text
    assert "not in canonical form" in text


def test_empty(tmp_path: Path) -> None:
    empty = export([], [])
    md = render_citations_md([], {})
    matrix = render_results_md(empty, {})
    result = run_checks(empty, "", md, matrix, lean_dir_mentioning(tmp_path, ""))
    assert result.errors == []
    assert "_No classified results yet._" in matrix


def test_parse_export() -> None:
    raw = """{"provenance": [{"decl": "B", "kind": "folklore"}, {"decl": "A", "kind": "folklore"}],
      "taxonomy": [{"decl": "A", "problem": "monotone", "algorithm": "mirrorProx",
                    "mode": "ergodic", "rate": ""}],
      "vocabulary": {"problem": [{"name": "monotone", "description": "d"}]},
      "main_results": ["A"], "declarations": {"A": "M", "B": "M"},
      "aliases": [{"name": "oldA", "target": "A", "deprecated": true}]}"""
    e = parse_export(raw)
    assert [r.decl for r in e.records] == ["A", "B"]
    assert e.classifications[0].algorithm == "mirrorProx"
    assert e.vocabulary["problem"] == [("monotone", "d")]
    assert e.main_results == {"A"}
    assert e.declarations["A"] == "M"
    assert e.aliases == [Alias("oldA", "A", True)]


def test_literature_index_checks_each_headline_row(tmp_path: Path) -> None:
    e = export()
    e.main_results = {"A.folk"}
    e.declarations = {"A.eg": "M", "A.folk": "M", "A.former": "M"}
    e.aliases = [Alias("A.common", "A.folk", False), Alias("A.exists_lt_bound", "A.folk", True)]
    names = LiteratureNames.from_toml(
        """[results]
"A.eg" = "Extragradient convergence"
"A.folk" = "A standard bound"
[interfaces]
[fields]
"M" = "Fixed-point theory"
[former]
"A.folk" = ["A.former"]
"""
    )
    bib = {entry.key: entry for entry in parse(BIB)}
    index, errors = render_literature_names_md(e, bib, names)
    assert not errors
    assert index is not None
    row = next(line for line in index.splitlines() if line.startswith("| `A.folk` |"))
    assert "| `A.common` | Fixed-point theory | Folklore | [M](../M.lean) |" in row
    assert row.endswith("| `A.exists_lt_bound`, `A.former` |")
    assert "Thm 1 · Korpelevich (1976)" in index

    dirs = lean_dir_mentioning(tmp_path, "/-- see [tseng1995] -/")
    result = run_checks(
        e,
        BIB,
        render_citations_md(REC, bib),
        render_results_md(e, bib),
        dirs,
        literature=names,
        literature_md=index.replace(row + "\n", ""),
    )
    assert result.errors == [
        "docs/LITERATURE_NAMES.md is stale. Run `python scripts/check_citations.py --write`"
    ]


def test_literature_metadata_checks_live_tags_and_canonical_names() -> None:
    e = export()
    e.main_results = {"A.folk", "A.uncited"}
    e.declarations = {"A.eg": "M", "A.folk": "M", "A.uncited": "M"}
    e.aliases = [Alias("A.folk", "A.replacement", True)]
    names = LiteratureNames(
        {"A.eg": "Extragradient", "A.folk": "Standard bound"}, {}, {"M": "VIs"}, {}
    )
    index, errors = render_literature_names_md(e, {}, names)
    assert index is None
    assert "literature_names.toml: missing reviewed result name for `A.uncited`" in errors
    assert "literature_names.toml: `A.uncited` has no provenance" in errors
    assert "literature_names.toml: `A.folk` must name a canonical public declaration" in errors


def test_literature_index_rejects_proof_shaped_primary_names() -> None:
    decl = "A.exists_lt_gap"
    e = Export([Record(decl, "folklore", "M", "")], [], {}, {decl}, {decl: "M"})
    names = LiteratureNames({decl: "Best-iterate gap bound"}, {}, {"M": "VIs"}, {})
    index, errors = render_literature_names_md(e, {}, names)
    assert index is None
    assert errors == [
        f"literature_names.toml: `{decl}` needs a primary name describing the mathematical result"
    ]


def test_result_names_use_snake_case_outcomes() -> None:
    canonical = "A.proximalGradient_objective_gap_le"
    legacy = "A.proximalGradient_objectiveGap_le"
    declarations = {
        canonical: "Objective gap",
        "A.IsGradientFlow.energyDissipation": "Energy dissipation",
        "A.robbinsMonro_almostSureConvergence": "Almost-sure convergence",
        "A.halpern_strong_convergence_of_Lipschitz": "Strong convergence",
    }
    main = {canonical, "A.IsGradientFlow.energyDissipation"}
    classifications = [
        Classification(
            "A.robbinsMonro_almostSureConvergence", "general", "robbinsMonro", "almostSure"
        ),
        Classification(
            "A.halpern_strong_convergence_of_Lipschitz", "general", "halpern", "lastIterate"
        ),
    ]
    e = Export(
        [Record(decl, "folklore", "M", "") for decl in declarations],
        classifications,
        {},
        main,
        dict.fromkeys(declarations, "M"),
        [Alias(legacy, canonical, True)],
    )
    names = LiteratureNames(declarations, {}, {"M": "Optimization"}, {})
    index, errors = render_literature_names_md(e, {}, names)
    assert index is None
    assert errors == [
        f"literature_names.toml: `{decl}` must use snake_case outcome phrases"
        for decl in sorted(declarations.keys() - {canonical})
    ]


def test_theorem_suffix_is_allowed_only_as_a_deprecated_name() -> None:
    canonical = "A.maximal_monotone_iff_surjective"
    preferred = "A.minty_surjectivity"
    former = "A.mintySurjectivityTheorem"
    e = Export(
        [Record(canonical, "folklore", "M", "")],
        [],
        {},
        {canonical},
        {canonical: "M"},
        [Alias(preferred, canonical, False), Alias(former, canonical, True)],
    )
    names = LiteratureNames({canonical: "Minty surjectivity"}, {}, {"M": "Monotone operators"}, {})
    index, errors = render_literature_names_md(e, {}, names)
    assert not errors
    assert index is not None
    assert f"| `{preferred}` |" in index
    assert index.splitlines()[-1].endswith(f"| `{former}` |")

    e.aliases[-1] = Alias(former, canonical, False)
    index, errors = render_literature_names_md(e, {}, names)
    assert index is None
    assert errors == [f"literature_names.toml: omit 'theorem' from the public name `{former}`"]


def test_registry_literature_comparison_counts_as_a_bibliography_use(tmp_path: Path) -> None:
    bib = {entry.key: entry for entry in parse(BIB)}
    result = run_checks(
        export(),
        BIB,
        render_citations_md(REC, bib),
        render_results_md(export(), bib),
        lean_dir_mentioning(tmp_path, ""),
        registry_keys={"tseng1995"},
    )
    assert result.errors == []
