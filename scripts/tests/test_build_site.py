from pathlib import Path

import pytest

from bibtex import Entry
from build_site import (
    NAV,
    api_declarations,
    copy_api,
    page,
    related_papers,
    render_citation_page,
    render_people,
    render_results,
    roadmap_counts,
    verify_project_links,
    verify_search_index,
)
from check_citations import Classification, Export, Record

MODULE = "OptimizationDynamics.VI.Basic"
DECL = "OptimizationDynamics.test_theorem"
PAPER = "test2026"


def test_index_links_classification_to_the_verified_api_and_bibliography(tmp_path: Path) -> None:
    api_dir = tmp_path / "docs"
    page = api_dir / "OptimizationDynamics/VI/Basic.html"
    page.parent.mkdir(parents=True)
    page.write_text(f'<div class="decl" id="{DECL}">Theorem</div>')
    (api_dir / "OptimizationDynamics/All.html").touch()
    modules = {MODULE, "OptimizationDynamics.All"}
    api = api_declarations(api_dir, modules)
    bib = {
        PAPER: Entry(
            "misc",
            PAPER,
            {
                "title": "Public source",
                "author": "A. Author and B. Author and C. Author",
                "eprint": "0809.0815",
                "year": "2026",
            },
        )
    }
    record = Record(
        DECL,
        "cite",
        MODULE,
        f"**Gap bound.** The code `x' ≤ 0` is *feasible*. See [{PAPER}]. <script>test</script>",
        PAPER,
        "Theorem 1 (arXiv v2)",
        "adapted",
    )
    classification = Classification(DECL, "minty", "extragradient", "ergodic", "O(1/T)")
    vocabulary = {
        "problem": [("minty", "Minty solutions")],
        "algorithm": [("mirrorProx", "Mirror-Prox"), ("extragradient", "Extragradient")],
        "mode": [("ergodic", "Ergodic rates")],
    }
    associations = related_papers({PAPER: [DECL]}, bib, api)
    index = render_results(
        Export([record], [classification], vocabulary),
        api,
        bib,
        associations,
        {DECL: "Ergodic Minty-gap bound"},
    )
    assert f"api/OptimizationDynamics/VI/Basic.html#{DECL}" in index
    assert ">Ergodic Minty-gap bound</a></h3>" in index
    assert f">{DECL}</a></code>" in index
    assert 'href="literature.html"' in index
    assert (
        f'<a href="sources.html#{PAPER}">Public source</a> · A. Author and B. Author and C. Author'
        " (2026)" in index
    )
    assert 'data-problem="minty"' in index
    assert 'href="results.html?problem=minty&amp;algorithm=mirrorProx#results-list"' in index
    assert '<th scope="col">Mirror-Prox</th>' in index
    assert '<th scope="col">Extragradient</th>' not in index
    assert 'data-algorithm="mirrorProx"' in index
    assert "<strong>Gap bound.</strong>" in index
    assert "<code>x' ≤ 0</code>" in index
    assert "<em>feasible</em>" in index
    assert f'<a href="sources.html#{PAPER}">{PAPER}</a>' in index
    assert "&lt;script&gt;test&lt;/script&gt;" in index
    assert 'data-mode="ergodic"' in index
    assert 'href="https://arxiv.org/abs/0809.0815v2">Theorem 1 (arXiv v2)</a>' in index

    output = tmp_path / "site"
    copy_api(api_dir, output, modules, {DECL}, preview=True)
    linked = output / "api/OptimizationDynamics/VI/Basic.html"
    assert f"../../../results.html#{DECL}" in linked.read_text()


def test_people_has_maintainer_and_contributors_as_primary_sections() -> None:
    people = render_people(
        "About the project.",
        [
            {
                "name": "A. Maintainer",
                "role": "maintainer",
                "contribution": "Lean development.",
            },
        ],
        "Optimization Dynamics welcomes contributions.",
        [],
        "Example Library grew out of research with B. Collaborator and C. Collaborator.",
    )
    maintainer = people.index('<h2 id="maintainer-heading">Maintainer</h2>')
    assert people.index("citations record authorship") < maintainer
    assert maintainer < people.index('<h2 id="contribute">Contributors</h2>')
    assert "research-collaborators" not in people
    assert '<div class="topic maintainer"><h3>A. Maintainer</h3>' in people
    contributors = people.split('<section aria-labelledby="contribute">', 1)[1].split(
        "</section>", 1
    )[0]
    assert '<h2 id="contribute">Contributors</h2>' in contributors
    assert "Optimization Dynamics welcomes contributions." in contributors
    assert "Software contributors are credited here" in contributors
    assert "grew out of research with B. Collaborator and C. Collaborator." in contributors
    assert '<a href="results.html">Formalized results</a>' in people
    assert '<a href="sources.html">Papers and sources</a>' in people


def test_roadmap_counts_reads_research_program(tmp_path: Path) -> None:
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs/RESEARCH_PROGRAM.md").write_text(
        "| 2.01 | Foo | `Checked` |\n| 2.02 | Bar | Partial |\n| 3.01 | Baz | `Unassessed` |\n"
    )
    assert roadmap_counts(tmp_path) == {"Checked": 1, "Partial": 1, "Open": 0, "Unassessed": 1}


def test_render_citation_page_generates_bibtex_ris_csl_and_snapshot() -> None:
    cff = (
        'cff-version: 1.2.0\nversion: "0.2.0"\ndate-released: 2026-12-15\n'
        "authors:\n  - family-names: Hierhager\n    given-names: Philip\n"
        '    orcid: "https://orcid.org/0009-0009-9503-509X"\n'
    )
    rev = "f052aef2026d526a1d712faac81f2a618170216c"
    html, bib, ris, csl = render_citation_page(
        title="Optimization Dynamics",
        repository="phierhager/OptimizationDynamics",
        version="0.2.0",
        license_id="Apache-2.0",
        lean="v4.34.1",
        release_html='<a href="https://example.com">Development snapshot f052aef</a>',
        cff_text=cff,
        revision=rev,
    )
    assert "@software{hierhager2026optimizationdynamics_v0_2_0," in bib
    assert "@misc{hierhager2026optimizationdynamics_v0_2_0_misc," in bib
    assert "@software{hierhager2026optimizationdynamics_f052aef," in bib
    assert "orcid        = {https://orcid.org/0009-0009-9503-509X}" in bib
    assert "TY  - COMP" in ris and "AU  - Hierhager, Philip" in ris
    assert '"type": "software"' in csl and '"version": "v0.2.0"' in csl
    assert 'href="citation.bib"' in html and 'href="citation.ris"' in html
    assert 'href="citation.json"' in html and "f052aef" in html


def test_people_renders_only_explicit_software_contributors() -> None:
    people = render_people(
        "About the project.",
        [{"name": "A. Maintainer", "role": "maintainer", "contribution": "Lean development."}],
        "Contributions welcome.",
        [
            {
                "name": "D. Contributor",
                "github": "contributor-dev",
                "contribution": "Proof tooling.",
            }
        ],
    )
    contributors = people.split('<section aria-labelledby="contribute">', 1)[1].split(
        "</section>", 1
    )[0]
    assert '<a href="https://github.com/contributor-dev">D. Contributor</a>' in contributors
    assert "Proof tooling." in contributors
    assert "A. Maintainer" not in contributors


def test_unreviewed_search_module_and_paper_links_fail(tmp_path: Path) -> None:
    path = tmp_path / "declaration-data-OptimizationDynamics.Private.bmp"
    path.write_text("{}")
    with pytest.raises(ValueError, match="outside the release"):
        copy_api(tmp_path, tmp_path / "output", {MODULE}, set(), preview=True)
    with pytest.raises(ValueError, match="outside the API"):
        related_papers(
            {PAPER: ["OptimizationDynamics.embargoed"]}, {PAPER: Entry("misc", PAPER)}, {}
        )


def test_stale_search_entries_cannot_pass_as_a_public_module(tmp_path: Path) -> None:
    search = tmp_path / "declarations/declaration-data.bmp"
    search.parent.mkdir()
    search.write_text(
        '{"modules": {}, "declarations": {"Private.hidden": '
        '{"docLink": "./OptimizationDynamics/VI/Basic.html#Private.hidden"}}}'
    )
    with pytest.raises(ValueError, match="undocumented declaration"):
        verify_search_index(tmp_path, {MODULE}, {DECL: "api/OptimizationDynamics/VI/Basic.html"})


def test_search_index_accepts_structure_field_anchors(tmp_path: Path) -> None:
    page = tmp_path / "OptimizationDynamics/VI/Basic.html"
    page.parent.mkdir(parents=True)
    page.write_text('<li id="A.field" class="structure_field">field</li>')
    search = tmp_path / "declarations/declaration-data.bmp"
    search.parent.mkdir()
    search.write_text(
        '{"modules": {}, "declarations": {"A.field": '
        '{"docLink": "./OptimizationDynamics/VI/Basic.html#A.field"}}}'
    )
    index: dict[str, str] = {}
    verify_search_index(tmp_path, {MODULE}, index)
    assert index == {"A.field": "api/OptimizationDynamics/VI/Basic.html#A.field"}


def test_internal_links_must_resolve_to_real_declaration_anchors(tmp_path: Path) -> None:
    (tmp_path / "results.html").write_text('<a href="api.html#A%CE%B1">Lean</a>')
    (tmp_path / "api.html").write_text('<div id="A\u03b1">Lean declaration</div>')
    verify_project_links(tmp_path, {"results.html"})

    (tmp_path / "api.html").write_text('<div id="B">Other declaration</div>')
    with pytest.raises(ValueError, match="missing anchor"):
        verify_project_links(tmp_path, {"results.html"})


def test_api_root_and_pinned_dependency_links_resolve(tmp_path: Path) -> None:
    api = tmp_path / "generated"
    api.mkdir()
    (api / "index.html").write_text('<a href="./">API home</a>')
    (api / "OptimizationDynamics.html").write_text(
        '<a href="Init.html">Imports</a><a href="#top">Top</a>'
    )
    module = api / "OptimizationDynamics/VI/Basic.html"
    module.parent.mkdir(parents=True)
    module.write_text('<a href="../../FixedPointTheorems/kakutani.html#kakutani">Dependency</a>')
    output = tmp_path / "site"
    pinned = "https://github.com/example/dependency/blob/" + "a" * 40
    copy_api(
        api,
        output,
        {MODULE},
        set(),
        preview=False,
        dependency_sources={"FixedPointTheorems": pinned},
    )
    root = (output / "api/OptimizationDynamics.html").read_text()
    assert 'href="https://leanprover-community.github.io/mathlib4_docs/Init.html"' in root
    assert (
        f'href="{pinned}/FixedPointTheorems/kakutani.lean"'
        in (output / "api/OptimizationDynamics/VI/Basic.html").read_text()
    )
    verify_project_links(
        output, {p.relative_to(output).as_posix() for p in (output / "api").rglob("*.html")}
    )


def test_page_shell_resolves_nested_paths_and_marks_the_section() -> None:
    html = page(
        "Project",
        "Description",
        "registry/ODR-1/v1.html",
        "A result",
        "<h1>A result</h1>",
        colophon='<a href="https://github.com/o/r">Source</a>',
    )
    assert '<link rel="stylesheet" href="../../style.css">' in html
    assert '<a class="wordmark" href="../../index.html">' in html
    assert '<a href="../../registry/index.html" aria-current="page">Registry</a>' in html
    assert '<a href="../../mathematics.html">Mathematics</a>' in html
    assert '<a href="../../sources.html">Papers &amp; sources</a>' in html
    assert '<a href="https://github.com/o/r">Source</a>' in html
    assert len(NAV) <= 5


def test_verify_project_links_ignores_docgen_internal_links_only(tmp_path: Path) -> None:
    (tmp_path / "api/M").mkdir(parents=True)
    (tmp_path / "results.html").write_text('<h2 id="ok">OK</h2>', encoding="utf-8")
    (tmp_path / "api/M/A.html").write_text(
        '<a href="A.html#missing-field">f</a>'
        '<a href="Filtered/Common*.html">g</a>'
        '<a href="../../results.html#ok">r</a>',
        encoding="utf-8",
    )
    verify_project_links(tmp_path, {"results.html", "api/M/A.html"})

    (tmp_path / "api/M/A.html").write_text(
        '<a href="../../results.html#nope">r</a>', encoding="utf-8"
    )
    with pytest.raises(ValueError, match="missing anchor"):
        verify_project_links(tmp_path, {"results.html", "api/M/A.html"})

    (tmp_path / "api/M/A.html").write_text('<a href="../../missing.html">m</a>', encoding="utf-8")
    with pytest.raises(ValueError, match="missing page or file"):
        verify_project_links(tmp_path, {"results.html", "api/M/A.html"})
