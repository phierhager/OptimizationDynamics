"""Build the academic site and connect release metadata to doc-gen4 declarations."""

from __future__ import annotations

import argparse
import json
import posixpath
import re
import shutil
import sys
import tempfile
import tomllib
from collections import defaultdict
from functools import partial
from html import escape, unescape
from pathlib import Path
from urllib.parse import quote, unquote, urlencode, urlsplit

from markdown_it import MarkdownIt

from bibtex import Entry, parse
from build_api import API_OUTPUT, inputs_fingerprint
from check_citations import (
    Classification,
    Export,
    LiteratureNames,
    Record,
    algorithm_family,
    classification_label,
    load_export,
)
from check_imports import CORE, scan_imports
from knowledge_graph import site_section as knowledge_graph_section
from lean_headers import LEAN_HEADER
from project_metadata import MATHLIB_DOCS, lean_version, package_name
from public_snapshot import RECEIPT, digest, verified_current, verify_receipt
from result_publication import render_catalogue
from result_registry import load as load_registry
from result_registry import validate as validate_registry
from result_registry import verify_remote_reviews

ROOT = Path(__file__).resolve().parent.parent
# Primary navigation; secondary pages are linked from the footer of every page.
NAV = (
    ("mathematics.html", "Mathematics"),
    ("results.html", "Results"),
    ("registry/index.html", "Registry"),
    ("documentation.html", "Documentation"),
)
FOOTER = (
    ("sources.html", "Papers & sources"),
    ("citation.html", "Cite"),
    ("people.html", "People"),
)
GRAPH_NAV = ("graph.html", "Knowledge graph")
REGISTRY_PAGE = re.compile(
    r"<title>(.*?) · [^<]*</title>(.*?)<link rel=\"stylesheet\"[^>]*>.*?"
    r'<main id="content">(.*)</main></body></html>',
    re.DOTALL,
)
DECL_TAG = re.compile(r'<div class="decl(?: sorried)?" id="([^"]+)">')
HTML_LINK = re.compile(r'href="([^"]+)"')
HTML_ID = re.compile(r'\sid="([^"]+)"')
ASSET_SUFFIXES = {".bib", ".bmp", ".css", ".gif", ".html", ".ico", ".js", ".json", ".png", ".svg"}
MARKDOWN = MarkdownIt("commonmark", {"html": False}).enable("table")


def href(path: str, label: str) -> str:
    """Render a link with an escaped target and label."""
    return f'<a href="{escape(path, quote=True)}">{escape(label)}</a>'


def anchor(name: str) -> str:
    """Stable HTML fragment for a Lean declaration or bibliography key."""
    return quote(name, safe=".")


def list_of(items: list[str]) -> str:
    """Wrap rendered items in a list."""
    return "<ul>" + "".join(f"<li>{item}</li>" for item in items) + "</ul>"


def page(
    project: str,
    description: str,
    path: str,
    title: str,
    body: str,
    *,
    nav: tuple[tuple[str, str], ...] = NAV,
    footer: tuple[tuple[str, str], ...] = FOOTER,
    colophon: str = "",
    stylesheets: tuple[str, ...] = (),
    head: str = "",
) -> str:
    """Render the common academic site layout for the page at `path` (relative to the root).

    Site-relative `nav` and `footer` targets are resolved from the page's directory; `colophon`
    (release and source information) is HTML with absolute links only.
    """
    base = "../" * path.count("/")

    def link(target: str, label: str) -> str:
        url = target if urlsplit(target).scheme else base + target
        return f'<a href="{escape(url, quote=True)}">{escape(label)}</a>'

    def current(target: str) -> bool:
        section = target.removesuffix("index.html")
        return path == target or (section.endswith("/") and path.startswith(section))

    navigation = "".join(
        f'<a href="{base}{target}"'
        + (' aria-current="page"' if current(target) else "")
        + f">{escape(label)}</a>"
        for target, label in nav
    )
    links = "".join(
        f'<link rel="stylesheet" href="{base}{escape(sheet)}">'
        for sheet in ("style.css", *stylesheets)
    )
    return (
        '<!doctype html>\n<html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        f'<meta name="description" content="{escape(description, quote=True)}">'
        f'<link rel="icon" type="image/svg+xml" href="{base}favicon.svg">'
        f"<title>{escape(title)} · {escape(project)}</title>{head}{links}</head><body>"
        '<a class="skip" href="#content">Skip to content</a>'
        f'<header><div class="shell"><a class="wordmark" href="{base}index.html">'
        f"{escape(project)}</a>"
        f'<nav aria-label="Project">{navigation}</nav></div></header>'
        f'<main class="shell" id="content">{body}</main>'
        f'<footer><div class="shell"><nav aria-label="More">'
        f"{''.join(link(target, label) for target, label in footer)}</nav>"
        f'<p class="colophon">{colophon}</p></div></footer>'
        "</body></html>\n"
    )


def api_declarations(api: Path, modules: set[str]) -> dict[str, str]:
    """Resolve declarations from the actual doc-gen4 pages and check project module coverage."""
    expected = {module.replace(".", "/") + ".html" for module in modules - {CORE}}
    project_dir = api / CORE
    pages = {path.relative_to(api).as_posix() for path in project_dir.rglob("*.html")}
    if pages != expected:
        raise ValueError(f"API pages differ from the candidate modules: {pages ^ expected}")
    declarations: dict[str, str] = {}
    for path in sorted(pages):
        for identifier in DECL_TAG.findall((api / path).read_text(encoding="utf-8")):
            declaration = unescape(identifier)
            declarations[declaration] = f"api/{path}#{anchor(declaration)}"
    return declarations


def verify_search_index(api: Path, modules: set[str], declarations: dict[str, str]) -> None:
    """Reject project search entries from outside the documented snapshot."""
    data = json.loads((api / "declarations/declaration-data.bmp").read_text(encoding="utf-8"))
    for module in data["modules"]:
        if (module == CORE or module.startswith(f"{CORE}.")) and module not in modules:
            raise ValueError(f"Search index includes a module outside the release: {module}")
    pages = {module.replace(".", "/") + ".html" for module in modules}
    ids_by_path: dict[str, set[str]] = {}
    for declaration, metadata in data["declarations"].items():
        target = urlsplit(metadata["docLink"])
        path = target.path.removeprefix("./")
        if not (path.startswith(f"{CORE}/") or path == f"{CORE}.html"):
            continue
        if path not in pages or unquote(target.fragment) != declaration:
            raise ValueError(f"Search index includes an undocumented declaration: {declaration}")
        if path not in ids_by_path:
            text = (api / path).read_text(encoding="utf-8") if (api / path).is_file() else ""
            ids_by_path[path] = {unescape(identifier) for identifier in HTML_ID.findall(text)}
        if declaration not in ids_by_path[path]:
            raise ValueError(f"Search index includes an undocumented declaration: {declaration}")
        declarations[declaration] = f"api/{path}#{anchor(declaration)}"


def upstream_links(
    text: str, page_path: Path, api: Path, dependency_sources: dict[str, str] | None = None
) -> str:
    """Resolve upstream imports to documentation or immutable dependency source."""
    external = {"Mathlib", "Lean", "Init", "Std", "Lake", "Batteries", "Aesop", "Qq"}

    def replace(match: re.Match[str]) -> str:
        url = urlsplit(unescape(match[1]))
        if url.scheme or url.netloc or not url.path.endswith(".html"):
            return match[0]
        relative = posixpath.normpath((page_path.parent / url.path).as_posix())
        prefix = relative.split("/")[0].removesuffix(".html")
        if (api / relative).exists():
            return match[0]
        if source := (dependency_sources or {}).get(prefix):
            target = f"{source}/{relative.removesuffix('.html')}.lean"
        elif prefix in external:
            target = f"{MATHLIB_DOCS}{relative}"
            if url.fragment:
                target += f"#{url.fragment}"
        else:
            return match[0]
        return f'href="{escape(target, quote=True)}"'

    return HTML_LINK.sub(replace, text)


def verify_project_links(output: Path, pages: set[str]) -> None:
    """Verify local navigation and result anchors in the finished site.

    Project pages and links leaving `api/` (e.g. `results.html#...`) are checked
    strictly for both file existence and fragment anchors. Internal `api/ -> api/`
    links emitted by doc-gen4 itself (such as structure-projection anchors or
    auto-linked backticked prose like `Filtered/Common*.lean`) do not block
    publication.
    """
    api_root = (output / "api").resolve()
    identifiers: dict[Path, set[str]] = {}
    for path in sorted(pages):
        source = output / path
        source_in_api = path.startswith("api/")
        for raw in HTML_LINK.findall(source.read_text(encoding="utf-8")):
            link = urlsplit(unescape(raw))
            if link.scheme or link.netloc:
                continue
            destination = (source.parent / unquote(link.path)).resolve() if link.path else source
            if destination.is_dir():
                destination /= "index.html"
            if source_in_api and destination.is_relative_to(api_root):
                continue
            if not destination.is_relative_to(output) or not destination.is_file():
                raise ValueError(f"{path} links to a missing page or file: {raw}")
            if link.fragment and link.fragment != "top":
                if destination not in identifiers:
                    document = destination.read_text(encoding="utf-8")
                    identifiers[destination] = {
                        unescape(name) for name in HTML_ID.findall(document)
                    }
                if unquote(link.fragment) not in identifiers[destination]:
                    raise ValueError(f"{path} links to a missing anchor: {raw}")


def copy_api(
    api: Path,
    output: Path,
    modules: set[str],
    results: set[str],
    *,
    preview: bool,
    dependency_sources: dict[str, str] | None = None,
) -> None:
    """Copy the generated web assets and add links back to indexed results."""
    namespaces = {module.split(".")[0] for module in modules}
    for source in sorted(api.rglob("*")):
        if source.is_symlink():
            raise ValueError(f"Unexpected symlink in API docs: {source.relative_to(api)}")
        if not source.is_file():
            continue
        path = source.relative_to(api)
        if source.suffix not in ASSET_SUFFIXES:
            raise ValueError(f"Unexpected file in API docs: {path}")
        module = path.name.removeprefix("declaration-data-").removesuffix(".bmp")
        project_data = path.name.startswith("declaration-data-") and (
            module.split(".")[0] in namespaces
        )
        if project_data and module not in modules:
            raise ValueError(f"Search data includes a module outside the release: {module}")
        target = output / "api" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if path.suffix != ".html":
            shutil.copyfile(source, target)
            continue
        text = source.read_text(encoding="utf-8")
        if not preview and ('href="file://' in text or 'href="vscode://' in text):
            raise ValueError(f"Local source links in public API page: {path}")
        index = posixpath.relpath(
            "results.html", start=target.parent.relative_to(output).as_posix()
        )

        def annotate(match: re.Match[str], index: str = index) -> str:
            name = unescape(match[1])
            if name not in results:
                return match[0]
            link = href(f"{index}#{anchor(name)}", "Result, provenance, and citations")
            return f'{match[0]}<p class="lig-result-link">{link}</p>'

        if path.parts[0] == CORE:
            text = DECL_TAG.sub(annotate, text)
        target.write_text(upstream_links(text, path, api, dependency_sources), encoding="utf-8")


def related_papers(
    associations: dict[str, list[str]], bib: dict[str, Entry], api: dict[str, str]
) -> dict[str, list[str]]:
    """Index explicit public paper associations by declaration."""
    by_declaration: defaultdict[str, list[str]] = defaultdict(list)
    for key, names in sorted(associations.items()):
        if key not in bib or not names or len(set(names)) != len(names):
            raise ValueError(f"Invalid paper association for {key}")
        for name in names:
            if name not in api:
                raise ValueError(f"Paper {key} references a declaration outside the API: {name}")
            by_declaration[name].append(key)
    return dict(by_declaration)


def source_url(entry: Entry, locator: str = "") -> str:
    """Require a public web URL for a rendered citation."""
    url = entry.link(locator) or ""
    parsed = urlsplit(url)
    if parsed.scheme not in {"https", "http"} or not parsed.hostname or parsed.username:
        raise ValueError(f"Invalid public source URL for {entry.key}")
    return url


def bibliography_credit(entry: Entry) -> str:
    """Render the bibliography's ordered authors or editors and publication year."""
    names = entry.fields.get("author") or entry.fields.get("editor", "")
    year = entry.fields.get("year", "")
    return escape(" ".join(part for part in (names, f"({year})" if year else "") if part))


def render_results(
    export: Export,
    api: dict[str, str],
    bib: dict[str, Entry],
    papers: dict[str, list[str]],
    titles: dict[str, str],
) -> str:
    """Render a matrix and an accessible list with optional client-side filters."""
    records = {record.decl: record for record in export.records}
    classes = {entry.decl: entry for entry in export.classifications}
    names = sorted(records.keys() | classes.keys() | papers.keys())
    if len(records) != len(export.records) or len(classes) != len(export.classifications):
        raise ValueError("Duplicate provenance or convergence records")
    if missing := set(names) - api.keys():
        raise ValueError(f"The result index is missing declarations: {sorted(missing)}")
    if unknown := {r.key for r in export.records if r.kind == "cite"} - bib.keys():
        raise ValueError(f"Unknown citation keys: {sorted(unknown)}")
    vocabulary: dict[str, list[str]] = {}
    for key in ("problem", "algorithm", "mode"):
        used = {getattr(cls, key) for cls in classes.values()}
        known = [name for name, _ in export.vocabulary.get(key, [])]
        if missing := used - set(known):
            raise ValueError(f"Unknown {key} classifications: {sorted(missing)}")
        if key == "algorithm":
            used = {algorithm_family(name) for name in used}
        vocabulary[key] = [name for name in known if name in used]

    labels = {"problem": "Problem class", "algorithm": "Algorithm", "mode": "Convergence mode"}
    filters = "".join(
        f'<label>{label}<select name="{key}"><option value="">All</option>'
        + "".join(
            f'<option value="{escape(name)}">{escape(classification_label(name))}</option>'
            for name in vocabulary[key]
        )
        + "</select></label>"
        for key, label in labels.items()
    )
    cells: defaultdict[tuple[str, str], list[Classification]] = defaultdict(list)
    for classification in classes.values():
        cells[classification.problem, algorithm_family(classification.algorithm)].append(
            classification
        )
    thead = "".join(
        f'<th scope="col">{escape(classification_label(name))}</th>'
        for name in vocabulary["algorithm"]
    )
    matrix_rows = []
    for problem in vocabulary["problem"]:
        cells_html = []
        for algorithm in vocabulary["algorithm"]:
            group = cells[problem, algorithm]
            if group:
                label = ", ".join(
                    map(classification_label, sorted({entry.mode for entry in group}))
                )
                query = urlencode({"problem": problem, "algorithm": algorithm})
                cells_html.append(f"<td>{href(f'results.html?{query}#results-list', label)}</td>")
            else:
                cells_html.append('<td aria-label="No formalized results">—</td>')
        matrix_rows.append(
            f'<tr><th scope="row">{escape(classification_label(problem))}</th>'
            f"{''.join(cells_html)}</tr>"
        )
    matrix = (
        '<div class="matrix" tabindex="0" role="region" aria-label="Convergence matrix">'
        f"<table><caption>Problem class &times; algorithm family</caption><thead><tr>"
        f'<th scope="col">Problem class</th>{thead}</tr></thead>'
        f"<tbody>{''.join(matrix_rows)}</tbody></table></div>"
    )
    references = "\n\n" + "\n".join(f"[{key}]: sources.html#{anchor(key)}" for key in bib)
    articles = []
    for name in names:
        record = records.get(name)
        tag = classes.get(name)
        metadata = (tag.problem, algorithm_family(tag.algorithm), tag.mode) if tag else ("", "", "")
        attributes = " ".join(
            f'data-{key}="{escape(value)}"' for key, value in zip(labels, metadata, strict=True)
        )
        details = []
        if record:
            if record.kind == "cite":
                entry = bib[record.key]
                reference = href(f"sources.html#{anchor(record.key)}", entry.short_author())
                locator = escape(record.locator)
                if entry.link(record.locator) != entry.link():
                    locator = href(source_url(entry, record.locator), record.locator)
                parts = " · ".join(part for part in (locator, escape(record.relation)) if part)
                details.append(f"<p>Literature: {reference}{' · ' + parts if parts else ''}</p>")
            else:
                description = (
                    "Tagged original; see the theorem registry for novelty assessment"
                    if record.kind == "original"
                    else "Standard result"
                )
                details.append(f"<p>{description}</p>")
        if keys := papers.get(name):
            links = []
            for key in keys:
                paper = bib[key]
                link = href(f"sources.html#{anchor(key)}", paper.title())
                links.append(f"{link} · {bibliography_credit(paper)}")
            details.append(f"<p>Associated papers</p>{list_of(links)}")
        fields = (
            (
                classification_label(tag.problem),
                classification_label(tag.algorithm),
                classification_label(tag.mode),
                tag.rate,
            )
            if tag
            else ()
        )
        classification_text = " · ".join(field for field in fields if field)
        lean_link = f"<code>{href(api[name], name)}</code>"
        title = titles.get(name)
        heading = href(api[name], title) if title else lean_link
        articles.append(
            f'<article class="result" id="{escape(name)}" {attributes}>'
            f"<h3>{heading}</h3>"
            + (f"<p>{lean_link}</p>" if title else "")
            + f'<p class="annotation">{escape(classification_text)}</p>'
            + (MARKDOWN.render(record.summary + references) if record and record.summary else "")
            + "".join(details)
            + "</article>"
        )
    return (
        '<h1>Results</h1><p class="intro">Browse the convergence guarantees and follow each '
        "result to its Lean declaration and mathematical source.</p>"
        "<p>The Mirror-Prox column includes Euclidean extragradient and its two-step variant "
        f"EG+. {href('literature.html', 'Literature names and Lean aliases')}</p>"
        f"{matrix}"
        '<h2 id="results-list">Formalized results</h2>'
        '<form id="filters" hidden><label>Search results<input name="search" type="search"></label>'
        f'{filters}</form><p id="result-count" aria-live="polite">{len(names)} results</p>'
        + "".join(articles)
        + '<script src="results.js" defer></script>'
    )


def render_sources(
    bib: dict[str, Entry], records: dict[str, Record], papers: dict[str, list[str]]
) -> str:
    """Render bibliography entries with backlinks to the formalized results."""
    referred: defaultdict[str, list[str]] = defaultdict(list)
    for name, record in records.items():
        if record.kind == "cite":
            referred[record.key].append(name)
    articles = [
        "<h1>Papers &amp; sources</h1>"
        '<p class="intro">Literature behind the formalized results.</p>'
    ]
    if papers:
        articles.append("<h2>Associated papers</h2>")
        articles.append(
            list_of([href(f"#{anchor(key)}", bib[key].title()) for key in sorted(papers)])
        )
        articles.append("<h2>All sources</h2>")

    def results(label: str, names: list[str]) -> str:
        links = (
            href(f"results.html#{anchor(name)}", name.removeprefix("OptimizationDynamics."))
            for name in names
        )
        return f'<p class="annotation">{label}: {" · ".join(links)}</p>' if names else ""

    for key, entry in sorted(bib.items()):
        articles.append(
            f'<article class="reference" id="{escape(anchor(key))}">'
            f"<h3>{href(source_url(entry), entry.title())}</h3>"
            f"<p>{bibliography_credit(entry)}</p>"
            + results("Formalized", sorted(referred[key]))
            + results("Associated results", papers.get(key, []))
            + "</article>"
        )
    return "".join(articles)


def parse_cff_metadata(cff_text: str) -> dict[str, str]:
    """Extract author, ORCID, and release date fields from `CITATION.cff` without PyYAML."""
    info = {
        "family": "",
        "given": "",
        "orcid": "",
        "date_released": "",
        "version": "",
    }
    for line in cff_text.splitlines():
        s = line.strip()
        if m := re.match(r'^family-names:\s*"?([^"]+)"?$', s):
            info["family"] = m[1].strip()
        elif m := re.match(r'^given-names:\s*"?([^"]+)"?$', s):
            info["given"] = m[1].strip()
        elif m := re.match(r'^orcid:\s*"?([^"]+)"?$', s):
            info["orcid"] = m[1].strip()
        elif m := re.match(r'^date-released:\s*"?([^"]+)"?$', s):
            info["date_released"] = m[1].strip()
        elif m := re.match(r'^version:\s*"?([^"]+)"?$', s):
            info["version"] = m[1].strip()
    return info


def software_citation_assets(
    *,
    title: str,
    repository: str,
    version: str,
    license_id: str,
    lean: str,
    cff_text: str,
    revision: str | None = None,
    doi: str | None = None,
) -> tuple[str, str, str, str]:
    """Generate BibTeX, `@misc` BibTeX, RIS, and CSL-JSON citations from `CITATION.cff`."""
    meta = parse_cff_metadata(cff_text)
    family = meta["family"] or "Hierhager"
    given = meta["given"] or "Philip"
    author_display = f"{given} {family}"
    author_bib = f"{family}, {given}"
    date_released = meta["date_released"] or "2026-12-15"
    year = date_released[:4]
    github = f"https://github.com/{repository}"
    release_url = f"{github}/releases/tag/v{version}"
    key_base = re.sub(r"[^a-z0-9]", "", f"{family.lower()}{year}optimizationdynamics")
    rel_key = f"{key_base}_v{version.replace('.', '_')}"
    doi_line = f"  doi          = {{{doi}}},\n" if doi else ""
    orcid_line = f"  orcid        = {{{meta['orcid']}}},\n" if meta["orcid"] else ""
    bib_release = (
        f"@software{{{rel_key},\n"
        f"  author       = {{{author_bib}}},\n"
        f"{orcid_line}"
        f"  title        = {{{title}}},\n"
        f"  year         = {{{year}}},\n"
        f"  version      = {{v{version}}},\n"
        f"  date         = {{{date_released}}},\n"
        f"  url          = {{{release_url}}},\n"
        f"{doi_line}"
        f"  license      = {{{license_id}}},\n"
        f"  note         = {{Lean {lean} formalization. Repository: {github}}}\n"
        "}\n"
    )
    bib_misc = (
        f"@misc{{{rel_key}_misc,\n"
        f"  author       = {{{author_bib}}},\n"
        f"  title        = {{{title} (v{version})}},\n"
        f"  year         = {{{year}}},\n"
        f"  howpublished = {{\\url{{{release_url}}}}},\n"
        f"{doi_line}"
        f"  note         = {{Software, Lean {lean}, {license_id}. Repository: {github}}}\n"
        "}\n"
    )
    bib_parts = [bib_release, bib_misc]
    if revision:
        short = revision[:7]
        bib_parts.append(
            f"@software{{{key_base}_{short},\n"
            f"  author       = {{{author_bib}}},\n"
            f"{orcid_line}"
            f"  title        = {{{title}}},\n"
            f"  year         = {{{year}}},\n"
            f"  version      = {{commit {short}}},\n"
            f"  url          = {{{github}/tree/{revision}}},\n"
            f"  license      = {{{license_id}}},\n"
            f"  note         = {{Development snapshot (unreleased post-v{version}); "
            f"Lean {lean}.}}\n"
            "}\n"
        )
    bib_file = "\n".join(bib_parts)
    ris_lines = [
        "TY  - COMP",
        f"AU  - {family}, {given}",
        f"TI  - {title}",
        f"PY  - {year}",
        f"DA  - {date_released.replace('-', '/')}/",
        f"ET  - v{version}",
        f"UR  - {release_url}",
        *([] if not doi else [f"DO  - {doi}"]),
        f"N1  - Lean {lean}; License: {license_id}; Repository: {github}",
        "ER  - ",
    ]
    ris_file = "\n".join(ris_lines) + "\n"
    csl = {
        "id": rel_key,
        "type": "software",
        "title": title,
        "author": [{"family": family, "given": given}],
        "issued": {"date-parts": [[int(part) for part in date_released.split("-")]]},
        "version": f"v{version}",
        "URL": release_url,
        **({"DOI": doi} if doi else {}),
        "note": f"Lean {lean}; {license_id}; {author_display}; {github}",
    }
    return bib_file, ris_file, json.dumps(csl, indent=2, ensure_ascii=False) + "\n", bib_release


def render_citation_page(
    *,
    title: str,
    repository: str,
    version: str,
    license_id: str,
    lean: str,
    release_html: str,
    cff_text: str,
    revision: str | None = None,
    doi: str | None = None,
) -> tuple[str, str, str, str]:
    """Render the full Citation page alongside downloadable `.bib`, `.ris`, and CSL-JSON."""
    meta = parse_cff_metadata(cff_text)
    bib_file, ris_file, csl_file, bib_release = software_citation_assets(
        title=title,
        repository=repository,
        version=version,
        license_id=license_id,
        lean=lean,
        cff_text=cff_text,
        revision=revision,
        doi=doi,
    )
    github = f"https://github.com/{repository}"
    release_url = f"{github}/releases/tag/v{version}"
    family = meta["family"] or "Hierhager"
    given = meta["given"] or "Philip"
    date_released = meta["date_released"] or "2026-12-15"
    year = date_released[:4]
    author_html = (
        f"{escape(given)} {escape(family)} ({href(meta['orcid'], meta['orcid'])})"
        if meta["orcid"]
        else f"{escape(given)} {escape(family)}"
    )
    doi_row = (
        f'<tr><th scope="row">DOI</th><td>{href(f"https://doi.org/{doi}", doi)}</td></tr>'
        if doi
        else ""
    )
    snapshot_block = ""
    if revision:
        short = revision[:7]
        bib_snap = bib_file.split("\n\n")[-1].strip()
        snapshot_block = (
            f"<h2>Citing this development snapshot (<code>{short}</code>)</h2>"
            f"<p>For reproducibility against the exact <code>main</code> commit shown on this site "
            f"(unreleased post-{href(release_url, f'v{version}')}):</p>"
            f"<pre><code>{escape(bib_snap)}</code></pre>"
        )
    plain = (
        f"{given} {family} ({year}). {title} (Version v{version}) [Computer software]. "
        f"Lean {lean}. {license_id}. {release_url}"
    )
    html = (
        "<h1>Cite</h1>"
        '<p class="intro">Cite the software by tagged release or exact commit. '
        "For an individual theorem, also credit its mathematical source.</p>"
        f"<p>Viewing {release_html} (latest tagged release: "
        f"{href(release_url, f'v{version}')}, {escape(date_released)}). "
        f"GitHub&rsquo;s &ldquo;Cite this repository&rdquo; button reads "
        f"{href('CITATION.cff', 'CITATION.cff')} directly.</p>"
        '<p class="toc">'
        f"{href('citation.bib', 'Download BibTeX (.bib)')} · "
        f"{href('citation.ris', 'Download RIS (.ris)')} · "
        f"{href('citation.json', 'Download CSL-JSON (.json)')} · "
        f"{href('CITATION.cff', 'CITATION.cff')}</p>"
        "<h2>Plain-text citation (latest tagged release)</h2>"
        f'<div class="statement"><p>{escape(plain)}</p></div>'
        f"<h2>BibTeX (latest tagged release, <code>v{escape(version)}</code>)</h2>"
        f"<pre><code>{escape(bib_release.strip())}</code></pre>"
        "<p>If your LaTeX style does not support <code>@software</code> (BibLaTeX), "
        f"{href('citation.bib', 'citation.bib')} also includes an <code>@misc</code> entry.</p>"
        f"{snapshot_block}"
        "<h2>Software metadata</h2>"
        '<div class="matrix"><table><tbody>'
        f'<tr><th scope="row">Title</th><td>{escape(title)}</td></tr>'
        f'<tr><th scope="row">Author</th><td>{author_html}</td></tr>'
        f'<tr><th scope="row">Latest release</th>'
        f"<td>{href(release_url, f'v{version}')} ({escape(date_released)})</td></tr>"
        f'<tr><th scope="row">Lean toolchain</th><td>{escape(lean)}</td></tr>'
        f'<tr><th scope="row">License</th><td>{escape(license_id)}</td></tr>'
        f'<tr><th scope="row">Repository</th><td>{href(github, github)}</td></tr>'
        f"{doi_row}"
        "</tbody></table></div>"
        "<h2>Citing individual theorems &amp; sources</h2>"
        f"<p>Every registered theorem has a permanent <code>ODR-&hellip;</code> identifier with "
        f"its own versioned BibTeX, CSL-JSON, and CFF exports in the "
        f"{href('registry/index.html', 'Theorem registry')}. Always credit the underlying "
        f"mathematical literature listed in {href('sources.html', 'Papers &amp; sources')}.</p>"
    )
    return html, bib_file, ris_file, csl_file


def roadmap_counts(root: Path) -> dict[str, int]:
    """Count roadmap status entries in `docs/RESEARCH_PROGRAM.md`."""
    counts = {"Checked": 0, "Partial": 0, "Open": 0, "Unassessed": 0}
    path = root / "docs/RESEARCH_PROGRAM.md"
    if not path.is_file():
        return counts
    pattern = re.compile(
        r"^\|\s*`?\d+\.\d+`?\s*\|.*\|\s*`?(Checked|Partial|Open|Unassessed)`?\s*\|"
    )
    for line in path.read_text(encoding="utf-8").splitlines():
        if match := pattern.match(line):
            counts[match[1]] += 1
    return counts


def render_people(
    introduction: str,
    people: list[dict[str, str]],
    contributors_intro: str,
    contributors: list[dict[str, str]],
    origin: str = "",
) -> str:
    """Render Maintainer and Contributors as the two primary credit sections."""
    maintainer_cards = []
    other_credits = []
    for person in people:
        role = person["role"]
        card = f"<h3>{escape(person['name'])}</h3><p>{escape(person['contribution'])}</p>"
        if role == "maintainer":
            maintainer_cards.append(f'<div class="topic maintainer">{card}</div>')
        elif role == "research-collaborator":
            other_credits.append(f"<li>{card}</li>")
        else:
            raise ValueError(f"Unknown People page role {role!r} for {person['name']}")
    contributor_cards = []
    for person in contributors:
        name = escape(person["name"])
        if github := person.get("github"):
            if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}", github):
                raise ValueError(f"Invalid GitHub handle for {person['name']}")
            name = href(f"https://github.com/{github}", person["name"])
        contributor_cards.append(f"<li><h3>{name}</h3><p>{escape(person['contribution'])}</p></li>")
    contributor_items = contributor_cards + other_credits
    contributor_list = (
        f'<ul class="areas">{"".join(contributor_items)}</ul>' if contributor_items else ""
    )
    maintainer_section = (
        '<section aria-labelledby="maintainer-heading">'
        '<h2 id="maintainer-heading">Maintainer</h2>'
        f"{''.join(maintainer_cards)}</section>"
        if maintainer_cards
        else ""
    )
    origin_note = f'<p class="origin-note">{escape(origin.strip())}</p>' if origin.strip() else ""
    return f"""
        <h1>People</h1><p class="intro">{escape(" ".join(introduction.split()))}</p>
        <p>The corresponding papers, declarations, and citations record authorship of individual
        mathematical results.
        {href("results.html", "Formalized results")} ·
        {href("sources.html", "Papers and sources")}</p>
        {maintainer_section}
        <section aria-labelledby="contribute">
          <h2 id="contribute">Contributors</h2>
          <p>{escape(contributors_intro.strip())}</p>
          <p>Software contributors are credited here, in the public Git history,
          and in release notes.</p>
          {contributor_list}
          {origin_note}
          <p>{href("contributing.html", "Contribution guide")}</p>
        </section>"""


def build(
    root: Path,
    output: Path,
    *,
    preview: bool,
    current: bool = False,
    knowledge_graph: Path | None = None,
) -> None:
    """Assemble local HTML and verified API links from a single candidate.

    `knowledge_graph` is an export of `lake exe knowledgegraph`; when given, the site gains the
    interactive knowledge graph page (`scripts/knowledge_graph.py`).
    """
    config = tomllib.loads((root / "docs/project.toml").read_text(encoding="utf-8"))
    project = config["project"]
    version, repository = project["version"], project["repository"]
    revision = verified_current(root) if current else None
    if not preview and not current and verify_receipt(root) != (version, repository):
        raise ValueError("Site version and repository must match the reviewed release")
    repo_pattern, version_pattern = r"[\w.-]+/[\w.-]+", r"\d+\.\d+\.\d+"
    if not re.fullmatch(repo_pattern, repository) or not re.fullmatch(version_pattern, version):
        raise ValueError("Expected a GitHub owner/repository and a numeric release version")
    api_build = root / API_OUTPUT
    api_dir = api_build / "doc"
    stamp = json.loads((api_build / "release-build.json").read_text(encoding="utf-8"))
    if current and stamp.get("inputs_sha256") != inputs_fingerprint(root):
        raise ValueError("The API reference differs from the verified mathematical source inputs")
    if (
        not preview
        and not current
        and stamp["receipt_sha256"] != digest((root / RECEIPT).read_bytes())
    ):
        raise ValueError("The API reference was not built from this approved release")
    modules = set(scan_imports(root))
    api = api_declarations(api_dir, modules)
    verify_search_index(api_dir, modules, api)
    bib_text = (root / "docs/references.bib").read_text(encoding="utf-8")
    bib = {entry.key: entry for entry in parse(bib_text)}
    export = load_export(None)
    literature = LiteratureNames.from_toml(
        (root / "docs/literature_names.toml").read_text(encoding="utf-8")
    )
    records = {r.decl: r for r in export.records}
    for record in records.values():
        if record.module not in modules:
            raise ValueError(f"Unexpected module in provenance export: {record.module}")
    papers = related_papers(config.get("papers", {}), bib, api)

    groups: dict[str, str] = config["topic_groups"]
    featured = next(iter(groups))
    topic_sections: dict[str, list[str]] = {group: [] for group in groups}
    cards = []
    for topic in config["topics"]:
        group = topic["group"]
        if group not in groups:
            raise ValueError(f"Unknown topic group {group!r} for {topic['id']}")
        links = []
        for name in topic["declarations"]:
            if name not in api:
                raise ValueError(f"Topic {topic['id']} links to an unknown declaration: {name}")
            target = f"results.html#{anchor(name)}" if name in records else api[name]
            links.append(href(target, literature.results.get(name, name)))
        topic_sections[group].append(
            f'<section class="topic" id="{escape(topic["id"])}"><h3>{escape(topic["title"])}</h3>'
            f"<p>{escape(topic['summary'])}</p>{list_of(links)}</section>"
        )
        if group == featured:
            link = href("mathematics.html#" + anchor(topic["id"]), topic["title"])
            cards.append(f"<li><h3>{link}</h3><p>{escape(topic['summary'])}</p></li>")
    mathematics = "".join(
        f'<section id="{group}"><h2>{title}</h2>{"".join(topic_sections[group])}</section>'
        for group, title in groups.items()
        if topic_sections[group]
    )
    further_topics = " · ".join(
        href(f"mathematics.html#{group}", title)
        for group, title in groups.items()
        if group != featured and topic_sections[group]
    )
    people_page = render_people(
        config["people_page"]["introduction"],
        config["people"],
        config["people_page"]["contributors_intro"],
        config.get("contributors", []),
        config["people_page"].get("origin", ""),
    )
    github = f"https://github.com/{repository}"
    source_revision = revision or ("main" if preview else f"v{version}")
    status = f"v{version} release candidate" if preview else f"v{version}"
    lean = escape(lean_version(root))
    package = escape(package_name(root))
    release = (
        href(f"{github}/tree/{revision}", f"Development snapshot {(revision or '')[:7]}")
        if current
        else escape(status)
        if preview
        else href(f"{github}/releases/tag/v{version}", status)
    )
    cff_text = (root / "CITATION.cff").read_text(encoding="utf-8")
    citation_html, citation_bib, citation_ris, citation_csl = render_citation_page(
        title=project["title"],
        repository=repository,
        version=version,
        license_id=project["license"],
        lean=lean_version(root),
        release_html=release,
        cff_text=cff_text,
        revision=revision,
        doi=project.get("doi"),
    )
    sample_source = (root / "docs/GettingStarted.lean").read_text(encoding="utf-8")
    sample = escape(sample_source.removeprefix(LEAN_HEADER))
    if preview:
        installation = f"""
            <p>Add the path to your private checkout to your Lake configuration and run
            <code>lake update</code>.</p>
            <pre><code>require {package} from "../{package}"</code></pre>"""
    else:
        installation = f"""
            <p>Add this verified version to your Lake configuration.
            Run <code>lake update</code> and
            <code>lake exe cache get</code>.</p>
            <pre><code>require {package} from git
  "{escape(github)}.git" @ "{escape(source_revision)}"</code></pre>"""
    nav = NAV if knowledge_graph is None else (*NAV[:2], GRAPH_NAV, *NAV[2:])
    actions = [
        href("mathematics.html", "Explore the mathematics"),
        *([] if knowledge_graph is None else [href("graph.html", "Knowledge graph")]),
        href("results.html", "Browse results"),
    ]
    maintainers = [escape(p["name"]) for p in config["people"] if p["role"] == "maintainer"]
    byline = (
        f'<p class="byline">Maintained by {" and ".join(maintainers)} · '
        f"{href('people.html', 'People')}</p>"
        if maintainers
        else ""
    )
    colophon = f"{release} · Lean {lean} · {href(github, 'Source on GitHub')}"
    sections = " · ".join(
        href(f"#{group}", title) for group, title in groups.items() if topic_sections[group]
    )
    values = {
        "index.html": (
            "Overview",
            f"""
            <section class="hero"><h1>{escape(project["title"])}</h1>
            <p class="intro">{escape(project["description"])}</p>
            <p>{escape(config["site"]["lead"])}</p>
            <div class="actions">{"".join(actions)}</div>{byline}</section>
            <h2>{escape(groups[featured])}</h2><ul class="areas">{"".join(cards)}</ul>
            <p>Further: {further_topics}</p>""",
        ),
        "mathematics.html": (
            "Mathematics",
            f"""<h1>Mathematics</h1>
            <p class="intro">The library's topics and their central results.</p>
            <p class="toc">{sections} · {href("theory.html", "Theorem chains")}</p>
            {mathematics}""",
        ),
        "results.html": ("Results", render_results(export, api, bib, papers, literature.results)),
        "sources.html": (
            "Papers & sources",
            render_sources(bib, records, config.get("papers", {})),
        ),
        "documentation.html": (
            "Documentation",
            f"""
            <h1>Documentation</h1>
            <p class="intro">Use the library with Lean {lean}.</p>
            <p class="toc">{href("api/index.html", "API reference")} ·
            {href("guides.html", "Guide index")} ·
            {href("theory.html", "Theorem chains and coverage")} ·
            {href("literature.html", "Literature names")} ·
            {href("design.html", "Design")}</p>
            <p class="annotation">Viewing {release}. Latest tagged release:
            {href(f"{github}/releases/tag/v{version}", f"v{version}")}.</p>
            <h2>Install</h2>{installation}
            <h2>Try a proof</h2><pre><code>{sample}</code></pre>
            {MARKDOWN.render(config["site"]["usage"])}""",
        ),
        "citation.html": ("Cite", citation_html),
        "people.html": ("People", people_page),
    }
    guide_links = {
        "CONTRIBUTING.md": "contributing.html",
        "DESIGN.md": "design.html",
        "docs/README.md": "guides.html",
        "docs/FORMALIZATION.md": "theory.html",
        "docs/LITERATURE_NAMES.md": "literature.html",
        "docs/RESULTS_MATRIX.md": "results.html",
        "docs/CITATIONS.md": "sources.html",
    }

    def guide_link(match: re.Match[str], source: str) -> str:
        url = urlsplit(unescape(match[1]))
        if url.scheme or url.netloc or not url.path:
            return match[0]
        path = posixpath.normpath(posixpath.join(posixpath.dirname(source), unquote(url.path)))
        if path == ".." or path.startswith(("../", "/")):
            return match[0]
        if path in guide_links:
            target = guide_links[path]
        elif path.endswith(".lean") and path[:-5].replace("/", ".") in modules:
            target = f"api/{path[:-5]}.html"
        elif (root / path).exists():
            kind = "blob" if (root / path).is_file() else "tree"
            target = f"{github}/{kind}/{source_revision}/{quote(path)}"
        else:
            return match[0]
        suffix = (f"?{url.query}" if url.query else "") + (
            f"#{url.fragment}" if url.fragment else ""
        )
        return f'href="{escape(target + suffix, quote=True)}"'

    for source, title in (
        ("CONTRIBUTING.md", "Contributing"),
        ("DESIGN.md", "Design"),
        ("docs/README.md", "Guide index"),
        ("docs/FORMALIZATION.md", "Theorem chains and coverage"),
        ("docs/LITERATURE_NAMES.md", "Literature names"),
    ):
        rendered = MARKDOWN.render((root / source).read_text(encoding="utf-8"))
        rendered = HTML_LINK.sub(partial(guide_link, source=source), rendered)
        if source == "docs/LITERATURE_NAMES.md":
            rendered = rendered.replace(
                "<table>",
                '<div class="matrix" tabindex="0" role="region" aria-label="Literature names">'
                "<table>",
            ).replace("</table>", "</table></div>")
        values[guide_links[source]] = (title, rendered)

    if output.exists() or output == root or root in output.parents:
        raise ValueError("Choose a fresh site output directory outside the source snapshot")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lig-site-", dir=output.parent) as temp:
        staged = Path(temp) / "site"
        staged.mkdir()
        catalogue, reviews, policy, publications = (
            load_registry(root, name) for name in ("catalogue", "reviews", "policy", "publications")
        )
        validate_registry(root, catalogue, reviews, policy, publications)
        rm = roadmap_counts(root)
        rm_total = sum(rm.values())
        cat_total = len(catalogue["results"])
        snapshot_label = f"main snapshot ({(revision or '')[:7]})" if current else escape(status)
        release_link = href(f"{github}/releases/tag/v{version}", f"v{version}")
        stats_html = (
            '<dl class="stats">'
            f"<div><dt>Roadmap entries</dt><dd><strong>{rm['Checked']} / {rm_total}</strong>"
            " Checked</dd></div>"
            f"<div><dt>Result catalogue</dt><dd><strong>{cat_total:,}</strong>"
            f" {href('registry/index.html', 'registered results')}</dd></div>"
            f"<div><dt>Provenance</dt><dd><strong>{len(records):,}</strong>"
            f" records · {len(modules):,} modules</dd></div>"
            f"<div><dt>Release status</dt><dd><strong>{snapshot_label}</strong>"
            f" · latest tag {release_link}</dd></div>"
            "</dl>"
        )
        values["index.html"] = (
            "Overview",
            f"""
            <section class="hero"><h1>{escape(project["title"])}</h1>
            <p class="intro">{escape(project["description"])}</p>
            <p>{escape(config["site"]["lead"])}</p>
            <div class="actions">{"".join(actions)}</div>
            {stats_html}{byline}</section>
            <h2>{escape(groups[featured])}</h2><ul class="areas">{"".join(cards)}</ul>
            <p>Further: {further_topics} · {href("guides.html", "Guide index")} ·
            {href("registry/index.html", "Theorem registry")}</p>""",
        )
        verification = (
            [] if preview else verify_remote_reviews(root, catalogue, reviews, publications)
        )
        (staged / "registry").mkdir()
        render_catalogue(
            root,
            staged / "registry",
            catalogue,
            reviews,
            policy,
            publications=publications,
            verification=verification,
            statement=MARKDOWN.render,
        )
        results = records.keys() | papers.keys() | {tag.decl for tag in export.classifications}
        dependency_sources = {}
        for package in json.loads((root / "lake-manifest.json").read_text())["packages"]:
            if package["name"].strip("«»") == "fixed-point-theorems":
                dependency_sources["FixedPointTheorems"] = (
                    f"{package['url'].removesuffix('.git')}/blob/{package['rev']}"
                )
        copy_api(
            api_dir,
            staged,
            modules,
            results,
            preview=preview,
            dependency_sources=dependency_sources,
        )
        for name in ("style.css", "results.js", "favicon.svg"):
            shutil.copyfile(root / "site" / name, staged / name)
        stylesheets: dict[str, tuple[str, ...]] = {}
        if knowledge_graph is not None:
            values[GRAPH_NAV[0]] = (
                GRAPH_NAV[1],
                knowledge_graph_section(
                    root, knowledge_graph, staged, revision or stamp.get("source_commit")
                ),
            )
            stylesheets[GRAPH_NAV[0]] = ("graph/graph.css",)
        shutil.copyfile(root / "CITATION.cff", staged / "CITATION.cff")
        (staged / "citation.bib").write_text(citation_bib, encoding="utf-8")
        (staged / "citation.ris").write_text(citation_ris, encoding="utf-8")
        (staged / "citation.json").write_text(citation_csl, encoding="utf-8")
        shell = partial(page, project["title"], project["description"], nav=nav, colophon=colophon)
        for path, (title, body) in values.items():
            content = shell(path, title, body, stylesheets=stylesheets.get(path, ()))
            (staged / path).write_text(content, encoding="utf-8")
        (staged / "registry/registry.css").unlink()
        # The registry renderer writes standalone pages (as archived in research releases);
        # on the site they share the site's header, footer and stylesheet.
        for registry_page in (staged / "registry").rglob("*.html"):
            path = registry_page.relative_to(staged).as_posix()
            match = REGISTRY_PAGE.search(registry_page.read_text(encoding="utf-8"))
            if match is None:
                raise ValueError(f"Unexpected registry page layout: {path}")
            title, head, body = match.groups()
            registry_page.write_text(
                shell(path, unescape(title), body, head=head), encoding="utf-8"
            )
        registry_pages = {
            path.relative_to(staged).as_posix() for path in (staged / "registry").rglob("*.html")
        }
        api_pages = {
            path.relative_to(staged).as_posix() for path in (staged / "api").rglob("*.html")
        }
        verify_project_links(staged, set(values) | registry_pages | api_pages)
        status_file = root / ".lake/build/publication-status.json"
        if status_file.exists():
            shutil.copyfile(status_file, staged / "registry/publication-status.json")
        files = {
            p.relative_to(staged).as_posix(): digest(p.read_bytes())
            for p in staged.rglob("*")
            if p.is_file()
        }
        checks = set(values) | {
            "registry/index.html",
            "registry/catalogue.json",
            "CITATION.cff",
            "citation.bib",
            "citation.ris",
            "citation.json",
        }
        checks.update(name for name in files if name.endswith((".css", ".js")))
        if "graph/data/meta.json" in files:
            checks.add("graph/data/meta.json")
        if "api/index.html" in files:
            checks.add("api/index.html")
        for publication in publications["publications"]:
            prefix = f"registry/{publication['result_id']}/v{publication['version']}."
            checks.update(name for name in files if name.startswith(prefix))
        (staged / "site-manifest.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "source_commit": revision or stamp.get("source_commit"),
                    "files": files,
                    "checks": sorted(checks),
                },
                ensure_ascii=False,
                sort_keys=True,
            ),
            encoding="utf-8",
        )
        staged.rename(output)
    print(f"Built {len(values)} project pages and the API reference at {output}.")


def main(argv: list[str] | None = None) -> int:
    """Build the public site or a clearly marked private review preview."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--private-preview", action="store_true", help="build a local draft for review"
    )
    parser.add_argument("--verified-current", action="store_true")
    parser.add_argument(
        "--knowledge-graph",
        type=Path,
        help="export of `lake exe knowledgegraph` (see scripts/knowledge_graph.py extract)",
    )
    args = parser.parse_args(argv)
    try:
        if args.private_preview and args.verified_current:
            raise ValueError("Choose private preview or verified current mode")
        build(
            ROOT,
            args.output.resolve(),
            preview=args.private_preview,
            current=args.verified_current,
            knowledge_graph=args.knowledge_graph.resolve() if args.knowledge_graph else None,
        )
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"Site: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
