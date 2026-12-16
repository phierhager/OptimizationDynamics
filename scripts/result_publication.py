"""Render independent theorem citations and deterministic, approval-gated Zenodo deposits."""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import uuid
import zipfile
from html import escape
from pathlib import Path
from urllib.parse import quote

from bibtex import parse
from public_snapshot import read_file
from result_registry import (
    Json,
    approved,
    canonical,
    digest,
    git,
    readiness,
    subject,
    write_json,
)


def proof_url(repository: str, rev: Json) -> str:
    """Point to immutable source bytes, including the complete theorem source range."""
    proof = rev["proof"]
    return (
        f"{repository}/blob/{proof['commit']}/{quote(proof['path'])}"
        f"#L{proof['line']}-L{proof['end_line']}"
    )


def identifier(record: Json, rev: Json | None = None) -> str:
    """Return a permanent URN independent of Lean names, site location and DOI availability."""
    base = uuid.UUID(str(record["id"])[4:]).urn
    return base + (f"#v{rev['version']}" if rev else "")


def publication_for(publications: Json, record: Json, rev: Json) -> Json | None:
    """Find only a recorded, reviewed version DOI; never synthesize one."""
    return next(
        (
            p
            for p in publications["publications"]
            if p["result_id"] == record["id"] and p["version"] == rev["version"]
        ),
        None,
    )


def result_url(policy: Json, record: Json, rev: Json, repository: str) -> str:
    """Use a configured catalogue URL or the verified immutable proof URL."""
    base = policy["catalogue_url"]
    return (
        f"{base.rstrip('/')}/{record['id']}/v{rev['version']}.html"
        if base
        else proof_url(repository, rev)
    )


def citation_metadata(
    repository: str, policy: Json, record: Json, rev: Json, publication: Json | None
) -> Json:
    """Build CSL-JSON for a mathematical research object without inventing a paper."""
    metadata: Json = {
        "id": identifier(record, rev),
        "type": "document",
        "title": rev["title"],
        "genre": "Machine-verified mathematical result",
        "author": [
            {
                "given": a["given_names"],
                "family": a["family_names"],
                **({"ORCID": a["orcid"]} if a["orcid"] else {}),
            }
            for a in rev["authors"]
        ],
        "version": str(rev["version"]),
        "URL": result_url(policy, record, rev, repository),
        "note": (
            f"{record['id']}; {rev['classification']}; "
            f"{record['lifecycle']}; "
            f"statement SHA256 {rev['statement_fingerprint']}; "
            f"proof commit {rev['proof']['commit']}"
        ),
    }
    # First public formalization is not a publication date. Issue dates exist only after deposit.
    if publication:
        metadata["DOI"] = publication["doi"]
        metadata["issued"] = {
            "date-parts": [[int(p) for p in publication["published_date"].split("-")]]
        }
    return metadata


def bib_escape(text: str) -> str:
    """Escape arbitrary Unicode text as a balanced BibTeX field value."""
    substitutions = {
        "\\": r"\textbackslash{}",
        "{": r"\{",
        "}": r"\}",
        "%": r"\%",
        "&": r"\&",
        "#": r"\#",
        "_": r"\_",
        "$": r"\$",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(substitutions.get(c, " " if c in "\r\n" else c) for c in text)


def bibtex(metadata: Json, record: Json, rev: Json) -> str:
    """Emit an @misc research-object citation, with no fabricated journal or publication year."""
    fields: dict[str, str] = {
        "title": "{" + bib_escape(metadata["title"]) + "}",
        "author": " and ".join(
            bib_escape(a["family"]) + ", " + bib_escape(a["given"]) for a in metadata["author"]
        ),
        "howpublished": "Machine-verified mathematical result, Optimization Dynamics registry",
        "version": str(rev["version"]),
        "url": bib_escape(metadata["URL"]),
        "note": bib_escape(metadata["note"]),
    }
    if "DOI" in metadata:
        fields["doi"] = metadata["DOI"]
        fields["year"] = str(metadata["issued"]["date-parts"][0][0])
    key = str(record["id"]).replace("-", "") + f"v{rev['version']}"
    return (
        "@misc{" + key + ",\n" + ",\n".join(f"  {k} = {{{v}}}" for k, v in fields.items()) + "\n}\n"
    )


def cff(metadata: Json, rev: Json) -> str:
    """Render CFF using JSON-quoted YAML scalars, without touching software CITATION.cff."""

    def scalar(value: str) -> str:
        return json.dumps(value, ensure_ascii=False)

    lines = [
        "cff-version: 1.2.0",
        'message: "Cite this mathematical result and credit the identified literature."',
        "type: dataset",
        f"title: {scalar(metadata['title'])}",
        f"version: {scalar(metadata['version'])}",
        f"url: {scalar(metadata['URL'])}",
        "authors:",
    ]
    for author in rev["authors"]:
        lines += [
            f"  - family-names: {scalar(author['family_names'])}",
            f"    given-names: {scalar(author['given_names'])}",
        ]
        if author["orcid"]:
            lines.append(f"    orcid: {scalar(author['orcid'])}")
    lines += [
        "identifiers:",
        "  - type: other",
        f"    value: {scalar(metadata['id'])}",
        '    description: "Permanent mathematical result identifier"',
    ]
    if "DOI" in metadata:
        lines += [
            f"doi: {scalar(metadata['DOI'])}",
            "date-released: "
            + "-".join(f"{part:02d}" for part in metadata["issued"]["date-parts"][0]),
        ]
    return "\n".join(lines) + "\n"


def html_page(title: str, body: str, prefix: str = "", metadata: Json | None = None) -> str:
    """Render accessible HTML with local assets and optional scholarly discovery metadata."""
    tags = ""
    if metadata:
        fields = [("citation_title", metadata["title"]), ("citation_public_url", metadata["URL"])]
        fields += [("citation_author", a["given"] + " " + a["family"]) for a in metadata["author"]]
        if "DOI" in metadata:
            fields.append(("citation_doi", metadata["DOI"]))
        tags = "".join(
            f'<meta name="{key}" content="{escape(value, quote=True)}">' for key, value in fields
        )
        linked_data = {
            "@context": "https://schema.org",
            "@type": "CreativeWork",
            "@id": metadata["id"],
            "name": metadata["title"],
            "url": metadata["URL"],
            "version": metadata["version"],
            "author": [
                {
                    "@type": "Person",
                    "givenName": a["given"],
                    "familyName": a["family"],
                    **({"sameAs": a["ORCID"]} if a.get("ORCID") else {}),
                }
                for a in metadata["author"]
            ],
        }
        if "DOI" in metadata:
            linked_data["identifier"] = "https://doi.org/" + metadata["DOI"]
        safe_json = (
            json.dumps(linked_data, ensure_ascii=False)
            .replace("<", "\\u003c")
            .replace("&", "\\u0026")
        )
        tags += '<script type="application/ld+json">' + safe_json + "</script>"
    return (
        '<!doctype html>\n<html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        f"<title>{escape(title)} · Optimization Dynamics results</title>{tags}"
        f'<link rel="stylesheet" href="{prefix}registry.css"></head><body>'
        '<a class="skip" href="#content">Skip to content</a><header>'
        f'<a href="{prefix}index.html">Optimization Dynamics · Result registry</a></header>'
        f'<main id="content">{body}</main></body></html>\n'
    )


def theorem_page(
    repository: str,
    policy: Json,
    record: Json,
    rev: Json,
    reviews: Json,
    *,
    publications: Json,
    bibliography: set[str],
) -> str:
    """Show assumptions, verification boundaries, novelty evidence and versioned citations."""
    is_approved = approved(record, rev, reviews, policy) and not readiness(rev, bibliography)
    status = (
        "Approved research metadata"
        if is_approved
        else "Candidate · novelty and attribution pending"
    )
    if record["lifecycle"] == "withdrawn":
        status = "Withdrawn · " + record["withdrawal_reason"]
    publication = publication_for(publications, record, rev)
    metadata = (
        citation_metadata(repository, policy, record, rev, publication) if is_approved else None
    )
    authors = "".join(
        "<li>"
        + escape(a["given_names"] + " " + a["family_names"])
        + (f' · <a href="{escape(a["orcid"], quote=True)}">ORCID</a>' if a["orcid"] else "")
        + " · "
        + escape(", ".join(a["roles"]))
        + "<p>Evidence: "
        + escape(a["evidence"])
        + "</p></li>"
        for a in rev["authors"]
    )
    assumptions = "".join(f"<li>{escape(text)}</li>" for text in rev["assumptions"])
    literature = "".join(
        f"<li>{escape(item['key'])}, {escape(item['locator'])}: "
        f"{escape(item['relationship'])}. {escape(item['comparison'])}</li>"
        for item in rev["novelty"]["literature"]
    )
    searches = "".join(
        f"<li>{escape(item['date'])} · {escape(item['source'])}: "
        f'<a href="{escape(item["url"], quote=True)}">{escape(item["query"])}</a></li>'
        for item in rev["novelty"]["searches"]
    )
    citations = (
        (
            f'<p><a href="v{rev["version"]}.bib">BibTeX</a> · '
            f'<a href="v{rev["version"]}.csl.json">CSL-JSON</a> · '
            f'<a href="v{rev["version"]}.cff">Citation File Format</a></p>'
        )
        if metadata
        else (
            "<p>Citation exports await reviewed authorship, statement, assumptions and"
            " novelty assessment.</p>"
        )
    )
    if publication:
        citations += (
            f'<p>Version DOI: <a href="https://doi.org/{escape(publication["doi"])}">'
            f"{escape(publication['doi'])}</a></p>"
        )
    versions = " · ".join(
        f'<a href="v{r["version"]}.html">v{r["version"]}</a>' for r in record["revisions"]
    )
    readable_statement = escape(rev["statement"] or "Human-readable statement awaits review.")
    assessment = escape(
        rev["novelty"]["assessment"] or "Unassessed; provenance tags do not establish novelty."
    )
    source = proof_url(repository, rev)
    proof = rev["proof"]
    body = (
        f'<h1>{escape(rev["title"])}</h1><p class="status">{escape(status)}</p>'
        f"<p><code>{record['id']}</code> · v{rev['version']} · {escape(rev['classification'])}</p>"
        f"<p>Permanent identity:"
        f" <code>{escape(identifier(record, rev))}</code></p><p>Versions: {versions}</p>"
        "<h2>Mathematical statement</h2>"
        f'<p class="statement">{readable_statement}</p>'
        "<h2>Assumptions</h2>"
        + (
            f"<ul>{assumptions}</ul>"
            if assumptions
            else "<p>Assumptions await review. The complete formal type is authoritative.</p>"
        )
        + "<h2>Formal statement and proof</h2>"
        f"<pre><code>{escape(rev['formal_statement'])}</code></pre>"
        f'<p><a href="{source}">Immutable Lean proof</a> ·'
        f" <code>{escape(proof['declaration'])}</code></p>"
        f"<p>Kernel-checked at <code>{proof['commit']}</code> using {escape(proof['toolchain'])}. "
        f"Transitive axioms: {escape(', '.join(proof['axioms'])) or 'none'}. "
        "This verifies the formal theorem, subject to the Lean kernel and stated"
        " axioms; human interpretation and novelty require review.</p>"
        f"<p>Statement fingerprint ({rev['fingerprint_algorithm']}):"
        f" <code>{rev['statement_fingerprint']}</code></p>"
        f"<p>First matching declaration in public path history: {record['introduced']['date']}, "
        f'<a href="{repository}/commit/{record["introduced"]["commit"]}">commit</a>. '
        "This is a formalization date, not a claim of mathematical priority.</p>"
        "<h2>Attribution</h2>"
        + (f"<ul>{authors}</ul>" if authors else "<p>Theorem authorship has not been approved.</p>")
        + "<h2>Novelty assessment</h2>"
        f"<p>{assessment}</p>"
        f"<ul>{literature}</ul><h3>Search record</h3><ul>{searches}</ul>"
        f"<p>Limitations: {escape(rev['novelty']['limitations'] or 'Not yet documented.')}</p>"
        f"<p>Source annotation: {escape(json.dumps(rev['provenance'], ensure_ascii=False))}</p>"
        "<h2>Cite this result</h2>"
        + citations
        + f'<p><a href="v{rev["version"]}.json">Complete machine-readable record</a></p>'
        + "<h2>Declaration history</h2><ul>"
        + "".join(f"<li><code>{escape(name)}</code></li>" for name in record["bindings"])
        + "</ul>"
    )
    if record["replacement_id"]:
        body += (
            f'<p>Replacement: <a href="../{record["replacement_id"]}/index.html">'
            f"{record['replacement_id']}</a></p>"
        )
    return html_page(rev["title"], body, "../", metadata)


def render_catalogue(
    root: Path, output: Path, catalogue: Json, reviews: Json, policy: Json, *, publications: Json
) -> None:
    """Write catalogue files into an existing staging directory."""
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    repository = catalogue["repository"]
    cards, search, all_csl, all_bib = [], [], [], []
    for record in catalogue["results"]:
        directory = output / record["id"]
        directory.mkdir()
        for rev in record["revisions"]:
            stem = f"v{rev['version']}"
            (directory / f"{stem}.html").write_text(
                theorem_page(
                    repository,
                    policy,
                    record,
                    rev,
                    reviews,
                    publications=publications,
                    bibliography=bibliography,
                ),
                encoding="utf-8",
            )
            write_json(
                directory / f"{stem}.json",
                {
                    "id": record["id"],
                    "identifier": identifier(record, rev),
                    "introduced": record["introduced"],
                    "revision": rev,
                },
            )
            if approved(record, rev, reviews, policy) and not readiness(rev, bibliography):
                metadata = citation_metadata(
                    repository, policy, record, rev, publication_for(publications, record, rev)
                )
                write_json(directory / f"{stem}.csl.json", metadata)
                citation = bibtex(metadata, record, rev)
                (directory / f"{stem}.bib").write_text(citation, encoding="utf-8")
                (directory / f"{stem}.cff").write_text(cff(metadata, rev), encoding="utf-8")
                all_csl.append(metadata)
                all_bib.append(citation)
        rev = record["revisions"][-1]
        shutil.copyfile(directory / f"v{rev['version']}.html", directory / "index.html")
        status = "approved" if approved(record, rev, reviews, policy) else "candidate"
        if record["lifecycle"] == "withdrawn":
            status = "withdrawn"
        searchable = " ".join(
            [
                record["id"],
                rev["title"],
                rev["statement"],
                *rev["assumptions"],
                *record["bindings"],
                rev["classification"],
                status,
                " ".join(a["given_names"] + " " + a["family_names"] for a in rev["authors"]),
            ]
        )
        cards.append(
            f'<li data-result data-classification="{rev["classification"]}" data-status="{status}">'
            f'<h2><a href="{record["id"]}/index.html">{escape(rev["title"])}</a></h2>'
            f"<p><code>{record['id']}</code> · {escape(rev['classification'])} · {status}</p>"
            f'<p>{escape(rev["statement"])}</p><p class="search-text">{escape(searchable)}</p></li>'
        )
        search.append(
            {
                "id": record["id"],
                "title": rev["title"],
                "text": searchable,
                "classification": rev["classification"],
                "status": status,
                "url": record["id"] + "/index.html",
            }
        )
    options = "".join(
        f'<option value="{kind}">{kind.replace("_", " ")}</option>'
        for kind in (
            "unassessed",
            "new_result",
            "novel_generalization",
            "original_proof",
            "literature_formalization",
        )
    )
    body = (
        "<h1>Mathematical result registry</h1><p>Each identity refers to a"
        " mathematical result independently of a paper, "
        "preprint or current Lean declaration name. Candidates carry no approved"
        " novelty or authorship claim.</p>"
        '<form role="search"><label>Search statements, assumptions, authors or'
        ' IDs<input id="query" type="search"></label>'
        f'<label>Contribution class<select id="classification"><option'
        f' value="">All</option>{options}</select></label>'
        '<label>Review status<select id="status"><option'
        ' value="">All</option><option>candidate</option>'
        "<option>approved</option><option>withdrawn</option></select></label></form>"
        f'<p id="count" role="status">{len(cards)} results</p><p><a'
        f' href="catalogue.json">Registry JSON</a> · '
        '<a href="search.json">Search index</a> · <a href="results.bib">Approved BibTeX</a> · '
        '<a href="results.csl.json">Approved CSL-JSON</a></p><noscript>All results are'
        " listed below. Use browser find command to search.</noscript>"
        f'<ul id="results">{"".join(cards)}</ul><script src="registry.js" defer></script>'
    )
    (output / "index.html").write_text(
        html_page("Mathematical result registry", body), encoding="utf-8"
    )
    for name in ("registry.css", "registry.js"):
        shutil.copyfile(root / "site" / name, output / name)
    for name, value in (
        ("catalogue.json", catalogue),
        ("search.json", search),
        ("results.csl.json", all_csl),
        ("reviews.json", reviews),
        ("publications.json", publications),
    ):
        write_json(output / name, value)
    (output / "results.bib").write_text("\n".join(all_bib), encoding="utf-8")


def build_catalogue(
    root: Path, output: Path, catalogue: Json, reviews: Json, policy: Json, *, publications: Json
) -> None:
    """Atomically create a fresh standalone site outside the reviewed source snapshot."""
    output = output.resolve()
    if output.exists() or output == root or root in output.parents:
        raise ValueError("Choose a fresh output directory outside the source snapshot")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        staged = Path(temp) / "registry"
        staged.mkdir()
        render_catalogue(root, staged, catalogue, reviews, policy, publications=publications)
        staged.rename(output)
    print(f"Built {len(catalogue['results'])} independent result pages at {output}.")


def deterministic_zip(path: Path, files: dict[str, bytes]) -> None:
    """Archive sorted bytes with fixed timestamps and permissions for reviewable hashes."""
    with zipfile.ZipFile(path, "x", compression=zipfile.ZIP_STORED) as archive:
        for name, contents in sorted(files.items()):
            entry = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, contents)


def zenodo_metadata(
    repository: str, policy: Json, record: Json, rev: Json, date: str, *, publication: Json | None
) -> Json:
    """Prepare a per-result research object; IDs and DOI relations stay distinct from software."""
    metadata: Json = {
        "title": rev["title"],
        "upload_type": "publication",
        "publication_type": "other",
        "description": escape(rev["statement"])
        + "<p>"
        + escape(identifier(record, rev))
        + "; metadata SHA256 "
        + subject(record, rev)
        + "</p>",
        "creators": [
            {
                "name": a["family_names"] + ", " + a["given_names"],
                **({"orcid": a["orcid"].rsplit("/", 1)[1]} if a["orcid"] else {}),
            }
            for a in rev["authors"]
        ],
        "publication_date": date,
        "version": str(rev["version"]),
        "access_right": "open",
        "license": policy["license"],
        "keywords": [
            record["id"],
            "Lean 4",
            "machine-verified mathematical result",
            rev["classification"],
        ],
        "related_identifiers": [
            {
                "identifier": proof_url(repository, rev),
                "relation": "isSupplementTo",
                "scheme": "url",
            }
        ],
    }
    if publication:
        metadata["doi"] = publication["doi"]
    return metadata


def prepare_release(
    root: Path,
    output: Path,
    catalogue: Json,
    reviews: Json,
    policy: Json,
    *,
    publications: Json,
    version: str,
    date: str,
    ids: set[str] | None = None,
) -> None:
    """Prepare deterministic per-result deposits and a review manifest; perform no publication."""
    if not re.fullmatch(r"results-v\d+\.\d+\.\d+", version):
        raise ValueError("Use a separate research release version: results-vMAJOR.MINOR.PATCH")
    parsed = dt.date.fromisoformat(date)
    if parsed.isoformat() != date or parsed > dt.datetime.now(dt.UTC).date():
        raise ValueError("Supply the actual, nonfuture release preparation date")
    if git(root, "status", "--porcelain"):
        raise ValueError("Research release preparation requires a clean committed source tree")
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    selected = [
        record
        for record in catalogue["results"]
        if record["lifecycle"] == "active"
        and (
            record["id"] in ids
            if ids is not None
            else approved(record, record["revisions"][-1], reviews, policy)
        )
    ]
    if ids is not None and ids != {record["id"] for record in selected}:
        raise ValueError("The selection contains unknown or withdrawn result IDs")
    if not selected:
        raise ValueError(
            "No approved research results. Complete novelty and attribution review first"
        )
    for record in selected:
        rev = record["revisions"][-1]
        if not approved(record, rev, reviews, policy) or readiness(rev, bibliography):
            raise ValueError(f"{record['id']}: incomplete or unapproved research metadata")
    output = output.resolve()
    if output.exists() or output == root or root in output.parents:
        raise ValueError(
            "Choose a fresh research release output directory outside the source snapshot"
        )
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        staged = Path(temp) / "release"
        staged.mkdir()
        manifest: Json = {
            "schema_version": 1,
            "version": version,
            "prepared_date": date,
            "source_commit": git(root, "rev-parse", "HEAD"),
            "results": [],
        }
        for record in selected:
            rev = record["revisions"][-1]
            pub = publication_for(publications, record, rev)
            if pub:
                raise ValueError(
                    "This revision already has a DOI. Publish a new immutable revision for changes"
                )
            metadata = citation_metadata(catalogue["repository"], policy, record, rev, None)
            zenodo = zenodo_metadata(
                catalogue["repository"], policy, record, rev, date, publication=None
            )
            result_reviews = [
                r
                for r in reviews["reviews"]
                if r["result_id"] == record["id"] and r["version"] == rev["version"]
            ]
            # Include the source closure as a pinned Git source archive, not just the theorem file.
            source_archive = subprocess_archive(root, rev["proof"]["commit"])
            files = {
                "result.json": canonical(
                    {"id": record["id"], "introduced": record["introduced"], "revision": rev}
                ),
                "citation.csl.json": canonical(metadata),
                "citation.bib": bibtex(metadata, record, rev).encode(),
                "CITATION.cff": cff(metadata, rev).encode(),
                ".zenodo.json": canonical(zenodo),
                "reviews.json": canonical(result_reviews),
                "source.tar": source_archive,
                "LICENSE": read_file(root, "LICENSE"),
                "VERIFY.txt": (
                    "Source commit: "
                    + rev["proof"]["commit"]
                    + "\nToolchain: "
                    + rev["proof"]["toolchain"]
                    + "\nUnpack source.tar; lake exe cache get; "
                    "lake build --wfail +OptimizationDynamics.All; lake exe audit\n"
                    + "Statement fingerprint: "
                    + rev["statement_fingerprint"]
                    + "\n"
                ).encode(),
            }
            filename = f"{record['id']}-v{rev['version']}.zip"
            deterministic_zip(staged / filename, files)
            checksum = hashlib.sha256((staged / filename).read_bytes()).hexdigest()
            write_json(staged / f"{record['id']}-zenodo.json", zenodo)
            manifest["results"].append(
                {
                    "id": record["id"],
                    "version": rev["version"],
                    "archive": filename,
                    "archive_sha256": checksum,
                    "metadata_sha256": subject(record, rev),
                    "doi": None,
                }
            )
        write_json(staged / "manifest.json", manifest)
        write_json(
            staged / "publication-approval.json",
            {
                "manifest_sha256": digest(manifest),
                "decision": "pending",
                "approver": None,
                "evidence": None,
            },
        )
        (staged / "README.txt").write_text(
            "Prepared research deposits; not published.\nReview the exact archives and manifest.\n"
            "Obtain explicit DOI publication approval in the protected"
            " research-publication environment.\n"
            "Upload one deposit per result on Zenodo, reserve its DOI, inspect all"
            " metadata, then approve publication.\n"
            "Record only confirmed version and concept DOIs in"
            " registry/publications.json with separate review evidence.\n",
            encoding="utf-8",
        )
        staged.rename(output)
    print(
        f"Prepared {len(selected)} reviewed result deposits at {output}; DOI"
        f" publication is pending."
    )


def subprocess_archive(root: Path, commit: str) -> bytes:
    """Include a complete, deterministic Git source tree for independent verification."""
    return subprocess.check_output(["git", "archive", "--format=tar", commit], cwd=root)
