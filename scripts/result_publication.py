"""Render independent theorem citations and deterministic, approval-gated Zenodo deposits."""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import platform
import re
import shutil
import subprocess
import tempfile
import uuid
import zipfile
import zlib
from collections.abc import Callable
from html import escape
from pathlib import Path
from urllib.parse import quote

from bibtex import Entry, parse
from public_snapshot import read_file
from result_registry import (
    Json,
    assurance,
    canonical,
    digest,
    git,
    load_source_evidence,
    readiness,
    subject,
    validate_source_evidence,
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
    repository: str,
    policy: Json,
    record: Json,
    rev: Json,
    publication: Json | None,
    *,
    review_status: str = "automated_assessment",
) -> Json:
    """Build CSL-JSON for a mathematical research object without inventing a paper."""
    metadata: Json = {
        "id": identifier(record, rev),
        "type": "document",
        "title": rev["title"],
        "genre": "machine-verified mathematical result",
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
            f"novelty review: {review_status}; "
            f"novelty confidence: {rev['novelty'].get('confidence', 'unassessed')}; "
            f"statement SHA256 {rev['statement_fingerprint']}; "
            f"semantic SHA256 {rev.get('semantic_fingerprint', 'legacy-unpinned')}; "
            f"proof commit {rev['proof']['commit']}"
        ),
    }
    # First public formalization is not a publication date. Issue dates exist only after deposit.
    if publication:
        metadata["DOI"] = publication["doi"]
        metadata["URL"] = publication["record_url"]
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

    message = (
        "Cite this " + metadata["genre"] + "; credit the identified literature. " + metadata["note"]
    )
    lines = [
        "cff-version: 1.2.0",
        f"message: {scalar(message)}",
        "type: dataset",
        f"title: {scalar(metadata['title'])}",
        f"version: {scalar(metadata['version'])}",
        f"url: {scalar(metadata['URL'])}",
        f"abstract: {scalar(rev['statement'] + ' Assumptions: ' + '; '.join(rev['assumptions']))}",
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


def source_evidence_note(repository: str, entries: list[Json]) -> str:
    """Disclose audited code locators separately from immutable scholarly metadata."""
    if not entries:
        return ""
    notes = []
    for entry in entries:
        old, audited, proof = (
            entry["original_introduction"],
            entry["audited_introduction"],
            entry["proof"],
        )
        code_url = f"{repository}/blob/{audited['commit']}/{quote(audited['path'])}"
        notes.append(
            f"<p>Automated code-source audit on {escape(entry['audited_on'])}, method "
            f"<code>{escape(entry['method'])}</code>. Retained historical token: "
            f"<code>{escape(old['declaration_token'])}</code>; audited code token: "
            f"<code>{escape(audited['declaration_token'])}</code>.</p>"
            f"<p>First matching code token: {escape(audited['date'])}, "
            f'<a href="{code_url}">{escape(audited["path"])}</a>. '
            f'History is limited to <a href="{repository}/commit/{entry["history_commit"]}">'
            f"<code>{entry['history_commit']}</code></a> and its ancestors.</p>"
            f'<p>Bound to <a href="{proof_url(repository, {"proof": proof})}">'
            f"immutable proof v{entry['proof_revision']}</a>, source SHA-256 "
            f"<code>{proof['source_sha256']}</code>. The original introduction record, "
            "proof revisions and citation metadata are retained.</p>"
        )
    return (
        "<h2>Audited declaration locator</h2>"
        + "".join(notes)
        + '<p><a href="source-evidence.json">Machine-readable source evidence</a>. '
        "This lexical code audit is not mathematical priority, attribution approval "
        "or a human novelty review.</p>"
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
    verification: Json | None = None,
    statement: Callable[[str], str] | None = None,
    source_evidence: list[Json] | None = None,
) -> str:
    """Show assumptions, verification boundaries, novelty evidence and versioned citations.

    `statement` renders the human-readable statement as HTML blocks (for example from its
    Markdown); by default it is shown verbatim, as in the archived research release.
    """
    is_citable = not readiness(rev, bibliography)
    review_status = assurance(record, rev, reviews, policy)
    status = {
        "author_attested": "Machine-verified · author's novelty opinion recorded",
        "independently_reviewed": "Machine-verified · independent novelty review recorded",
        "contested": "Machine-verified · novelty claim contested; see review evidence",
    }.get(review_status, "Machine-verified · automated novelty assessment; no human novelty review")
    if record["lifecycle"] == "withdrawn":
        status = "Withdrawn · " + record["withdrawal_reason"]
    publication = publication_for(publications, record, rev)
    metadata = (
        citation_metadata(repository, policy, record, rev, publication, review_status=review_status)
        if is_citable
        else None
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
            "<p>Citation metadata is incomplete: "
            + escape(", ".join(readiness(rev, bibliography)))
            + ". Novelty assessment does not gate citation.</p>"
        )
    )
    if publication:
        citations += (
            f'<p>Version DOI: <a href="https://doi.org/{escape(publication["doi"])}">'
            f"{escape(publication['doi'])}</a></p>"
        )
        if (
            verification
            and verification.get("status") == "published-archive-verified"
            and verification.get("archive_sha256") == publication["archive_sha256"]
            and verification.get("metadata_sha256") == subject(record, rev)
        ):
            citations += (
                "<p>Deposited archive bytes independently verified against SHA-256 "
                f"<code>{publication['archive_sha256']}</code> on "
                f"{escape(verification['checked_at'])}.</p>"
            )
        else:
            citations += "<p>Archive-byte verification has not been performed in this build.</p>"
    versions = " · ".join(
        f'<a href="v{r["version"]}.html">v{r["version"]}</a>' for r in record["revisions"]
    )
    readable = rev["statement"] or "Human-readable statement awaits review."
    readable_statement = (
        f'<p class="statement">{escape(readable)}</p>'
        if statement is None
        else f'<div class="statement">{statement(readable)}</div>'
    )
    introduction_label = (
        "Retained historical introduction locator"
        if source_evidence
        else "First matching declaration in public path history"
    )
    assessment = escape(
        rev["novelty"]["assessment"] or "Unassessed; provenance tags do not establish novelty."
    )
    source = proof_url(repository, rev)
    proof = rev["proof"]
    evidence = "".join(
        f"<li>{escape(r['scope'])} · {escape(r.get('authority', 'independent_review'))} · "
        f"{escape(r['decision'])} by {escape(r['reviewer'])} on {escape(r['date'])}: "
        f'<a href="{escape(r["evidence"], quote=True)}">authenticated evidence</a>'
        + (" (current metadata subject)" if r["subject_sha256"] == subject(record, rev) else "")
        + f"<p>{escape(r.get('attestation', 'Scoped independent GitHub review.'))}</p></li>"
        for r in reviews["reviews"]
        if r["result_id"] == record["id"] and r["version"] == rev["version"]
    )
    semantics = (
        f"<p>Statement semantics ({escape(rev['semantic_algorithm'])}): "
        f"<code>{rev['semantic_fingerprint']}</code>. Includes "
        f"{len(rev['semantic_dependencies'])} reachable project declarations and "
        f"{len(rev['dependency_pins'])} immutable upstream source pins. "
        "Definition bodies and inductive reduction rules are included; theorem proof "
        "terms are excluded by proof irrelevance.</p>"
        if rev.get("semantic_fingerprint")
        else "<p>Legacy revision: underlying definition semantics were not fingerprinted.</p>"
    )
    body = (
        f'<h1>{escape(rev["title"])}</h1><p class="status">{escape(status)}</p>'
        f"<p><code>{record['id']}</code> · v{rev['version']} · {escape(rev['classification'])}</p>"
        f"<p>Permanent identity:"
        f" <code>{escape(identifier(record, rev))}</code></p><p>Versions: {versions}</p>"
        "<h2>Mathematical statement</h2>"
        f"{readable_statement}"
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
        " axioms. Machine verification establishes no originality claim.</p>"
        f"<p>Statement fingerprint ({rev['fingerprint_algorithm']}):"
        f" <code>{rev['statement_fingerprint']}</code></p>"
        + semantics
        + f"<p>{introduction_label}: {record['introduced']['date']}, "
        f'<a href="{repository}/commit/{record["introduced"]["commit"]}">commit</a>. '
        "This is a formalization date, not a claim of mathematical priority.</p>"
        + source_evidence_note(repository, source_evidence or [])
        + "<h2>Attribution</h2>"
        + (f"<ul>{authors}</ul>" if authors else "<p>Theorem authorship has not been approved.</p>")
        + (
            "<p>External publication observed without a registry approval at import.</p>"
            if publication
            and publication.get("authorization_status") == "external_publication_observed"
            else ""
        )
        + "<h2>Novelty assessment</h2>"
        "<p>Confidence: <strong>"
        f"{escape(rev['novelty'].get('confidence', 'unassessed'))}</strong>. "
        f"Assessment method: {escape(rev['novelty'].get('assessment_method', 'legacy metadata'))}. "
        "Confidence reflects comparative evidence independently of assessor type. "
        "Automated assessments may have high confidence. "
        "This confidence is an assessment, not a proof of novelty. "
        "Citation and archival publication do not require a novelty certification.</p>"
        "<p>Potential contribution: "
        f"{escape(rev['novelty'].get('potential_contribution', 'Not assessed.'))}</p>"
        f"<p>{assessment}</p>"
        f"<ul>{literature}</ul><h3>Search record</h3><ul>{searches}</ul>"
        f"<p>Limitations: {escape(rev['novelty']['limitations'] or 'Not yet documented.')}</p>"
        f"<p>Source annotation: {escape(json.dumps(rev['provenance'], ensure_ascii=False))}</p>"
        "<h2>Publication approval and optional review</h2>"
        + (
            f"<ul>{evidence}</ul>"
            if evidence
            else "<p>No human publication approval or optional review is recorded.</p>"
        )
        + "<h2>Cite this result</h2>"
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
    root: Path,
    output: Path,
    catalogue: Json,
    reviews: Json,
    policy: Json,
    *,
    publications: Json,
    verification: list[Json] | None = None,
    statement: Callable[[str], str] | None = None,
) -> None:
    """Write catalogue files into an existing staging directory.

    `statement` optionally renders statements as HTML blocks (see `theorem_page`).
    """
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    repository = catalogue["repository"]
    source_ledger = load_source_evidence(root)
    validate_source_evidence(root, catalogue, source_ledger)
    cards, search, all_csl, all_bib = [], [], [], []
    for record in catalogue["results"]:
        directory = output / record["id"]
        directory.mkdir()
        addenda = [
            entry for entry in source_ledger["addenda"] if entry["result_id"] == record["id"]
        ]
        if addenda:
            write_json(
                directory / "source-evidence.json", {"schema_version": 1, "addenda": addenda}
            )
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
                    source_evidence=addenda,
                    verification=next(
                        (
                            v
                            for v in verification or []
                            if v["result_id"] == record["id"] and v["version"] == rev["version"]
                        ),
                        None,
                    ),
                    statement=statement,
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
                    "verification_status": rev["proof"]["status"],
                    "citation_eligibility": {
                        "eligible": not readiness(rev, bibliography),
                        "missing": readiness(rev, bibliography),
                    },
                    "novelty_review": assurance(record, rev, reviews, policy),
                    "novelty_confidence": rev["novelty"].get("confidence", "unassessed"),
                    "publication": publication_for(publications, record, rev),
                },
            )
            if not readiness(rev, bibliography):
                metadata = citation_metadata(
                    repository,
                    policy,
                    record,
                    rev,
                    publication_for(publications, record, rev),
                    review_status=assurance(record, rev, reviews, policy),
                )
                write_json(directory / f"{stem}.csl.json", metadata)
                citation = bibtex(metadata, record, rev)
                (directory / f"{stem}.bib").write_text(citation, encoding="utf-8")
                (directory / f"{stem}.cff").write_text(cff(metadata, rev), encoding="utf-8")
                all_csl.append(metadata)
                all_bib.append(citation)
        rev = record["revisions"][-1]
        publication = publication_for(publications, record, rev)
        shutil.copyfile(directory / f"v{rev['version']}.html", directory / "index.html")
        status = assurance(record, rev, reviews, policy)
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
                rev["novelty"].get("confidence", "unassessed"),
                publication["doi"] if publication else "",
                (publication["concept_doi"] or "") if publication else "",
                " ".join(a["given_names"] + " " + a["family_names"] for a in rev["authors"]),
            ]
        )
        cards.append(
            f'<li data-result data-classification="{rev["classification"]}" data-status="{status}" '
            f'data-confidence="{rev["novelty"].get("confidence", "unassessed")}" '
            f'data-citation="{"ready" if not readiness(rev, bibliography) else "incomplete"}">'
            f'<h2><a href="{record["id"]}/index.html">{escape(rev["title"])}</a></h2>'
            f"<p><code>{record['id']}</code> · {escape(rev['classification'])} · {status}</p>"
            f"<p>Novelty confidence: {escape(rev['novelty'].get('confidence', 'unassessed'))}; "
            "citation metadata: "
            f"{'ready' if not readiness(rev, bibliography) else 'incomplete'}.</p>"
            + (
                f'<p>Archive DOI: <a href="https://doi.org/{escape(publication["doi"])}">'
                f"{escape(publication['doi'])}</a></p>"
                if publication
                else ""
            )
            + (
                f"<p>{escape(rev['statement'])}</p>"
                if statement is None
                else f'<div class="summary">{statement(rev["statement"])}</div>'
            )
            + f'<p class="search-text">{escape(searchable)}</p></li>'
        )
        search.append(
            {
                "id": record["id"],
                "title": rev["title"],
                "text": searchable,
                "classification": rev["classification"],
                "status": status,
                "citation_eligible": not readiness(rev, bibliography),
                "novelty_confidence": rev["novelty"].get("confidence", "unassessed"),
                "doi": publication["doi"] if publication else None,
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
        "preprint or current Lean declaration name. Machine verification, citation readiness"
        " and novelty confidence are separate. Archival DOIs do not certify originality.</p>"
        '<form role="search"><label>Search statements, assumptions, authors or'
        ' IDs<input id="query" type="search"></label>'
        f'<label>Contribution class<select id="classification"><option'
        f' value="">All</option>{options}</select></label>'
        '<label>Review status<select id="status"><option'
        ' value="">All</option><option value="automated_assessment">'
        "automated assessment only</option>"
        '<option value="author_attested">human author assessment</option>'
        '<option value="independently_reviewed">independent novelty review</option>'
        '<option value="contested">novelty contested</option>'
        "<option>withdrawn</option></select></label>"
        '<label>Novelty confidence<select id="confidence"><option value="">All</option>'
        + "".join(
            f'<option value="{c}">{c.replace("_", " ")}</option>'
            for c in ("unassessed", "not_claimed", "low", "moderate", "high")
        )
        + '</select></label><label>Citation metadata<select id="citation">'
        '<option value="">All</option>'
        '<option value="ready">ready</option><option value="incomplete">incomplete</option>'
        "</select></label></form>"
        f'<p id="count" role="status">{len(cards)} results</p><p><a'
        f' href="catalogue.json">Registry JSON</a> · '
        '<a href="source-evidence.json">Source-evidence addenda</a> · '
        '<a href="search.json">Search index</a> · <a href="results.bib">BibTeX</a> · '
        '<a href="results.csl.json">CSL-JSON</a></p><noscript>All results are'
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
        ("source-evidence.json", source_ledger),
        ("search.json", search),
        ("results.csl.json", all_csl),
        ("reviews.json", reviews),
        ("publications.json", publications),
        ("deposit-verification.json", verification or []),
    ):
        write_json(output / name, value)
    (output / "results.bib").write_text("\n".join(all_bib), encoding="utf-8")


def build_catalogue(
    root: Path,
    output: Path,
    catalogue: Json,
    reviews: Json,
    policy: Json,
    *,
    publications: Json,
    verification: list[Json] | None = None,
) -> None:
    """Atomically create a fresh standalone site outside the reviewed source snapshot."""
    output = output.resolve()
    if output.exists() or output == root or root in output.parents:
        raise ValueError("Choose a fresh output directory outside the source snapshot")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        staged = Path(temp) / "registry"
        staged.mkdir()
        render_catalogue(
            root,
            staged,
            catalogue,
            reviews,
            policy,
            publications=publications,
            verification=verification,
        )
        staged.rename(output)
    print(f"Built {len(catalogue['results'])} independent result pages at {output}.")


def deterministic_zip(path: Path, files: dict[str, bytes]) -> None:
    """Archive sorted bytes with fixed timestamps and permissions for reviewable hashes."""
    with zipfile.ZipFile(path, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, contents in sorted(files.items()):
            entry = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, contents, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)


def zenodo_metadata(
    repository: str,
    policy: Json,
    record: Json,
    rev: Json,
    date: str,
    *,
    publication: Json | None,
    review_status: str = "automated_assessment",
    bibliography: dict[str, Entry] | None = None,
    prior_doi: str | None = None,
) -> Json:
    """Prepare a per-result research object; IDs and DOI relations stay distinct from software."""
    metadata: Json = {
        "title": rev["title"],
        "upload_type": "publication",
        "publication_type": "other",
        "description": "<p>"
        + escape(rev["statement"])
        + "</p><h2>Assumptions</h2><ol>"
        + "".join("<li>" + escape(a) + "</li>" for a in rev["assumptions"])
        + "</ol><h2>Contribution and literature assessment</h2><p>"
        + escape(
            "Proposed classification: "
            + rev["classification"]
            + ". Confidence: "
            + rev["novelty"].get("confidence", "unassessed")
            + ". "
            + rev["novelty"]["assessment"]
        )
        + "</p><ul>"
        + "".join(
            "<li>"
            + escape(item["key"] + ", " + item["locator"] + ": " + item["comparison"])
            + "</li>"
            for item in rev["novelty"]["literature"]
        )
        + "</ul><p>Limitations: "
        + escape(rev["novelty"]["limitations"])
        + "</p>"
        + "<p>"
        + escape(identifier(record, rev))
        + "; metadata SHA256 "
        + subject(record, rev)
        + "; assurance: "
        + review_status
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
    if prior_doi:
        metadata["related_identifiers"].append(
            {"identifier": prior_doi, "relation": "isNewVersionOf", "scheme": "doi"}
        )
    if bibliography:
        references = []
        for citation in rev["novelty"]["literature"]:
            entry = bibliography[citation["key"]]
            references.append(
                entry.fields["author"]
                + ". "
                + entry.fields["title"]
                + ". "
                + entry.fields["year"]
                + ". "
                + (entry.link(citation["locator"]) or "")
                + ". "
                + citation["locator"]
            )
        if references:
            metadata["references"] = references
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
    entries = {entry.key: entry for entry in parse(read_file(root, "docs/references.bib").decode())}
    bibliography = set(entries)
    selected = [
        record
        for record in catalogue["results"]
        if record["lifecycle"] == "active"
        and (
            record["id"] in ids
            if ids is not None
            else not readiness(record["revisions"][-1], bibliography)
            and publication_for(publications, record, record["revisions"][-1]) is None
        )
    ]
    if ids is not None and ids != {record["id"] for record in selected}:
        raise ValueError("The selection contains unknown or withdrawn result IDs")
    if not selected:
        raise ValueError(
            "No citation-ready results. Complete verified statement and attribution metadata first"
        )
    for record in selected:
        rev = record["revisions"][-1]
        if readiness(rev, bibliography):
            raise ValueError(f"{record['id']}: incomplete citation metadata")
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
            "archive_format": "zip-deflate-v1",
            "archive_writer": {
                "python": platform.python_version(),
                "zlib": zlib.ZLIB_RUNTIME_VERSION,
            },
            "results": [],
        }
        for record in selected:
            rev = record["revisions"][-1]
            pub = publication_for(publications, record, rev)
            if pub:
                raise ValueError(
                    "This revision already has a DOI. Publish a new immutable revision for changes"
                )
            metadata = citation_metadata(
                catalogue["repository"],
                policy,
                record,
                rev,
                None,
                review_status=assurance(record, rev, reviews, policy),
            )
            zenodo = zenodo_metadata(
                catalogue["repository"],
                policy,
                record,
                rev,
                date,
                publication=None,
                review_status=assurance(record, rev, reviews, policy),
                bibliography=entries,
                prior_doi=next(
                    (
                        p["doi"]
                        for p in sorted(
                            publications["publications"],
                            key=lambda item: item["version"],
                            reverse=True,
                        )
                        if p["result_id"] == record["id"]
                    ),
                    None,
                ),
            )
            result_reviews = [
                r
                for r in reviews["reviews"]
                if r["result_id"] == record["id"] and r["version"] == rev["version"]
            ]
            # Include the source closure as a pinned Git source archive, not just the theorem file.
            source_archive = subprocess_archive(root, rev["proof"]["commit"])
            files = {
                "archive-build.json": canonical(
                    {
                        key: manifest[key]
                        for key in (
                            "schema_version",
                            "version",
                            "prepared_date",
                            "source_commit",
                            "archive_format",
                            "archive_writer",
                        )
                    }
                ),
                "result.json": canonical(
                    {"id": record["id"], "introduced": record["introduced"], "revision": rev}
                ),
                "citation.csl.json": canonical(metadata),
                "citation.bib": bibtex(metadata, record, rev).encode(),
                "CITATION.cff": cff(metadata, rev).encode(),
                ".zenodo.json": canonical(zenodo),
                "reviews.json": canonical(result_reviews),
                "references.bib": read_file(root, "docs/references.bib"),
                "registry-policy.json": canonical(policy),
                "RegistryResults.lean": read_file(root, "scripts/Results.lean"),
                "verify-result.py": read_file(root, "scripts/verify_result_archive.py"),
                "source.tar": source_archive,
                "LICENSE": read_file(root, "LICENSE"),
                "VERIFY.txt": (
                    "Source commit: "
                    + rev["proof"]["commit"]
                    + "\nToolchain: "
                    + rev["proof"]["toolchain"]
                    + "\nIn the unpacked deposit, unpack source.tar, then run:\n"
                    "lake exe cache get\nlake build --wfail +OptimizationDynamics.All audit\n"
                    "lake exe audit\nlake env lean --run RegistryResults.lean > extraction.json\n"
                    "python3 verify-result.py extraction.json\n"
                    + "Statement fingerprint: "
                    + rev["statement_fingerprint"]
                    + "\nSemantic fingerprint: "
                    + rev["semantic_fingerprint"]
                    + "\n"
                ).encode(),
            }
            files["checksums.sha256"] = "".join(
                hashlib.sha256(contents).hexdigest() + "  " + name + "\n"
                for name, contents in sorted(files.items())
            ).encode()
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
            "Stage a private draft with scripts/zenodo_results.py stage; inspect its actual"
            " reserved DOI, metadata and archive hash.\n"
            "Approve the exact archival publication and attribution in one authenticated"
            " checksum-bound publication-intent comment before scripts/zenodo_results.py publish.\n"
            "The publication pipeline synchronizes confirmed DOIs, citation metadata "
            "and the public catalogue.\n",
            encoding="utf-8",
        )
        staged.rename(output)
    print(
        f"Prepared {len(selected)} machine-verified theorem archives at {output}; DOI"
        f" publication is pending."
    )


def subprocess_archive(root: Path, commit: str) -> bytes:
    """Archive immutable Lean sources and build pins, excluding administrative documents."""
    paths = git(root, "ls-tree", "-r", "--name-only", commit).splitlines()
    selected = [
        path
        for path in paths
        if path.endswith(".lean")
        or path in {"lean-toolchain", "lake-manifest.json", "LICENSE", "CITATION.cff"}
    ]
    return subprocess.check_output(
        ["git", "archive", "--format=tar", commit, "--", *selected], cwd=root
    )
