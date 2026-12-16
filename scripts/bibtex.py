"""A small, strict BibTeX parser and canonical formatter for ``docs/references.bib``.

The bibliography of this repository is kept in a canonical form so that diffs stay readable and
so that every entry carries what a reader needs to find the source:

* the file consists of entries only (no ``@comment``/``@string``/``%`` lines);
* entries are sorted by key, keys have the form ``<firstauthor><year>[<suffix>]`` in lowercase
  (e.g. ``korpelevich1976``, ``diakonikolas2021a``, ``diakonikolas2021aa``);
* entry types are capitalized (``@Article``), field names lowercase, values in braces, fields in
  a fixed order (see ``FIELD_ORDER``), whitespace inside values collapsed to single spaces;
* every entry has the fields required for its type and at least one of ``doi``, ``eprint`` or
  ``url``.

Only the subset of BibTeX needed for this is supported; anything else is a parse error.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

KEY_PATTERN = r"[a-z][a-z0-9]*\d{4}[a-z]*"
"""Lowercase first-author name, year, and optional disambiguating letters, including aa, ab, etc."""

KEY_RE = re.compile(rf"^{KEY_PATTERN}$")
"""Canonical citation keys matched as complete strings."""

ENTRY_TYPES: dict[str, str] = {
    "article": "Article",
    "book": "Book",
    "incollection": "InCollection",
    "inproceedings": "InProceedings",
    "misc": "Misc",
    "phdthesis": "PhDThesis",
    "techreport": "TechReport",
    "unpublished": "Unpublished",
}
"""Supported entry types, mapping the lowercase name to its canonical spelling."""

REQUIRED_FIELDS: dict[str, list[tuple[str, ...]]] = {
    "article": [("author",), ("title",), ("journal",), ("year",)],
    "book": [("author", "editor"), ("title",), ("publisher",), ("year",)],
    "incollection": [("author",), ("title",), ("booktitle",), ("year",)],
    "inproceedings": [("author",), ("title",), ("booktitle",), ("year",)],
    "misc": [("author",), ("title",), ("year",)],
    "phdthesis": [("author",), ("title",), ("school",), ("year",)],
    "techreport": [("author",), ("title",), ("institution",), ("year",)],
    "unpublished": [("author",), ("title",), ("year",)],
}
"""Required fields per entry type; each tuple lists alternatives of which one must be present."""

LINK_FIELDS = ("doi", "eprint", "url")
"""Every entry must have at least one of these, so that a reader can find the source."""

FIELD_ORDER = [
    "author",
    "editor",
    "title",
    "booktitle",
    "journal",
    "series",
    "volume",
    "number",
    "pages",
    "publisher",
    "address",
    "school",
    "institution",
    "edition",
    "year",
    "month",
    "note",
    "doi",
    "eprint",
    "archiveprefix",
    "primaryclass",
    "url",
]
"""Canonical field order; unknown fields follow in alphabetical order."""


class BibError(ValueError):
    """A parse error or a violation of the canonical-form rules."""


@dataclass
class Entry:
    """A single bibliography entry."""

    type: str
    """Lowercase entry type, e.g. ``"article"``."""
    key: str
    """Citation key."""
    fields: dict[str, str] = field(default_factory=dict)
    """Field values (lowercase names), without the enclosing braces."""

    def link(self, locator: str = "") -> str | None:
        """Use the arXiv version named by the locator when available, otherwise prefer the DOI."""
        eprint = self.fields.get("eprint")
        arxiv = eprint and self.fields.get("archiveprefix", "arXiv").lower() == "arxiv"
        version = re.search(r"\barXiv\s+(v[1-9]\d*)\b", locator, re.IGNORECASE)
        if arxiv and eprint and version:
            identifier = re.sub(r"v\d+$", "", eprint)
            return f"https://arxiv.org/abs/{identifier}{version[1].lower()}"
        if doi := self.fields.get("doi"):
            return f"https://doi.org/{doi}"
        if arxiv:
            return f"https://arxiv.org/abs/{eprint}"
        return self.fields.get("url")

    def short_author(self) -> str:
        """Return the first author's (or editor's) last name, with ``et al.`` for 3+ authors."""
        names = self.fields.get("author") or self.fields.get("editor") or "Anonymous"
        authors = [a.strip() for a in re.split(r"\s+and\s+", names) if a.strip()]
        first = authors[0] if authors else "Anonymous"
        last = first.split(",")[0] if "," in first else first.split()[-1]
        last = last.replace("{", "").replace("}", "").strip()
        if len(authors) > 2:
            return f"{last} et al."
        if len(authors) == 2:
            second = authors[1]
            last2 = second.split(",")[0] if "," in second else second.split()[-1]
            return f"{last} and {last2.replace('{', '').replace('}', '').strip()}"
        return last

    def title(self) -> str:
        """Return the title with protective braces removed."""
        return self.fields.get("title", "").replace("{", "").replace("}", "")


def _collapse(value: str) -> str:
    return " ".join(value.split())


def _skip_ws(text: str, i: int) -> int:
    while i < len(text) and text[i].isspace():
        i += 1
    return i


def _line_of(text: str, i: int) -> int:
    return text.count("\n", 0, i) + 1


def _read_braced(text: str, i: int) -> tuple[str, int]:
    """Read a brace-balanced group starting at ``text[i] == '{'``; return contents and end."""
    assert text[i] == "{"
    depth = 0
    start = i + 1
    while i < len(text):
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return text[start:i], i + 1
        i += 1
    raise BibError(f"line {_line_of(text, start)}: unbalanced braces")


def _read_value(text: str, i: int) -> tuple[str, int]:
    if i >= len(text):
        raise BibError("unexpected end of file while reading a field value")
    c = text[i]
    if c == "{":
        return _read_braced(text, i)
    if c == '"':
        j = i + 1
        depth = 0
        while j < len(text):
            if text[j] == "{":
                depth += 1
            elif text[j] == "}":
                depth -= 1
            elif text[j] == '"' and depth == 0:
                return text[i + 1 : j], j + 1
            j += 1
        raise BibError(f"line {_line_of(text, i)}: unterminated string")
    m = re.compile(r"[A-Za-z0-9_\-]+").match(text, i)
    if not m:
        raise BibError(f"line {_line_of(text, i)}: expected a field value")
    return m.group(0), m.end()


def parse(text: str) -> list[Entry]:
    """Parse a bibliography consisting of entries only."""
    entries: list[Entry] = []
    i = _skip_ws(text, 0)
    while i < len(text):
        if text[i] != "@":
            raise BibError(f"line {_line_of(text, i)}: expected '@' to start an entry")
        m = re.compile(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,").match(text, i)
        if not m:
            raise BibError(f"line {_line_of(text, i)}: malformed entry header")
        etype = m.group(1).lower()
        key = m.group(2)
        if etype not in ENTRY_TYPES:
            raise BibError(f"line {_line_of(text, i)}: unsupported entry type @{m.group(1)}")
        entry = Entry(etype, key)
        i = _skip_ws(text, m.end())
        while True:
            if i < len(text) and text[i] == "}":
                i += 1
                break
            fm = re.compile(r"([A-Za-z][A-Za-z0-9_\-]*)\s*=\s*").match(text, i)
            if not fm:
                raise BibError(f"line {_line_of(text, i)}: expected a field in entry {key}")
            name = fm.group(1).lower()
            value, i = _read_value(text, fm.end())
            if name in entry.fields:
                raise BibError(f"entry {key}: duplicate field {name}")
            entry.fields[name] = _collapse(value)
            i = _skip_ws(text, i)
            if i < len(text) and text[i] == ",":
                i = _skip_ws(text, i + 1)
            elif i < len(text) and text[i] == "}":
                continue
            else:
                raise BibError(f"line {_line_of(text, i)}: expected ',' or '}}' in entry {key}")
        entries.append(entry)
        i = _skip_ws(text, i)
    return entries


def _field_rank(name: str) -> tuple[int, str]:
    return (FIELD_ORDER.index(name), "") if name in FIELD_ORDER else (len(FIELD_ORDER), name)


def format_entry(entry: Entry) -> str:
    """Canonical text of a single entry."""
    names = sorted(entry.fields, key=_field_rank)
    width = max((len(n) for n in names), default=0)
    lines = [f"@{ENTRY_TYPES[entry.type]}{{{entry.key},"]
    lines += [f"  {n.ljust(width)} = {{{entry.fields[n]}}}," for n in names]
    lines.append("}")
    return "\n".join(lines)


def format_bib(entries: list[Entry]) -> str:
    """Canonical text of a bibliography: entries sorted by key, separated by blank lines."""
    return "\n\n".join(format_entry(e) for e in sorted(entries, key=lambda e: e.key)) + "\n"


def validate(entries: list[Entry]) -> list[str]:
    """Return the list of rule violations (empty if the bibliography is valid)."""
    errors: list[str] = []
    seen: set[str] = set()
    for e in entries:
        if e.key in seen:
            errors.append(f"duplicate key {e.key}")
        seen.add(e.key)
        if not KEY_RE.match(e.key):
            errors.append(
                f"key {e.key}: keys must be <firstauthor><year>[<letters>] in lowercase, "
                "e.g. korpelevich1976"
            )
        for alternatives in REQUIRED_FIELDS[e.type]:
            if not any(a in e.fields for a in alternatives):
                errors.append(
                    f"entry {e.key} (@{e.type}): missing field {' or '.join(alternatives)}"
                )
        if not any(f in e.fields for f in LINK_FIELDS):
            errors.append(f"entry {e.key}: needs at least one of {', '.join(LINK_FIELDS)}")
        if "year" in e.fields and not re.fullmatch(r"\d{4}", e.fields["year"]):
            errors.append(f"entry {e.key}: year must be four digits")
        if "doi" in e.fields and e.fields["doi"].lower().startswith(("http", "doi:")):
            errors.append(f"entry {e.key}: doi must be the bare DOI (10.xxxx/...), not a URL")
    return errors
