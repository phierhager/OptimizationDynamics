import pytest

from bibtex import BibError, Entry, format_bib, parse, validate

GOOD = """@Article{korpelevich1976,
  author  = {G. M. Korpelevich},
  title   = {The extragradient method for finding saddle points and other problems},
  journal = {Matecon},
  volume  = {12},
  pages   = {747--756},
  year    = {1976},
  url     = {https://example.org/korpelevich},
}
"""


def test_roundtrip_canonical() -> None:
    entries = parse(GOOD)
    assert format_bib(entries) == GOOD
    assert validate(entries) == []


def test_many_same_year_sources_keep_canonical_keys() -> None:
    entries = parse(
        "\n".join(
            GOOD.replace("korpelevich1976", key)
            for key in ("korpelevich1976z", "korpelevich1976aa", "korpelevich1976ab")
        )
    )
    assert validate(entries) == []
    assert parse(format_bib(entries)) == sorted(entries, key=lambda e: e.key)


@pytest.mark.parametrize("key", ["Korpelevich1976aa", "korpelevich76aa", "korpelevich1976aa2"])
def test_disambiguating_letters_do_not_allow_malformed_keys(key: str) -> None:
    entries = parse(GOOD.replace("korpelevich1976", key))
    assert any("keys must be" in error for error in validate(entries))


def test_link_matches_the_preprint_version_named_in_a_theorem_locator() -> None:
    entry = Entry("article", "juditsky2011", {"doi": "10.1287/10-ssy011", "eprint": "0809.0815v3"})
    assert entry.link() == "https://doi.org/10.1287/10-ssy011"
    assert entry.link("Theorem 2 (arXiv v2)") == "https://arxiv.org/abs/0809.0815v2"


def test_parse_normalizes_and_orders() -> None:
    messy = """@article{ b2000 , Title = "A {Nested} title" ,
        AUTHOR={Doe, Jane and Roe, Rick},journal={J},year=2000, doi = {10.1/x}}
    @misc{a1999, author={Smith, A.}, title={T}, year={1999}, eprint={1234.5678}}"""
    entries = parse(messy)
    out = format_bib(entries)
    assert out.index("@Misc{a1999,") < out.index("@Article{b2000,")
    b = next(e for e in entries if e.key == "b2000")
    assert b.fields["title"] == "A {Nested} title"
    assert b.fields["year"] == "2000"
    assert b.short_author() == "Doe and Roe"
    assert b.link() == "https://doi.org/10.1/x"
    a = next(e for e in entries if e.key == "a1999")
    assert a.link() == "https://arxiv.org/abs/1234.5678"
    assert parse(out) == sorted(entries, key=lambda e: e.key)


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("@Article{x2000, title = {unbal", "unbalanced"),
        ("@Foo{x2000, title={t}}", "unsupported entry type"),
        ("garbage", "expected '@'"),
        ("@Misc{x2000, title={a}, title={b}}", "duplicate field"),
    ],
)
def test_parse_errors(text: str, message: str) -> None:
    with pytest.raises(BibError, match=message):
        parse(text)


def test_validate_rules() -> None:
    bad = [
        Entry("article", "Korpelevich76", {"author": "K", "title": "T", "year": "76"}),
        Entry(
            "misc",
            "smith2001",
            {"author": "S", "title": "T", "year": "2001", "doi": "https://doi.org/1"},
        ),
        Entry("misc", "smith2001", {"author": "S", "title": "T", "year": "2001", "url": "u"}),
    ]
    errors = "\n".join(validate(bad))
    assert "keys must be" in errors
    assert "missing field journal" in errors
    assert "needs at least one of doi, eprint, url" in errors
    assert "year must be four digits" in errors
    assert "bare DOI" in errors
    assert "duplicate key smith2001" in errors


def test_short_author_variants() -> None:
    assert Entry("misc", "a2000", {"author": "Ann Lee"}).short_author() == "Lee"
    many = Entry("misc", "a2000", {"author": "A B and C D and E F"})
    assert many.short_author() == "B et al."
    assert Entry("book", "a2000", {"editor": "{van} Neumann, J."}).short_author() == "van Neumann"
