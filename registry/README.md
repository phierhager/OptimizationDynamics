# Registry data

See [the result registry guide](../docs/RESULT_REGISTRY.md) for identity, classification, review,
release and DOI policies. These files are authoritative inputs, not generated publication claims.

| File | Purpose |
|---|---|
| `catalogue.json` | Committed permanent identities, candidate human metadata and immutable verified revisions |
| `reviews.json` | Append-only publication/attribution approvals and optional human/independent novelty opinions |
| `publication-intents.json` | Actual private Zenodo drafts, reserved DOIs and exact archives awaiting separate publication consent |
| `publications.json` | Confirmed per-result version/concept DOIs and archive hashes; initially empty |
| `policy.json` | Independent reviewer allowlists, optional established catalogue URL and actual license |
| `schemas/*.schema.json` | JSON Schema 2020-12 contracts; the CLI validates the subset used here without dependencies |

Run `python scripts/result_registry.py sync` after committing theorem changes. Keep IDs and old
proof snapshots. Do not copy software authorship into theorem records, approve a candidate based
on `@[original]`, use a placeholder ORCID/DOI, or invent publication dates. Pending fields are
explicitly empty or `null` until their evidence is available.
