# Independent mathematical result registry

A machine-verified mathematical contribution can be cited without a paper or preprint.
`registry/catalogue.json` assigns each registered theorem a permanent `ODR-…` identifier.
The searchable catalogue gives it its own page, immutable statement revisions, proof links,
verification evidence, and, after review, citation exports. Software citations in `CITATION.cff`
remain separate.

The initial registry covers all 349 public provenance-bearing theorems in the v0.2.0 corpus,
including the two declarations tagged `@[original]`. All start **unassessed**, with no assumed
mathematical authorship, approved novelty claim, publication date, or DOI. Existing docstrings
are candidate statements. Their human-readable hypotheses need review against the complete
formal types. The maintainer's software citation ORCID is not assigned to theorem authors.

## Identities and revisions

- A result ID identifies the mathematical contribution. Its UUID-based URN does not depend on a
  Lean name, module, website, paper, or DOI. An ID is allocated once and committed; never reuse it.
- `bindings` retains every former Lean name. `current_declaration` resolves the current proof.
  Renaming a theorem keeps its result ID, revision, review subject and immutable proof link when
  its structural statement is unchanged. Deprecated aliases can coexist without acquiring new IDs.
- Revisions are numbered consecutively. Each stores the full pretty-printed quantified Lean type,
  a statement fingerprint, exact proof commit and source hash, source range, toolchain and transitive
  axiom list. Historical proof links always use a full commit SHA.
- Statement changes append revisions. An approved statement, authorship, or novelty assessment
  cannot be rewritten: use `revise`, then review the new revision. For an unrelated mathematical
  result, allocate a new ID rather than repurposing an old one.
- Retain withdrawn identities and pages, state the reason, and optionally link a replacement ID.
  DOI records and review history are append-only. A concept DOI identifies a result's version family;
  its version DOI identifies one exact revision. Neither is the software DOI or a collection DOI.

`introduced` records the earliest matching theorem declaration token found in the **public defining
path's Git history**, with an immutable commit and UTC committer date. This is explicitly scoped
formalization evidence. It does not assert an earlier manuscript's date, a global first discovery,
or mathematical priority. Reviewers must check the token and history, especially after migrations.

The `lean-expr-v1` fingerprint hashes canonical JSON containing the pinned toolchain and the
elaborated expression tree. It ignores binder names, renames universe parameters by index, removes
expression metadata, and retains constants, implicitness, levels and de Bruijn indices. It is a
syntactic change detector, not a proof of semantic equivalence or novelty. Renaming a referenced
constant or upgrading Lean can require a new verified revision while preserving the result ID.
The source archive supplies definitions hidden behind named predicates and structures.

## Contribution classes

| Classification | Required assessment |
|---|---|
| `new_result` | A new mathematical statement; explain the contribution and the closest known results and scope of the search. |
| `novel_generalization` | Identify the prior theorem and locator; compare hypotheses and conclusions, and explain precisely what is extended. |
| `original_proof` | Identify the known statement, credit its mathematical authors, and explain what is new in the proof. This makes no claim that the statement is new. |
| `literature_formalization` | Identify the source and exact locator, explain any translation differences, and credit formalization separately. |
| `unassessed` | A discovered candidate. No approved novelty, authorship or independent citation export. |

Provenance tags supply discovery and literature hints, not these classifications. In particular,
`@[original]`, `@[cite … (relation := generalizes)]`, a new Lean declaration, or a successful kernel
check alone establishes none of the novelty claims above.

For every reviewed revision, provide a human-readable mathematical statement and explicit
assumptions, with all domains, parameter ranges, regularity and quantifiers. Expand opaque
conditions or link their definitions. For an unconditional theorem, say explicitly that no
additional assumptions are needed. List mathematical authors, proof authors and formalizers by
role, with attribution/consent evidence. Supply an ORCID only when verified; use `null` when unknown.
Git authors, funding, project maintenance and AI implementation do not by themselves establish
mathematical authorship.

Record the novelty assessment, bibliography keys, precise locators, relationships, and mathematical
comparisons. Record dated searches, sources, exact queries and URLs, and explain limitations,
including inaccessible sources or unsearched areas. A documented search is not an exhaustive
novelty proof; the qualified reviewer is accountable for the resulting claim. A conventional paper
is never required as the output of this process.

## Local workflow

Use the pinned Lean toolchain and the development dependencies. Commit mathematical sources
first so extraction can cite immutable bytes. The tooling never edits mathematical files.

```sh
python scripts/result_registry.py sync
python scripts/result_registry.py validate --verify
python scripts/result_registry.py build --output ../result-catalogue-preview
```

`sync` builds `OptimizationDynamics.All`, runs the existing axiom audit, and reads actual compiled
provenance and theorem types with `lake exe results`. It discovers all public theorem declarations
carrying provenance, including future results, without manually maintaining a theorem list. It
rejects dirty mathematical sources and dependencies, failed Lean builds and forbidden axioms.
Commit the allocated identities with the theorem change. `validate --verify` detects uncovered
candidates, declaration disappearance, type drift, forged display types and axiom evidence.
The ordinary local quality gate includes fresh registry verification and Lean fingerprint tests.

Edit the candidate's metadata in `registry/catalogue.json`. Complete statements, hypotheses,
authorship and literature evidence remain human tasks. Then validate and obtain the exact review
subject hash:

```sh
python scripts/result_registry.py review-digest --id "$RESULT_ID"
python scripts/result_registry.py validate --base origin/main
```

For refactoring and corrections:

```sh
python scripts/result_registry.py bind --id "$RESULT_ID" --declaration New.FullyQualified.name
python scripts/result_registry.py sync --revise
python scripts/result_registry.py revise --id "$RESULT_ID"
```

`bind` requires the existing structural statement. `bind --revise` explicitly appends a revision
when a refactor changes that representation. `sync --revise` appends changed statement revisions;
`revise` also permits an authorship or editorial correction with the same statement. Both copy the
previous human metadata for editing and require new approval. Old revisions remain untouched.

The catalogue works without a server or external scripts, has search and contribution/status
filters, and exposes `search.json` for other clients. Each result has an ID page, immutable
`vN.html` pages and full `vN.json` records. Reviewed revisions additionally have `.bib`, `.csl.json`
and `.cff` exports, HTML scholarly citation tags, and Schema.org `CreativeWork` metadata. They are
research objects, not invented journal articles. The generated index includes all revisions in its
citation downloads. Without a recorded DOI there is no DOI or publication year in a citation;
the first formalization date is not substituted for publication.

Set `registry/policy.json:catalogue_url` only after a stable catalogue location is configured.
Until then citations use the known immutable proof URL and permanent URN. The academic site embeds
the catalogue under `registry/`; the existing reviewed/tagged Pages release process publishes it.
Its existing source disclosure receipt must be renewed through the ordinary release review when
these files are merged. No current release receipt is fabricated or silently refreshed.

## Approval workflow

`registry/policy.json` lists permitted reviewers by scope. `registry/reviews.json` is an append-only
ledger. **Novelty** and **attribution** approvals are distinct and bind the result ID, introduction
evidence and complete revision metadata through a SHA-256 subject. Editing these fields invalidates
the approvals; changing only a name binding does not. Rejections block approval for that subject.
Prefer an independent reviewer with the relevant mathematical expertise; obtain collaborator and
rights-holder consent before making the claim public.

A reviewer must submit an actual GitHub approving review on the metadata commit, with an explicit
line for each scope they approve:

```text
Result-Registry-Review: novelty <ODR-ID> v1 sha256:<subject-hash>
Result-Registry-Review: attribution <ODR-ID> v1 sha256:<subject-hash>
```

After that review, append ledger entries containing the ID, revision, scope, decision, reviewer
login, actual submission date, subject hash, reviewed commit, and exact
`https://github.com/phierhager/OptimizationDynamics/pull/N#pullrequestreview-N` URL. The follow-up
ledger commit does not change the subject. CI authenticates the reviewer, explicit scope marker,
review state, date, commit and metadata hash through GitHub. An issue, a prose claim of approval or
an unrelated approval cannot substitute. A dismissed effective approval fails validation. Preserve
its history and record rejection or a new revision as appropriate.

```sh
GITHUB_TOKEN=… python scripts/result_registry.py validate --check-remote-reviews --base origin/main
```

Local rendering checks the recorded ledger; CI and research release preparation authenticate it.
A DOI additionally requires a separate `doi_publication` review of the complete publication ledger
record, using the same marker format and the SHA-256 of that record. Confirmation against the
public Zenodo API prevents using a DOI belonging to different theorem metadata.

Repository administrators must enable the controls; committing workflow files cannot enable them:

1. Protect `main` with PR review, Code Owner review, dismissal of stale approvals, resolved
   conversations, and required Lean, Python and result-registry checks. Disallow force pushes.
2. Protect the registry schemas, policy, tooling and workflows through `.github/CODEOWNERS`.
   Add qualified reviewers explicitly; avoid changing unrelated mathematical branches or agents.
3. Create the `research-publication` environment with required human reviewers, prevent self-review,
   and disable administrator bypass. Restrict deployment branches to `main`.
4. Keep Zenodo/GitHub auto-publication disabled for research-result tags. No workflow here sends a
   Zenodo publish request or exposes a DOI token. Protected-environment clearance is followed by
   an explicit human deposit, review of the reserved DOI and final publish action.

The research workflow checks the environment's required-reviewer configuration and fails closed
if it is missing. Its clearance receipt links the exact manifest to the GitHub approval audit;
it never substitutes the workflow dispatcher's name for the actual approver.

## Research releases and DOI recording

Research release versions are separate from software versions: `results-vMAJOR.MINOR.PATCH`.
Only active results with complete, approved novelty and attribution metadata are eligible.
Preparation requires a clean committed source tree, fresh Lean verification and authenticated
review evidence. The checked-in initial corpus intentionally has no eligible research deposits.

```sh
python scripts/result_registry.py prepare-release \
  --release-version results-v1.0.0 --release-date YYYY-MM-DD \
  --ids "$RESULT_ID" --output ../research-release-review
```

Use the actual preparation date, not the example placeholder. Alternatively dispatch
**Prepare reviewed mathematical research release** on `main`. It first uploads reviewable artifacts,
then waits for the protected environment's publication reviewers. Preparation and clearance do not
publish anything or assign a DOI.

Each theorem ZIP contains the exact result metadata, BibTeX, CSL, CFF, a complete Git source archive
at its proof commit, the license, verification instructions, matching review evidence and valid
Zenodo deposit metadata (`.zenodo.json`). ZIP entries, order, timestamps and permissions are fixed.
The release manifest records source commit, per-result metadata and archive hashes, and absent DOIs
as `null`. Review the manifest and archives before environment approval. The pending publication
approval file is never silently converted into an approval.

After human clearance, upload each ZIP as its own Zenodo research object using the adjacent
`*-zenodo.json` metadata. The deposit type is publication/other, not an assertion of a journal
article. Inspect the authors, ORCIDs, title, version, license and reserved DOI. Approve Zenodo's final
publication only after this review. A collection deposit is optional and cannot supply an
individual theorem's version DOI.

Once Zenodo confirms publication, append `registry/publications.json` with the exact result ID,
revision, actual version DOI, optional distinct concept DOI, record URL, publication date, approved
metadata subject hash and deposited ZIP hash. Obtain the separate `doi_publication` review of that
record. CI checks the public Zenodo record's DOI, title, result ID, revision and metadata subject.
Citations then include only these confirmed values. New versions use Zenodo's versioning of the
same result concept; a different mathematical result must not inherit that concept DOI.

## CI and trust boundaries

**Citable result registry** automatically extracts candidates, checks immutable history against the
PR base, authenticates approval evidence, builds the catalogue, and uploads a searchable site and a
patch for newly discovered IDs. It requires the mapping to be committed so that refactors cannot
silently allocate replacement identities. Authors can apply the candidate patch without changing
any mathematical proof. Statement drift needs an explicit revision; it is not automatically approved.
The ordinary Lean/Python CI continues to check the mathematical corpus independently.

A successful build and axiom audit establish a Lean proof under `propext`, `Classical.choice` and
`Quot.sound` and the trusted Lean kernel/toolchain. They do not establish that the human wording
matches the intended theorem or that the theorem is new. The repository's kernel replay checks
remain complementary. Fingerprints and approval hashes detect changes, not dishonest reviewers;
branch protection and qualified human review supply the organizational boundary. Long-term
resolvability also depends on retaining Git objects, catalogue hosting and deposited archives.
