# Independent mathematical result registry

Every machine-verified theorem can have a permanent identity and an archival citation without a
paper, preprint or personal certification of mathematical novelty. Three questions are separate:

| Axis | Evidence | What it establishes |
|---|---|---|
| Mathematical verification | Compiled Lean type/proof, axiom audit, immutable source and semantic fingerprints | The formal theorem holds under its stated assumptions and trusted kernel/toolchain. |
| Citation eligibility | Verified revision plus a readable statement, precise hypotheses and attributable authors/roles | The research object can be identified and cited. No novelty opinion is required. |
| Novelty assessment | Literature comparisons, potential contributions, limitations and optional human review | A disclosed, revisable judgment about originality. A DOI does not certify that judgment. |

Software citation in `CITATION.cff` remains separate. Only public theorem declarations are
counted: definitions and interfaces in the provenance index are not verified theorems.

## Permanent identity and immutable meaning

`registry/catalogue.json` assigns committed UUID-based `ODR-…` IDs and URNs independently of Lean
names, files, hosting, papers and DOIs. `bindings` retains former names; `current_declaration`
resolves the current proof. Renames and moves retain the identity and old citation links. Never
reuse an ID or silently replace it during a refactor. Withdraw a result with a reason and retain
its pages, revisions and optional replacement link.

Each consecutively numbered revision contains the full quantified type, proof commit/path/range,
source SHA-256, toolchain and transitive axiom list. Historical proof links use full Git SHAs. Keep
those objects reachable when merging; a merge preserves the cited formalization history, while
a squash must not strand it. Citation-ready metadata and approved archive intents are immutable;
corrections append a revision rather than rewriting the cited record.

`introduced` records the earliest matching declaration token in the public defining path's Git
history, with UTC committer date. This is scoped formalization evidence, not mathematical priority
or a manuscript's first-publication date.

`lean-expr-v1` hashes the elaborated type and pinned toolchain. Binder names/metadata are ignored;
constants, implicitness, universes and de Bruijn indices remain visible. `lean-semantic-v1` also
hashes reachable project definition/opaque bodies, inductive constructors and recursor reduction
rules. Theorem proof terms are excluded by proof irrelevance; theorem types remain visible.
Project membership uses defining modules, covering private/unnamespaced definitions. Clean upstream
Git URLs/commits pin imported semantics. Thus an unchanged predicate name/type cannot conceal a
changed mathematical definition. Source, definition, toolchain or upstream-pin changes require a
new verified revision. Pure renaming of a referenced constant can conservatively do so as well.

Hashes use UTF-8 canonical JSON: sorted object keys, no insignificant whitespace, literal Unicode
and SHA-256. Dependency/pin lists are sorted. These are change detectors, not equivalence or novelty
proofs. Legacy revisions without semantic evidence remain accessible; current citation eligibility
requires the stronger pinning.

## Automatic preparation and confidence

`sync` discovers future provenance-bearing public theorems from the compiled environment, builds
the library, runs the axiom audit, extracts parameter/hypothesis binders and conclusions, and
prepares readable metadata from those binders and existing mathematical docstrings. It also prepares
source comparisons, potential contributions and explicit uncertainty. Authorship is never inferred
from a Git author, software maintainer, citation tag or `@[original]`; an ORCID is verified or `null`.

The automatic baseline labels repository provenance as a research lead. It does **not** pretend to
have searched external literature or compared an unread source. Detailed assessments can add actual
dated searches, full-text comparisons, exact locators and checked examples. Generated wording is
labeled automated, with the full formal type and definition semantics authoritative. No human
interpretation review is implied. A semantic revision resets stale automated wording/novelty leads.

The five contribution classes remain `new_result`, `novel_generalization`, `original_proof`,
`literature_formalization` and `unassessed`. Unreviewed classes are proposed assessments. An original
proof of a known statement is distinct from a new theorem; formalization credit is distinct from
mathematical authorship. `unassessed` is compatible with citation and archival publication.

| Novelty confidence | Meaning |
|---|---|
| `unassessed` | Insufficient comparison to form a judgment. |
| `not_claimed` | The record makes no mathematical originality claim, for example a literature formalization. |
| `low` | A close antecedent, routine adaptation or substantial uncertainty limits the possible contribution. |
| `moderate` | A specific possible advance is supported by comparisons, with material uncertainty remaining. |
| `high` | Strong documented comparative evidence supports originality within the stated search scope. |

Confidence is evidence-based and independent of assessor type. Automated or AI-assisted searches
may support high confidence when their coverage and comparisons justify it; human or expert
assessment does not automatically imply higher confidence. Confidence is not a probability, proof
or peer-review status. The provenance baseline never
promotes a tag into positive novelty confidence. Each assessment records its method, potential
contribution and limitations. Optional exact-subject human author opinions and configured
non-author GitHub reviews are separately disclosed; contested opinions are visible. Automated,
human and independent assessments must never be conflated. None is a citation/publication gate.

## Normal workflow: prepare, inspect, approve once

Commit mathematical sources and pinned dependencies first. The tooling never changes mathematical
modules. Extraction rejects failed builds, forbidden axioms, dirty sources/Lake configuration and
dirty or mismatched dependency checkouts.

```sh
python scripts/result_registry.py sync
python scripts/result_registry.py validate --verify --base origin/main
python scripts/result_registry.py build --output ../result-catalogue-preview
python scripts/result_registry.py review-digest --id "$RESULT_ID"
```

Complete attributable author names/roles and verified ORCIDs. Human or automated improvements to
the generated statement/comparisons are welcome; personal novelty attestation is unnecessary.
A citation needs complete metadata and machine evidence, even when confidence is low or unassessed.
Missing author information is not replaced with guessed identities. The author/maintainer approves
archival publication and attribution together at the final concrete step.

```sh
python scripts/result_registry.py prepare-release \
  --release-version results-v1.0.0 --release-date YYYY-MM-DD \
  --ids "$RESULT_ID" --output ../research-release-review
python scripts/zenodo_results.py stage --id "$RESULT_ID" --release ../research-release-review
```

Use the actual preparation date, a clean committed source tree and securely configured
`ZENODO_ACCESS_TOKEN`. The deterministic per-theorem ZIP contains result metadata, BibTeX/CSL/CFF,
complete Lean source closure and build pins, license, bibliography, structured review evidence, checksums,
Zenodo metadata and verification instructions. Administrative documents and discussions are excluded
from newly prepared source archives. `RegistryResults.lean` and standalone
`verify-result.py` reproduce both fingerprints, source hashes and axiom evidence from fresh Lean
output. No publication date or DOI is invented in prepared citations.

Newly prepared archives use fixed timestamps/permissions and DEFLATE compression to keep source uploads small.
The Python/zlib versions and builder commit are recorded in the manifest and `archive-build.json`;
byte reproducibility requires that recorded writer. Per-file checksums and the outer archive hash
bind the exact released bytes independently of later compression-library changes.

Staging verifies the archive, creates a **private** Zenodo draft, obtains an **actual server-reserved
DOI**, uploads the ZIP and downloads its actual bytes to compare SHA-256. A staging receipt permits
recovery without duplicate drafts. `registry/publication-intents.json` records that real draft,
DOI, archive/metadata hashes and source/preparation references. Commit the intent and inspect the
readable metadata and archive. A reserved DOI is not published and is not placed in citations.

Only one human approval is required: **publish this exact archive with this attribution and disclosed
uncertainty**. It does not assert mathematical novelty. The approving account must be a credited author or configured publication maintainer and must
be authorized to use the archival account. It posts an explicit GitHub comment containing:

```text
Result-Registry-Publication-Approval: doi_publication <ODR-ID> v2 sha256:<intent-hash>
```

The **Publish and reconcile scholarly records** workflow handles this comment automatically. It
fetches the actual comment from GitHub, checks the human account and configured or credited
publication authority, and binds approval to the committed intent. Only the structured marker,
account, date, immutable commit and evidence URL enter `reviews.json`; discussion stays outside
scholarly records. The marker approves archival publication **and** attribution, not originality.
No manual ledger edit, second approval or novelty certification is needed.

The client authenticates that public human evidence, rechecks unchanged draft metadata and downloads/
hashes the private archive immediately before the irreversible publish request. It records only
actual public DOI/concept DOI/URL/date values in `registry/publications.json`. It then independently
downloads and SHA-256 checks the **public** archive as well as verifying record metadata. A full
verification badge requires a fresh matching report. Builds without that check explicitly say so.
An observed publication is retained if subsequent network verification fails; rerunning resumes it.
New revisions use Zenodo's `newversion` endpoint and replace only the inherited copy in the new
private draft, preserving earlier published files and that account's concept DOI. A revision
published by a different account receives its own concept DOI and an explicit `isNewVersionOf`
relation to the preceding version; the permanent result ID continues across accounts. No earlier
owner's credential is requested or reused.

The archive cannot contain its own final checksum-bound publication approval without a circular
hash. That final consent is retained in the append-only GitHub evidence/registry ledger. The workflow commits observed ledgers, generates citations and deploys the catalogue automatically. DOI records, intents and reviews
are append-only. A different mathematical contribution must not inherit another result's concept DOI.

## Optional review and refactoring

Optional author opinions use `authority: author_attestation` and explicit `Result-Registry-Attestation`
lines for novelty/attribution. Independent reviewers must be configured for the scope, be non-authors,
and submit actual approving GitHub PR reviews with `Result-Registry-Review` lines. CI checks the
actual account, scope/hash marker, text/state, date, commit and exact metadata. Authors cannot be
represented as independent reviewers. These opinions add evidence; they do not enable citation.
Legacy review records remain readable. A solo researcher never needs to approve their own PR.

```sh
python scripts/result_registry.py bind --id "$RESULT_ID" --declaration New.FullyQualified.name
python scripts/result_registry.py sync --revise
python scripts/result_registry.py revise --id "$RESULT_ID"
python scripts/result_registry.py validate --check-remote-reviews
```

`bind` requires unchanged type/semantics; `bind --revise` appends a changed revision. `sync --revise`
handles statement/definition drift. `revise` permits editorial, confidence or attribution corrections
without changing the result's identity. Previously cited pages and citations remain unchanged.

## CI and public discovery

**Citable result registry** extracts current theorems, protects history against the PR base,
authenticates recorded human evidence, checks public deposited bytes and uploads a searchable
catalogue and candidate patch. Newly assigned IDs must be committed. The ordinary quality gate
checks mathematical developments independently, including fingerprints and scope examples.

**Prepare theorem archives** supports manual preparation and private staging on the default branch.
Each researcher supplies their own personal credential profile. For hosted operation, create a
GitHub environment named `zenodo-<GitHub login>` with an **environment secret**
`ZENODO_PERSONAL_TOKEN` and an **environment variable** `ZENODO_PROFILE_LOGIN` equal to that login.
Do not configure a repository-wide Zenodo publishing secret. The manual staging workflow selects
its authenticated actor's environment; an approval selects the environment of the person bound
to the staged intent. Draft ownership is read from Zenodo and pinned as `zenodo_owner_id`.
The secret is used only by trusted default-branch publication code. A mismatched or absent profile
fails before credential use; one researcher's approval never selects another person's credential.
Repository administrators who can change trusted workflows remain part of the credential trust
boundary. For local operation, set `ZENODO_ACCESS_TOKEN` securely and `ZENODO_PUBLISHER` to the
publisher's GitHub login; an optional `ZENODO_ACCOUNT_ID` additionally pins a known account ID.

Staging commits its exact intent before approval. Lost staging receipts are recovered from the authenticated owned
deposit inventory using the permanent identity and metadata hash; ambiguous matches fail closed.
Keep automatic Zenodo GitHub integration disabled for separate theorem deposits.

**Publish and reconcile scholarly records** runs on approval comments, registry changes, dispatch,
and a six-hour schedule. Only trusted default-branch code receives credentials. All mutation
workflows share a non-cancelling concurrency group. Transient failures receive bounded retries;
submitted drafts are reconciled without a second publish request. Existing public records are
checked against DOI metadata and downloaded archive bytes on every run. Hosted workflows also
require the global `doi.org` resolver to reach the exact public version record. Local checks
default to the provider resolver for restricted environments and record the actual checked URL;
set `RESULT_REGISTRY_DOI_RESOLVER=global` for the same global check. Structured status is
available in the workflow summary, evidence artifact and `publication-status.json` in the catalogue.
Pending approvals do not prevent other outputs from being processed.

Enable GitHub Pages with **GitHub Actions** as source. The automated catalogue is the Pages root;
there is one Pages deployment workflow, so tagged software documentation cannot overwrite it.
The reusable academic documentation builder remains available for separate hosting. Configure
`registry/policy.json:catalogue_url` after hosting is established. Repository administrators must
allow the workflow token to synchronize registry ledgers on the default branch and deploy Pages;
any branch/environment protection must permit this automation if one-approval operation is desired.
A blocked push preserves ledger artifacts and fails visibly; no force push or bypass is attempted.
A scheduled rerun reconciles remotely published records if a runner or synchronization fails.
Neither a workflow button nor an issue comment without the exact intent marker authorizes publication.
Tokens stay out of query strings and logs; redirects cannot forward credentials.

A person with scholarly publication authority (a credited contributor or configured publication
maintainer) approves the exact draft staged in their own account. The same approval covers
publication and attribution. There is no shared publishing authority inherited from repository
ownership, and no separate novelty approval is required. Reviewers remain optional and configurable
by scope in `registry/policy.json`. Existing published records and citations can be reconciled
without any personal Zenodo credential. Multiple authors, outputs and named contributor roles
are supported without a repository owner default. Roles are lowercase identifiers; core mathematical/proof/formalization roles retain
their documented meaning. Novelty confidence has no assessor-dependent ceiling.

The offline-searchable catalogue exposes stable ID and immutable version pages, full JSON,
BibTeX/CSL/CFF, scholarly HTML tags and Schema.org metadata. Verification, citation readiness,
confidence and review source are separate fields. A Zenodo record supplies independent public
search/discovery and a DOI landing page without any paper. Set `policy.json:catalogue_url` only after
stable hosting exists; until then prepublication citations resolve to the immutable proof plus URN.

### Scholarly metadata projection

Administrative prose may be removed from legacy revisions using a canonical scholarly projection.
`metadata_origin` records the immutable Git commit and original subject digest. Validation loads that
exact snapshot, verifies its digest and requires byte-equivalent canonical data after projecting only
authorship-evidence prose and automated rendering/method descriptions. Names, roles, ORCIDs, statements,
assumptions, literature comparisons, uncertainty, proof data and semantic fingerprints cannot change.
Existing DOI/archive hashes remain anchored to the actual archived object. New scholarly revisions
use their own metadata hashes. Historical Git objects and deposited archives remain immutable;
current public pages expose scholarly records rather than administrative narratives.

Lean verification relies on the trusted kernel/toolchain and `propext`, `Classical.choice`,
`Quot.sound`. It does not establish human interpretation, originality or attribution. Hashes detect
changes, not dishonest claims. Long-term resolution requires retaining Git objects, deposited
archives and catalogue hosting.
