# Preparing a release

Optimization Dynamics is a selected corpus. Review the exact files and generated artifacts,
including comments, statements, provenance, dependencies, and search entries. Review any Git
history that would become readable. If that history contains material outside the reviewed
corpus, start the public history from a clean snapshot.

## Prepare the candidate

1. Confirm that the release files are cleared for distribution under Apache-2.0. Preserve author
   credits and applicable notices. Keep `LICENSE`, the Lean SPDX headers checked by
   `scripts/lean_headers.py`, the project metadata, and `CITATION.cff` consistent.
2. Set the version in `docs/project.toml` and the release notes, then run
   `python scripts/project_metadata.py sync`. It updates `CITATION.cff`, the Lake package version
   and the README badge; the Lean version is always read from `lean-toolchain`, and CI rejects
   copies that drift. Set `date-released` in `CITATION.cff`. Check tracked files for the former project name, links to
   private repositories, and candidate-only language. Preserve the wording of published
   references. Verify the tagged Lake example in `README.md` and the documentation page against
   the release configuration.
3. Run the quality gates, verify the getting-started proof in a downstream project, and inspect
   a private build of the API and academic site. Look at the results matrix, links to the
   bibliography, and API search contents. Keep generated review material outside the checkout.

With the development dependencies installed, build the local preview with these commands.

```sh
.venv/bin/python scripts/build_api.py --private-preview
.venv/bin/python scripts/build_site.py --private-preview ../optimization-dynamics-preview
```

Keep the software citation separate from citations to mathematical results. Record the release
date and URL when known and include an ORCID with the author's verified identifier. Add a DOI
when a release archive such as Zenodo has assigned one.

## Review the exact files

Stage the intended sources so the review covers the files that will travel with the release.
Create the record outside the checkout.

```sh
.venv/bin/python scripts/prepare_release.py record ../optimization-dynamics-v0.2.0-review.toml
```

The record starts with every file unreviewed. Record the evidence and approval for each exact
file hash, including files derived from public papers. Record the license and release approvals
separately. Leave shared unpublished material with its research project until the relevant
researchers and rights holders have cleared it.

After clearing the exact files, replace any previous release receipt with one for this version.

```sh
.venv/bin/python scripts/prepare_release.py receipt ../optimization-dynamics-v0.2.0-review.toml
.venv/bin/python scripts/public_snapshot.py
```

Commit `release-files.json` with the reviewed files. It contains the version, repository name,
and hashes. Keep the TOML record private. Changed or newly added release files need a new review.

## Publish the reviewed commit

Require passing Lean and Python CI on `main` and review the kernel re-check before tagging.
For the public repository, require pull requests, resolved conversations, and the Lean and Python
checks on `main`. Block force pushes and branch deletion. Prefer squash merges for ordinary
contributions and reserve rebase merges for a series of commits worth preserving.

Use the description in `docs/project.toml` on GitHub. Set topics for Lean 4, formal mathematics,
theorem proving, optimization, variational inequalities, stochastic approximation, game theory,
and dynamical systems. Point the repository website to the generated documentation once it is
live. Adopt a Contributor Covenant with an agreed contact when opening to public contributions.

Tag the exact verified commit. Run **Publish reviewed release documentation** on that tag.
The workflow verifies the receipt, repository, and tag before building and uploading the site.

## Independent mathematical research releases

The [result registry](RESULT_REGISTRY.md) prepares separate, per-theorem Zenodo deposits without
requiring a paper or preprint. Citation eligibility does not require novelty certification. DOI
publication needs explicit approval of the exact archive and attribution. Use `results-v…` and preserve
software citations and versioning separately. The initial result records are unassessed candidates,
so no mathematical DOI or publication approval is implied by this software release.
