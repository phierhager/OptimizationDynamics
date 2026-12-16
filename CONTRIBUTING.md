# Contributing

Contribute reusable mathematics, formal proofs, documentation, tests, and research tooling.
Record result-specific authorship, contributor roles, ORCIDs, and scholarly sources in the
structured registry and citation metadata. Keep biographies, private discussions, and task
histories outside contributor documentation.

Read the [design notes](DESIGN.md) to decide where a development belongs. Look in mathlib first.
State reusable results using the existing definitions, cite the source and locator, and add
independent checks for significant results. Discuss substantial public API changes in an issue
or pull request. Discuss shared unpublished work privately and obtain the relevant researchers'
consent before contributing it.

Use Lean and mathlib at the versions pinned by this checkout. From the repository root, run:

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-dev.txt
lake exe cache get
bash scripts/check_all.sh
```

After adding a Lean file, run `.venv/bin/python scripts/check_imports.py --write` to update the
umbrellas. Extend the v0.1 library through narrow imports and keep its entry points available.

When adding a headline or classified theorem, record its reviewed title in
`docs/literature_names.toml`. Generate the citation, results, and literature indexes with
`.venv/bin/python scripts/check_citations.py --write` after building `OptimizationDynamics.All`.
Use snake case for result phrases such as `_weak_convergence` and `_objective_gap_le`.
The [literature index](docs/LITERATURE_NAMES.md) is authoritative for names and aliases. Introduce
standard synonyms as Lean aliases of an indexed declaration. Search aliases may use camelCase
as described in the [design notes](DESIGN.md).

## Independently citable results

Follow the [result registry workflow](docs/RESULT_REGISTRY.md) for permanent theorem IDs, complete
statements and hypotheses, authorship roles and verified ORCIDs, literature comparison and review.
Run `python scripts/result_registry.py sync` after committing theorem sources, and include the
assigned IDs in the PR. A paper is not required. `@[original]` is a discovery marker; it does not
approve mathematical novelty, attribution or DOI publication. Preserve old IDs and proof revisions
when renaming declarations or refactoring the library.

Machine verification, citation eligibility and novelty confidence are separate. No personal
novelty certification or self-approval of a GitHub PR is required. Real Zenodo publication needs
one explicit approval of the actual reserved DOI, archive and attribution, followed by verification
of deposited bytes. Automated assessments, human opinions and independent review are disclosed
separately. See the registry guide for the exact workflow.
