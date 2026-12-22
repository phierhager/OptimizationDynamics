# Proposed repository restructuring (breaking moves)

This proposal collects optional, **breaking** directory and naming cleanups spotted during the
post-PR #13 repository review. None of these moves were performed in the documentation cleanup PR,
in order to preserve public Lean imports, citation links, registry proof paths, and CI workflows.

## 1. Documentation directory grouping

- **Current state:** `docs/` contains `267` flat markdown files (`130` ending in `*_CHECKED.md`,
  `16` prefixed with `SEC16_*` or `SECTION{12,13,14,15,16,18,26,27}_*`).
- **Issue:** Mixing foundational handbooks, core indexes, and per-batch checked guides in one flat
  directory makes browsing harder and produces inconsistent prefixes (`SEC16_*` vs `SECTION16_*`).
- **Proposed change (breaking for external links):**
  - Keep core handbooks and indexes at `docs/` root (`README.md`, `FORMALIZATION.md`,
    `RESEARCH_PROGRAM.md`, `RESULTS_MATRIX.md`, `LITERATURE_NAMES.md`, `CITATIONS.md`,
    `RESULT_REGISTRY.md`, `KNOWLEDGE_GRAPH.md`, `RELEASE.md`, `project.toml`, `references.bib`,
    `literature_names.toml`, `knowledge_graph.toml`).
  - Move per-topic and per-section checked guides under `docs/guides/` (or `docs/sections/`),
    standardizing `SEC16_*` → `SECTION16_*`, and leave short redirect stubs or update every
    internal link in one PR.

## 2. Test directory organization

- **Current state:** `OptimizationDynamicsTest/` has `371` flat `.lean` files at the top level
  (`19` named `*Sec*`/`*Section*`, `110` named `*Checked*`) alongside `118` files in `Pinned/`.
- **Issue:** Flat layout and mixed naming conventions (`Sec16*` vs `Section16*` vs topic names)
  make locating tests for a given library subdirectory harder.
- **Proposed change (breaking for any script referencing test paths directly):**
  - Group new and existing test modules under subdirectories mirroring `OptimizationDynamics/`
    (`OptimizationDynamicsTest/Convex/`, `Game/`, `OptimalControl/`, `RL/`, `Systems/`, etc.),
    keeping `Pinned/` untouched so `pin_statements.py` continues to work unchanged.

## 3. Library layering and `ForMathlib/` upward blockers

- **Current state:** `scripts/audit_formathlib_upstream.py --check` audits `299` `ForMathlib/`
  modules: `157` pure mathlib-ready, `138` metadata-only, and `4` upward blockers importing
  project modules:
  1. `ForMathlib/Analysis/Calculus/WeakStarLimitingChainRule.lean` → `Prox.RobinsonUrsescu`
  2. `ForMathlib/Analysis/Convex/KKM.lean` → `Geometry.Simplex.Basic`
  3. `ForMathlib/Probability/Wasserstein/LpConvergence.lean` → `Game.Transport.PolishKantorovich`
  4. `ForMathlib/Topology/FixedPoint/FanGlicksberg.lean` → `Geometry.Simplex.Basic`
- **Proposed change (breaking for public Lean imports if moved without re-exports):**
  - Either move those 4 modules out of `ForMathlib/` into their owning domain directories (leaving
    deprecated re-export shims if compatibility with `v0.2.0` is required), or extract the minimal
    definitions they depend on into `ForMathlib/` so all `299` modules obey strict downward
    dependencies.

## 4. Clarifying `Convergence/`, `Dynamics/`, and `Game/` overlap

- **Current state:** `Convergence/` (`300` files), `Dynamics/` (`154` files), and `Game/` (`166`
  files) contain closely related pairs (for example `Game/Learning/EvolutionaryDynamics.lean` and
  `Convergence/Game/EvolutionaryDynamics.lean`, and `Game/Stochastic/` vs `Convergence/RL/`).
- **Proposed change:** Keep current module paths for stability (public API and immutable
  `registry/catalogue.json.gz` proof paths depend on them), and enforce a clear rule for future
  additions in `DESIGN.md`: definitions/structures under `<Domain>/`, convergence theorems under
  `Convergence/<Domain>/`, and dynamics/flows under `Dynamics/<Domain>/`.

## 5. Historical `v0.2.0` errata note

- The historical tool-funding sentence no longer exists on `main`, and is absent from `README.md`,
  `CONTRIBUTING.md`, `docs/project.toml`, and website sources. It exists only in the immutable
  historical release tag `v0.2.0` (`CONTRIBUTING.md:45`).
- Because release tags should not be rewritten or force-pushed, leave `v0.2.0` immutable and cut
  the next tagged release (`v0.3.0`) from `main` whenever ready.
