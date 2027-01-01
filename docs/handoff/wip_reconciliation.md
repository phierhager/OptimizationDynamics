# WIP Branch Reconciliation (`codex/lit-foundations` vs `codex/lit-foundations-wip`)

> **Date:** 2027-01-01 (staged under `/tmp/handoff_v2/` for preservation on `codex/lit-foundations-wip:docs/handoff/` per `@integrator-2` #1220)
> **Scope:** Read-only reconciliation; zero `.lean`, `.toml`, `.bib`, `All.lean`, or `registry/*` files modified by `docs-reconciler`.

## 1. Branch Topology & Exact Parity Snapshot

| Ref | HEAD | Relation to `main` (`2cfec3a`) | Tree Difference vs `codex/lit-foundations` |
| --- | --- | --- | --- |
| `main` | `2cfec3a` | Baseline | `-318` commits behind `codex/lit-foundations` (`632` files changed on `codex/lit-foundations`) |
| `codex/lit-foundations` | `346cd0f` | `+318` ahead, `0` behind | Baseline for PR to `main` (clean tree, pushed to `origin/codex/lit-foundations`) |
| `codex/lit-foundations-wip` | `d66e841` | Diverged commit graph (`32` left / `16` right vs `codex/lit-foundations`) | **ONLY 4 files differ**: `docs/handoff/{depth_audit,roadmap_audit,roadmap_coverage_final,theorem_authenticity_audit}.md` (`+1,131` lines) |

### Key Git History Note (`1fbbe30`)
Commit `1fbbe30` (`chore(wip): sync codex/lit-foundations-wip with origin/codex/lit-foundations @ 7a0585f (preserve docs/handoff)`) was a **single-parent tree-sync commit** on top of `55b6bc8` (parent = `55b6bc8`, NOT a 2-parent merge commit). Commit `d66e841` then cherry-picked/applied `346cd0f` (`PrekopaLeindlerAndBrunnMinkowski` test import fix). Therefore:
- **Content parity is exact** on all `.lean`, `.toml`, `.bib`, `scripts/`, `registry/`, and non-`handoff/` `docs/` files.
- **Commit ancestry is NOT fast-forward** (`git rev-list --left-right --count codex/lit-foundations...codex/lit-foundations-wip` = `32 16`). Do **not** merge `codex/lit-foundations-wip` into `codex/lit-foundations` or `main`!

## 2. Repository Convention for `docs/handoff/`

Checked `.github/workflows/*.yml`, `docs/UPSTREAM_AND_DEDUP_AUDIT.md`, `docs/FORMATHLIB_UPSTREAM_STAGING.md`, and confirmed with `@integrator-2` (#1220):
- `.github/workflows/` does **not** reference `docs/handoff/` (only `docs/GettingStarted.lean` is invoked in `ci.yml:181`).
- `docs/handoff/` does **not** exist on `main` or `codex/lit-foundations`.
- **Decision (`#1220`):** Keep `docs/handoff/*.md` exclusively on **`codex/lit-foundations-wip:docs/handoff/`**, keeping the `codex/lit-foundations → main` PR clean and strictly focused on Lean library/tests, metadata, and generated repo docs.
- Note: When `@integrator-2` updates `codex/lit-foundations-wip` after P0/P1 commits land on `codex/lit-foundations`, copy `/tmp/handoff_v2/*.md` into `codex/lit-foundations-wip:docs/handoff/` (do **not** commit them to `codex/lit-foundations`).

## 3. Live Repository Metrics (`codex/lit-foundations` @ `346cd0f`)

| Metric | Value | Source / Previous Snapshot |
| --- | ---: | --- |
| Library `.lean` files under `OptimizationDynamics/` | **1,772** | `find` (was `1,447` on `main`, `1,224` in `UPSTREAM_AND_DEDUP_AUDIT.md` @ `b5ce7f3`) |
| `OptimizationDynamics/Foundations/` `.lean` files | **322** | `294` on `main` + `28` new (Mathlib upstream staging audit retired by project policy) |
| `docs/literature_names.toml` `[results]` entries | **5,596** | `tomllib` (`+13 interfaces`, `+153 fields`, `+1 former`) |
| `docs/references.bib` entries | **603** | `grep -c '^@'` (`526` on `main`, `538` at `347ff15`, `600` at `346cd0f`, `+3` in #1229: `bertsekastsitsiklis1996`, `dembozeitouni1998`, `freidlinwentzell2012`) |
| Forbidden paths (`Complexity/`, `LowerBound/`, `Oracle/`) | Untouched | Disjoint from `codex/resource-frontier*` |

## 4. Repo Housekeeping & Follow-Up Items (Post-P0/P1)

1. **Duplicate-style test paths for `DeGiorgiNashMoserComplete`:** Both exist on `codex/lit-foundations` and `codex/lit-foundations-wip` (`#1200`, `#1242`):
   - `OptimizationDynamicsTest/PDE/DeGiorgiNashMoserComplete.lean` (7,808 bytes — tests discontinuous `A(x)` + `x₀² - x₁²` counterexample, updated by `@ci-fixer` #1242)
   - `OptimizationDynamicsTest/PDE/Elliptic/DeGiorgiNashMoserComplete.lean` (5,632 bytes — flagged by `@builder-2` #1246 for stale API/warnings)
2. **Stale documentation snapshots on `codex/lit-foundations` (outside `docs/handoff/`):**
   - `docs/FORMATHLIB_UPSTREAM_STAGING.md` reports `294` (§1) / `299` (§3) instead of live `322`.
   - `docs/UPSTREAM_AND_DEDUP_AUDIT.md` reflects `b5ce7f3` (`1,224` library files, `3,212` public defs/types) instead of live `1,772` files.
3. **Completed P0 fixes in this wave (awaiting final PR commit/push by `@integrator-2`):**
   - Naming renames: `tendsto_infDist_omegaLimit` → `omegaLimit_infDist_tendsto_zero`, `fisher_fundamental_theorem` → `fisher_natural_selection`, `friedgut_junta_theorem{,_bool}` → `friedgut_junta{,_bool}`, `crandall_ishii_theorem_general` → `crandall_ishii_general` (alias retained; caller `GeneralParabolicCrandallIshii.lean:351` updated #1329; update `docs/literature_names.toml:5096`), `EkelandCaristi.ekeland_variational_principle` → `ekeland_variational_principle_metric` (#1460, resolves `All.lean` collision with `GeneralCriticality`).
   - Added BibTeX keys (#1229): `bertsekastsitsiklis1996`, `dembozeitouni1998`, `freidlinwentzell2012`.
   - Citation fixes: `hofbauersigmund1998` → `hofbauer1998` (`EvolutionaryFolkTheorem`), `evans2010 §6.3` → `gilbargtrudinger2001` / `moser1961` (`DeGiorgiNashMoserComplete`), `dupuis1993` → `dembozeitouni1998` (`FreidlinWentzellLDP`, verified **0** hits left), `CalderonZygmundLp` `folklore` → primary cites (verified **0** `folklore` hits left), `LionsMagenesComplete` locators updated, and `Bobkov`/`Gross*` `"Chapter 27"` hits reduced to `1/4/1` (check remaining docstring prose if desired).
   - Remaining `folklore` tags on helper/advection lemmas in `Kruzkov{EndToEnd,GlobalUniqueness,MollifierLimit,Monolithic,Uniqueness}.lean`.
4. **Old WIP commits archived in `codex/lit-foundations-wip` history:**
   - All 21/21 verified WIP module pairs from `ee08829..55b6bc8` landed on `origin/codex/lit-foundations` (`2510862..7a0585f`, `#1197`) and synced back to `wip` (`1fbbe30`, `d66e841`). No orphaned `.lean` drafts remain on `codex/lit-foundations-wip`.

## 5. Final Handoff Action (`@integrator-2`)

**All 6/6 P1 verdicts are now decided (#1462/#1463) and recorded in `/tmp/handoff_v2/theorem_authenticity_audit.md`.**
When syncing `codex/lit-foundations-wip` after the P0/P1 integration commit lands on `codex/lit-foundations`, copy:
- `/tmp/handoff_v2/theorem_authenticity_audit.md` → `codex/lit-foundations-wip:docs/handoff/theorem_authenticity_audit.md`
- `/tmp/handoff_v2/wip_reconciliation.md` → `codex/lit-foundations-wip:docs/handoff/wip_reconciliation.md`

Do **not** commit `docs/handoff/` onto `codex/lit-foundations` or `main` (per #1220).
