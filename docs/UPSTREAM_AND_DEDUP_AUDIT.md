# Upstream Compatibility, Dependency, and Deduplication Audit (`27.01`–`27.03`)

This audit consolidates roadmap entries **`27.01`** (upstream formalization audit), **`27.02`**
(compatible dependencies across Lean projects), and **`27.03`** (cross-module definition
deduplication) across the unified `P0 + P1 + P2` codebase on `codex/p0-p1-p2-formalization`
(`b5ce7f3`) and the synced `P2` branch `codex/p2-formalization` (`749526e`). Detailed per-module
porting logs remain in [`UPSTREAM_COMPATIBILITY.md`](UPSTREAM_COMPATIBILITY.md).

## 1. Branch Reconciliation and Repository Scale (`27.01`)

| Branch | HEAD Commit | Commits | `.lean` Files under `OptimizationDynamics/` | `lean-toolchain` | `lake-manifest.json` |
| --- | --- | ---: | ---: | --- | --- |
| `codex/p0-p1-p2-formalization` | `b5ce7f3` | 373 | 1,224 | `leanprover/lean4:v4.34.1` | Exact match |
| `codex/p2-formalization` | `749526e` | 249 | 721 | `leanprover/lean4:v4.34.1` | Exact match |

- **P2-to-P0 parity:** All **721 / 721** `.lean` files from `codex/p2-formalization` (`749526e`)
  are present in `codex/p0-p1-p2-formalization` (`b5ce7f3`), with **0** P2-only files missing.
- **License hygiene:** All **1,224 / 1,224** library modules carry `SPDX-License-Identifier:
  Apache-2.0` headers (verified by `scripts/lean_headers.py --check`).

### Audited Upstream Repositories

Every external repository referenced in [`UPSTREAM_COMPATIBILITY.md`](UPSTREAM_COMPATIBILITY.md)
and in-file Lean attribution headers is classified below by adoption status and exact pinned
revision/toolchain:

| Upstream Repository | Observed Commit / Pin | Toolchain | License | Adoption Mode |
| --- | --- | --- | --- | --- |
| `leanprover-community/mathlib4` | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`fc4f59e5...` for 4 preservation ports) | `v4.34.1` | Apache-2.0 | Pinned Lake dependency (+ 7 in-file attribution refs) |
| `harfe/fixed-point-theorems-lean4` | `d9c3aba7340f21a13df59c61d92bfe9622e40da2` (head `v4.35.0` inspected) | `v4.34.0` (compiles unchanged on `v4.34.1`) | MIT | Pinned Lake dependency (7 modules, 354 decls audited) |
| `formal-applied-math/formal-mathfin` | `61178a4b01dcf27f4da05705c876d2dd6f6ae6c5` (head `v4.36.0` inspected) | `v4.36.0` | Apache-2.0 | Selective port to `v4.34.1` (85 in-file refs) |
| `raphaelrrcoelho/brownian-motion` | `5c2a915460b5616089741b52c1d7fe9ed1b37b23` | Fork | Apache-2.0 | Selective port to `v4.34.1` (23 in-file refs; 8 unfinished bounds omitted) |
| `RemyDegenne/brownian-motion` | Head `v4.36.0-rc2` inspected | `v4.36.0-rc2` | Apache-2.0 | Selective port / attribution (20 in-file refs) |
| `vltanh/lean4-fixed-point` | `5f650f00b1db63837a452696331a98ca886b94a8` | `v4.36.0-rc2` | Apache-2.0 | Selective port (5 Schauder/polytope files) |
| `haraldschilly/math-convex-analysis` | `2b5509fe205cf49a95efe7923a92336dd9cae091` | `v4.37.0-rc2` | Apache-2.0 | Selective port (KKM, cyclic monotonicity, Fenchel, monotone sums) |
| `TauCetiProject/TauCeti` | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` / `414a5ac22febf8b4613e50bf57ea1d1e7caa7175` | `v4.36.0` / `v4.37.0-rc2` | Apache-2.0 | Selective port (KRN selection, integrable selections) |
| `google-deepmind/formal-papers` | `6fbdced1be1cb1154052f19f5ca64052e32dc819` | `v4.36.0` | Apache-2.0 | Selective port (33 GitHub URLs / 43 mentions in `UPSTREAM_COMPATIBILITY.md`: Castaing, Aumann–Lyapunov, Clarke, normal cones, limiting subdiff, restarts, ODE/inclusions, Markov/ergodic) |
| `geometrikz/econlib` | `6d02511a60620f08e4a9e0c7ecd5ce96f3be3313` | `v4.36.0` | Apache-2.0 | Selective port (Sierpiński & Lyapunov splitting) |
| `LeanMachineLearning/LMLExplore` | `2b92f896aa0ac5dc359b7c76bc72593bfe7bd033` | `v4.37.0-rc1` | Apache-2.0 | Discovery only (Berge statement inventory; no source imported) |
| `formalproofs/MDPLib` | Blob `7dde2f2883827dbc3a1d8da5a7dcc13fc1be4413` | `v4.37.0-rc1` | — | Toolchain inspection only (not adopted) |
| `ShangtongZhang/rl-theory-in-lean` | Blob `fff0a20c4c8c333347c54f521c8d202b478fbf06` | `v4.22.0-rc3` | — | Toolchain inspection only (not adopted) |
| `scottnarmstrong/MarkovProcess` | Blob `a6aff065db2882c535684f8c5bcd4f16e9a23915` | `v4.35.0` | — | Toolchain inspection only (not adopted) |
| `bueler/glacier-fe-estimate` | `faa7d930b0c5e6510a07c9a71224bce56ac1337c` | — | — | Bibliography cross-check only (Minty 1963 DOI) |

## 2. Dependency Compatibility Matrix (`27.02`)

Both `codex/p0-p1-p2-formalization` (`b5ce7f3`) and `codex/p2-formalization` (`749526e`) share
the exact same root toolchain (`leanprover/lean4:v4.34.1`) and identical `lake-manifest.json`
(version `1.2.0`, 10 pinned packages):

| Package | Input Rev | Pinned Commit Revision | Repository |
| --- | --- | --- | --- |
| `mathlib` | `v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` | `leanprover-community/mathlib4` |
| `fixed-point-theorems` | `d9c3aba7...` | `d9c3aba7340f21a13df59c61d92bfe9622e40da2` | `harfe/fixed-point-theorems-lean4` |
| `batteries` | `main` | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` | `leanprover-community/batteries` |
| `aesop` | `master` | `355695d523e41d0554926416cba2a2b3544fbbc9` | `leanprover-community/aesop` |
| `Qq` | `master` | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` | `leanprover-community/quote4` |
| `proofwidgets` | `main` | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` | `leanprover-community/ProofWidgets4` |
| `importGraph` | `main` | `e928b72544873815af278d38681b31c0293588e3` | `leanprover-community/import-graph` |
| `LeanSearchClient` | `main` | `ddf04cf3949fa556442341e87d47f9f6e6074707` | `leanprover-community/LeanSearchClient` |
| `plausible` | `main` | `118aa17ee84656b8bd727fef7c458ee8c833385c` | `leanprover-community/plausible` |
| `Cli` | `v4.34.0` | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` | `leanprover/lean4-cli` |

**Compatibility policy:**
- No upstream project pinned to a different Lean release (`v4.22.0-rc3`, `v4.35.0`, `v4.36.0-rc2`,
  `v4.36.0`, `v4.37.0-rc1`, `v4.37.0-rc2`) is added to `lakefile.lean` or `lake-manifest.json`.
- Only `harfe/fixed-point-theorems-lean4` (`v4.34.0`, verified source-unchanged on `v4.34.1`) is
  an external mathematical Lake dependency; all other adopted proofs are selectively ported and
  re-verified by `lake build --wfail` and `lake exe audit` on the single pinned `v4.34.1` mathlib.
- All packages are guarded by strict `libraryLeanOptions` (`autoImplicit := false`,
  `relaxedAutoImplicit := false`, `weak.linter.mathlibStandardSet := true`,
  `weak.linter.style.longFile := 1500`).

## 3. Cross-Module Definition Deduplication Audit (`27.03`)

Automated enforcement is implemented in [`scripts/check_duplication.py`](../scripts/check_duplication.py)
with unit and repository regression tests in
[`scripts/tests/test_check_duplication.py`](../scripts/tests/test_check_duplication.py).

The scanner strips nested Lean block comments (`/- ... -/`), line comments (`-- ...`), and
string literals, tracks `namespace`/`section`/`end` stacks with full Unicode identifier support
(distinguishing e.g. `coordPullbackₗᵢ` from `coordPullback`), and checks every public top-level
`def`, `abbrev`, `structure`, `class`, and `inductive` declaration across all library modules.

### Module Breakdown (`b5ce7f3`)

| Directory | `.lean` Files |
| --- | ---: |
| `OptimizationDynamics/Foundations` | 299 |
| `OptimizationDynamics/Convergence` | 237 |
| `OptimizationDynamics/Dynamics` | 144 |
| `OptimizationDynamics/Game` | 139 |
| `OptimizationDynamics/Probability` | 100 |
| `OptimizationDynamics/OptimalControl` | 84 |
| `OptimizationDynamics/DecisionProcess` | 32 |
| `OptimizationDynamics/VI` | 28 |
| `OptimizationDynamics/PDE` | 23 |
| `OptimizationDynamics/Prox` | 22 |
| `OptimizationDynamics/Operator` | 21 |
| `OptimizationDynamics/Transport` | 20 |
| `OptimizationDynamics/Convex` | 16 |
| `OptimizationDynamics/Nonconvex` | 11 |
| `OptimizationDynamics/*.lean` (top-level) | 9 |
| `OptimizationDynamics/Distributed` | 9 |
| `OptimizationDynamics/Geometry` | 9 |
| `OptimizationDynamics/Sequences` | 8 |
| `OptimizationDynamics/Complexity` | 3 |
| `OptimizationDynamics/LowerBound` | 3 |
| `OptimizationDynamics/Unification` | 3 |
| `OptimizationDynamics/Meta` | 2 |
| `OptimizationDynamics/Oracle` | 2 |
| **Total (`OptimizationDynamics/`)** | **1,224** |

### Deduplication Findings

- **Public top-level definitions and types scanned:** **3,212** (`def`, `abbrev`, `structure`,
  `class`, `inductive`) across **1,224** library modules.
- **Duplicate fully-qualified names (FQNs):** **0** across all 1,224 library modules.
- **Cross-module `structure`/`class`/`inductive` short-name collisions:** **2** (both allowlisted
  in `ALLOWED_TYPE_COLLISIONS` as legitimately distinct, separately namespaced concepts):
  1. `Entry`:
     - `OptimizationDynamics.Provenance.Entry` (`Meta/Provenance.lean`) — citation/provenance record.
     - `OptimizationDynamics.Taxonomy.Entry` (`Meta/Taxonomy.lean`) — convergence taxonomy record.
  2. `AdmissibleControl`:
     - `OptimizationDynamics.Game.MeanField.DynamicHilbertMFG.AdmissibleControl`
       (`Game/MeanField/GeneralApproxNash.lean`) — dynamic Hilbert mean-field game control.
     - `OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl`
       (`OptimalControl/Stochastic/AdmissibleControl.lean`) — stochastic optimal control interface.
     - `OptimizationDynamics.Probability.Multidim.AdmissibleControl`
       (`Probability/ControlledSDE.lean`) — multidimensional controlled SDE process interface.
- **Reused canonical foundations:** All downstream sections reuse `simplex`, Mathlib `PMF`,
  `Kernel`, `ProbabilityMeasure`, Ionescu–Tulcea `Kernel.trajMeasure`, `BoundedMeasurable`,
  `ControlledMarkovProcess`, `GeneralMDP`, `GeneralZeroSumGame`, `Game`, `SetValuedOperator`,
  `subdifferentialOn`, `Correspondence.IsEffrosMeasurable`, `MeasureTheory.IsAtomless`, and the
  `OptimizationDynamics/Unification/` bridges (`CostRewardBridge`, `ProbabilityInterfaces`,
  `InformationStructures`).

## 4. Reproducing the Checks

```bash
python3 scripts/check_duplication.py --check
ruff check scripts/check_duplication.py scripts/tests/test_check_duplication.py
ruff format --check scripts/check_duplication.py scripts/tests/test_check_duplication.py
mypy scripts/check_duplication.py
pytest scripts/tests/test_check_duplication.py
```
