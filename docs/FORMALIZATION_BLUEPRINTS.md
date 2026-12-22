# Formalization Blueprints for Major Developments (`27.20`)

This document records the dependency-ordered formalization blueprints across the unified
`OptimizationDynamics` research program (`635` total roadmap items in `docs/RESEARCH_PROGRAM.md`),
reconciling P0+P1 HEAD **`c55897e`** (`301 Checked, 26 Partial, 308 Unassessed`) with companion P2
branch **`749526e`** (`85 Checked, 136 Partial, 414 Unassessed`, including `64` unique `Checked`
items across Sections `20`, `23`, and `24`).

## 1. Completed Core Foundations (Dependency Base)

All downstream blueprints build directly on the following completed layers (no duplicate definitions):

```mermaid
flowchart TD
  FM["ForMathlib (282 modules): ODE, MeasurableBerge, Prokhorov, Convex, Minimax"]
  OP["Operator / Convex / Nonconvex / Prox / VI (98 modules)"]
  PR["Probability / ControlledProcess / StateActionProcess / POMDP (98 modules)"]
  DP["DecisionProcess.General + Finite (32 modules)"]
  OC["OptimalControl: GeneralSystem, ObservationModel, Admissible, Viability, PMP, HJB (62 modules)"]
  GM["Game + Game.Stochastic + Convergence.Game (99 + game conv.)"]
  UN["Unification: CostReward, Probability, InfoStructures (3 modules)"]
  P2["P2 Branch (749526e): MFG (20), OT (23), PDE (24) (147 new modules)"]

  FM --> OP
  FM --> PR
  FM --> OC
  PR --> DP
  PR --> GM
  OP --> GM
  DP --> GM
  OC --> UN
  DP --> UN
  GM --> UN
  PR --> P2
  OP --> P2
  OC --> P2
```

### Sections Fully Closed on `c55897e` (`Partial = 0, Unassessed = 0`)

- **Section 4 (`25/25 Checked`):** probability, kernels, coupling, Doeblin/Harris ergodicity,
  Foster–Lyapunov drift, martingale concentration, and CLT.
- **Section 5 (`24/24 Checked`):** convex/conic optimization, duality, IPM, robust/DRO, splitting.
- **Section 6 (`24/24 Checked`):** nonconvex/nonsmooth calculus, weakly convex, DC, MM, KL,
  second-order stationarity.
- **Section 10 (`26/26 Checked`):** static, continuous, infinite, extensive-form, Kuhn, PBE,
  sequential/proper, Stackelberg, bilevel, Wardrop, PoA/PoS, mechanism design, sensitivity.
- **Section 11 (`27/27 Checked`):** learning in games, fictitious play, RM+/DCFR, bandit RM,
  swap regret, CFR+/MCCFR, replicator and evolutionary dynamics.
- **Section 21 (`22/22 Checked`):** distributed optimization, graphs, spectral gaps, consensus,
  asynchronous/delayed, Byzantine, quantized, directed push.

### Sections Fully Closed on P2 (`749526e`, awaiting Batch 35 unified sync)

- **Section 20 (`23/23 Checked` on P2):** mean-field games, McKean–Vlasov, Lasry–Lions, master eq.
- **Section 23 (`23/23 Checked` on P2):** optimal transport, Wasserstein, entropic OT/Sinkhorn,
  Schrödinger bridge, DRO.
- **Section 24 (`18/18 Checked` on P2):** elliptic/parabolic/hyperbolic PDEs, Hopf–Lax, viscosity
  comparison/Perron, transport-damping.

## 2. Active Blueprints: Closing the Remaining `26 Partial` Items (`c55897e`)

### Blueprint A — Section 13 Control Closure (`13.05`, `13.06`)

- **Goal:** close the final `2 Partial` items in Section 13 (`26/34 Checked` on `c55897e`).
- **Existing base:** `OptimalControl.OpenLoop`, `GeneralSystem`, `AdmissibleTrajectories`,
  `ConstrainedViability`, `Relaxed`, `Variations`.
- **Target theorems:**
  1. `13.05` (Control-to-state operators): local-in-time maximal Carathéodory solutions, blow-up
     alternative, continuous/Fréchet dependence on `(x₀, u)` in arbitrary complete Banach spaces.
  2. `13.06` (Open-loop policies): bounded-variation / measure-valued / impulsive open-loop controls
     in Banach spaces, needle-variation closure, weak-* convergence.
- **Verification:** concrete non-trivial 1D/Banach blow-up and continuity witnesses, `#print axioms`
  strictly standard axioms, `lake shake` + `lake lint --`.

### Blueprint B — Section 16 Stochastic Control Closure (`16.07`–`16.09`, `16.12`–`16.17`)

- **Goal:** upgrade all `9` remaining `Partial` items in Section 16 (`8/28 Checked` on `c55897e`).
- **Dependency sequence:**
  1. **`16.07`–`16.09` (Relaxed, Markovian feedback, Stochastic DPP):** build on `MultidimControlledSDE`,
     `WeakStrongMultidim`, and `ControlledProcess`; prove relaxed Young-measure SDE tightness and
     chattering density (`16.07`), Markovian feedback realization and Krylov/Borel selection (`16.08`),
     and continuous-time stochastic DPP semigroup equality (`16.09`).
  2. **`16.15`–`16.17` (BSDE, FBSDE, Stochastic adjoint):** extend `BSDEExistence` and
     `FBSDEContraction` to multidimensional predictable `L²` solutions with comparison, stability,
     and linear adjoint duality (`16.17`).
  3. **`16.12`–`16.13` (Second-order viscosity & verification):** discharge `HasParabolicIshii` in
     finite dimension `MultiState d` (Alexandrov–Jensen / Crandall–Ishii theorem + Perron existence,
     `16.12`), noting explicitly that finite dimension is mathematically essential; then prove smooth
     and nonsmooth viscosity stochastic verification for `IsMultiSDESolution` (`16.13`).
  4. **`16.14` (Stochastic maximum principle):** stack directly on `16.15`–`16.17` to prove Peng's
     second-order multidimensional stochastic maximum principle with spike variations and `(p, q)`
     adjoint BSDEs.

### Blueprint C — Section 20 Unified Sync (`20.05`–`20.10` + `17` Unassessed)

- **Goal:** integrate P2 (`749526e`) into `codex/p0-p1-p2-formalization` (Batch 35, `#453`).
- **Key conflict checks:**
  - Reconcile the `5` split Wasserstein definitions (`couplingGlue*`, `IsCoupling.glue`,
    `wassersteinOneEDist_eq_zero_iff`) and pick a single title for `wassersteinOneEDist_triangle`.
  - Union `OptimizationDynamics/Meta/Taxonomy.lean` (keep P0's `augmentedLagrangian`, `admm`,
    `eulerMaruyama` and add P2's `entropicTransport`, `sinkhorn`).
  - Keep P0's `dagThreshold := 1000000` in `scripts/Results.lean`.
  - Expected post-sync coverage (before Wave 16 submissions): **`365 Checked, 20 Partial, 250
    Unassessed`**.

### Blueprint D — Section 27 Tooling & Governance Closure (`27.01`–`27.03`, `27.13/15/16/18/20/22`)

- `27.01`–`27.03`: upstream compatibility audit (`docs/UPSTREAM_AND_DEDUP_AUDIT.md`) + automated
  duplicate-definition checker (`scripts/check_duplication.py` + pytest unit tests).
- `27.13`, `27.15`, `27.16`, `27.22`: `docs/guides/GOVERNANCE_AND_ASSUMPTION_LEDGER.md` (this batch).
- `27.18`: `docs/guides/DOMAIN_IMPORT_GUIDES.md` (this batch).
- `27.20`: `docs/FORMALIZATION_BLUEPRINTS.md` (this document).

## 3. Major `Unassessed` Tracks (Phase 2 Blueprints)

| Section | Remaining `U` (`c55897e`) | Core Blueprint | Key Reusable Base |
| --- | --- | --- | --- |
| **Sec 2** (Variational Analysis) | `3` (`2.15, 2.17, 2.18`) | Metric regularity / Aubin / Mordukhovich coderivatives, epi/Mosco convergence in reflexive Banach spaces, parametric sensitivity | `Game.EquilibriumSensitivityAdvanced`, `VI.Perturbation`, `Prox/` |
| **Sec 3** (Dynamical Systems) | `7` (`3.17–3.19, 3.21–3.24`) | Banach Hartman–Grobman, Lyapunov–Perron manifolds, global attractors; Tikhonov singular perturbation, two-timescale, hybrid, Euler shadowing | `Dynamics/`, `ForMathlib/` ODE flows |
| **Sec 7** (VI, Complementarity, Splitting) | `18` (`7.04–7.12, 7.15–7.20`) | QVI, GVI, Banach GNE↔QVI; stochastic/moving-set/evolutionary VIs; MCP/LCP/NCP; Bregman/variable-metric/cohypomonotone splitting; nonmonotone/weak-Minty/stochastic extragradient | `VI/`, `Prox/`, `Operator/` |
| **Sec 8** (Stochastic Optimization) | `9` (`8.10–8.12, 8.17–8.20`) | Heavy-tailed clipped SGD, MoM/geometric median, `(L₀, L₁)`-smooth clipping; `SVRG`, `SAGA`, `SARAH`, `SPIDER` in real Hilbert spaces | `Convergence.StochasticOptimization.*` |
| **Sec 14–15** (MDPs & RL) | `9 + 26` | Unbounded/weighted MDPs, average-cost/bias optimality, offline/fitted/safe RL, linear/general function approximation | `DecisionProcess.General.*` |
| **Sec 17–18** (Stochastic Games & MARL) | `16 + 24` | Non-zero-sum dynamic algorithms, correlated/CCE Markov equilibria, MARL function approximation, partial observability | `Game.Stochastic.General*`, `GeneralMAPGConvergence` |
| **Sec 26** (Cross-Field Bridges) | `17` | Remaining pairwise bridges connecting newly closed Sections `2, 3, 7, 8, 16, 20, 23, 24` | `Unification.*`, `SECTION26_BRIDGES_CHECKED.md` |

## 4. Standard Acceptance Checklist for Every Blueprint

1. **Maximal generality first:** arbitrary real normed/Banach/Hilbert spaces and arbitrary
   measurable/standard-Borel spaces unless a finite-dimensional/compact/finite hypothesis is
   mathematically essential (document the exact counterexample or theorem requirement).
2. **Reuse, don't duplicate:** build directly on existing structures (`GeneralMDP`,
   `GeneralZeroSumGame`, `GeneralMarkovGame`, `ControlledCaratheodorySystem`, `VI.IsVISolution`).
3. **Full verification gate:**
   - `lake shake --fix --force --keep-public` on all new library modules.
   - Post-shake `lake build --wfail` (0 errors, 0 warnings).
   - Per-module `lake lint -- <Module>` (1 module per invocation).
   - `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`.
   - `python3 scripts/lean_headers.py --check`, `python3 scripts/bibtex.py --check docs/references.bib`,
     `python3 scripts/check_scholarly_content.py`, and TOML `[results]` / strict `snake_case` checks.
