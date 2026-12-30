# OptimizationDynamics — Verified Literature Formalization Audit

**Baseline:** `main` @ `2cfec3a` · **Lean toolchain:** `leanprover/lean4:v4.34.1` · **Files:** `1,447` `.lean` files (`23` subdirectories = `1,438` files + `9` top-level files) · **BibTeX:** `526` entries in `docs/references.bib`.

> [!NOTE]
> **Soundness baseline verified (zero cheating):**
> `sorry` = 0 · `axiom` decls = 0 · `admit` tactic = 0 (24 English docstring matches) · `native_decide` = 0 · `sorryAx` = 0 · `partial` = 0 · `unsafe` / `@[implemented_by]` / `@[extern]` = 0 (1 docstring `"unsafe threshold"` match).
>
> **Important calibration note:** `docs/RESEARCH_PROGRAM.md` marks `635/635` items `Checked` under its own numbering, which includes narrower 1D, finite-dimensional, or hypothesized statements than the full literature scope below. The matrix grades strictly against the full literature targets in the roadmap.

---

## 1. Exact Repository Inventory (Zero Blind Spots)

All 23 subdirectories under `OptimizationDynamics/` plus 9 top-level `.lean` files:

| Directory | Files | Directory | Files | Directory | Files |
| --- | ---: | --- | ---: | --- | ---: |
| `Convergence/` | 300 | `Geometry/` | 28 | `Systems/` | 11 |
| `Foundations/` | 294 | `Prox/` | 26 | `Unification/` | 10 |
| `Game/` | 167 | `Operator/` | 23 | `Distributed/` | 9 |
| `Dynamics/` | 154 | `PDE/` | 23 | `Sequences/` | 8 |
| `OptimalControl/` | 130 | `Transport/` | 21 | `Oracle/` | 2 |
| `Probability/` | 100 | `Convex/` | 16 | `Meta/` | 2 |
| `DecisionProcess/` | 41 | `Complexity/` | 14 | *Top-level `.lean`* | 9 |
| `VI/` | 34 | `LowerBound/` | 14 | | |
| | | `Nonconvex/` | 11 | **Total** | **1,447** |

Note: `docs/FORMATHLIB_UPSTREAM_STAGING.md:58` has a minor stale count (`299` vs actual `294` files in `Foundations/`). Zero hits in the repo for `Resource Frontier`, `Shuktas`, `\bATG\b`, or `1509.02505`.

---

## 2. Unified 22-Section Coverage Matrix

| Sec | Area | Checked | Partial | Missing | Key Scope Caveat |
| --- | --- | --- | --- | --- | --- |
| 1 | PDE-constrained opt | Linear & 1D semilinear adjoints / reduced grads | Existence, `C¹` control-to-state, Radon state KKT, 1D `P1` FEM, ODE bang-bang | Reduced Hessians / SSC (Casas), `n ≥ 2` state KKT & FEM, PDE sparse / bang-bang, SQP / multigrid | Concrete FEM & Radon state KKT are **1D only**; bang-bang is **ODE only** |
| 2 | Functional analysis & PDE | Lax–Milgram, Minty–Browder, Crandall–Liggett, weak compactness, weak elliptic/para/wave | `BoxH1`/`BoxH1Zero`, 1D `H²`/Rellich, `C₀`-semigroup stability (Gearhart–Prüss) | **Aubin–Lions**, **Hille–Yosida / Lumer–Phillips**, `n ≥ 2` `H²`/Schauder, maximal reg., Navier–Stokes, SPDEs | Multi-D Sobolev embeddings, Rellich, and `H²` regularity absent |
| 3 | Deterministic optimal control | Basic PMP, needle var., Filippov–Cesari, DPP, relaxed/chattering, LTI ctrl/bang-bang | Constrained/endpoint PMP, transversality, Clarke sufficiency | Geometric control (Lie/Chow–Rashevskii, Sussmann, Agrachev–Sachkov) | `endpoint_constrained_pmp_nonconvex` assumes `hneedle`/`hstab`; LTI Kalman is finite-dim |
| 4 | Hamilton–Jacobi–Bellman | Hilbert DPP, classical HJB verif., Bellman–Pontryagin equiv. | Comparison/uniqueness, stability, Perron, Hopf–Lax, Barles–Souganidis, semiconcavity | Weak KAM (Fathi), multi-D HJB scheme conv., nonsmooth det. verif. | Comparison is **finite-dim bounded UC**; Perron & Barles–Souganidis are **1D**; Hopf–Lax doesn't prove PDE |
| 5 | Differential games | Isaacs cond., open-loop Nash/saddle, LQ/coupled Riccati, pursuit–evasion | `V±` values, EK nonanticipative, HJI viscosity/verif., stoch. DG/Isaacs | Krasovskii–Subbotin, Bressan, viability reachability, Buckdahn–Li FBSDE | HJI comparison is **classical `C¹`**; `coupled_hj_verification_feedback_nash` uses open-loop deviations |
| 6 | Stochastic optimal control | Controlled SDE/jump/Girsanov, BSDE/FBSDE*, multidim DPP/Ishii/Perron, relaxed, ergodic | Peng SMP, viscosity verif., measurable sel., reachability, optimal stopping | Continuous Soner–Touzi target, reflected BSDE, Kushner–Dupuis, Nutz | \*BSDE/FBSDE/SMP depend on **unproved `HasMartingaleRepresentation` / `HasMultiMRT`**; reachability is discrete `ℕ` |
| 7 | Stochastic games | Discounted Shapley, Fink–Takahashi MPE, CE/CCE/MPG | Average-payoff / vanishing discount (assumes Poisson / bounded rel. vals) | Bewley–Kohlberg, Mertens–Neyman, Tauberian, absorbing, Aumann–Maschler, Ziliotto/Vigeral, HMZ | Zero asymptotic / uniform value theory or incomplete-info dynamic games |
| 8 | Mean-field games | LL monotonicity, discrete/compact-Polish eq., potential MFG, Sznitman chaos | Coupled HJB–FP (LQ / Cole–Hopf), **CDLL Master Eq.**, common noise | General HJB–FP / stationary existence, nonpotential, major–minor, Lacker/Fischer, Achdou–CD | `IsMasterEquationSolution` (`GeneralMasterEquation.lean:261–281`) leaves `hessTr` unconstrained; `master_equation_uniqueness_of_monotone` wraps `IsCoupledHJBFokkerPlanck`; **0** `N`-player master-eq. convergence |
| 9 | MFC & measure opt | McKean–Vlasov, 1st-order Hilbert–Lions, Kantorovich/Brenier/disp. conv., measure control, entropic OT / Sinkhorn / Schrödinger | Continuity eq., Fokker–Planck, JKO step, potential/interaction WGF | **Full JKO → FP**, Benamou–Brenier, Otto calculus, **`D²_{μμ}` Lions deriv.**, measure-space HJB | No Wasserstein `P₂(ℝ^d)` HJB viscosity theory |
| 10 | VIs & equilibrium problems | Stampacchia/Minty/Browder, Lions–Stampacchia, pseudomonotone, GNE, LCP/NCP/MCP, error bounds, EG/FBF/HPE, evol./stoch. VIs | QVIs (no Aussel–Dutta), gap fns, Mosco, Harker–Pang, Konnov | Obstacle/free-boundary (Kinderlehrer–Stampacchia), Blum–Oettli `EP(f,K)`, Moudafi hierarchical VIs | `Popov/Projected` uses `[ProperSpace H]`; matrix LCP/box MCP/FB finite-dim |
| 11 | Variational analysis | Clarke, Ekeland, Robinson–Ursescu / Dontchev–Rockafellar, metric reg., epi/Mosco (incl. Attouch proj./MY) | Borwein–Preiss (Hilbert), KL uniform/rates, weak-\* limiting calculus, Drusvyatskiy–Lewis | Subdiff. graphical Attouch, Painlevé–Kuratowski, Dal Maso/Braides Γ-conv., `∂²φ`, prox-regularity, tilt stability | Full coderivative iff & `clarkeJacobian` are **finite-dim**; no semialgebraic KL |
| 12 | Nonlinear control & stability | Lyapunov, LaSalle, direct ISS, hybrid (Goebel–Sanfelice–Teel), LTI passivity/dissipativity | Converse Lyapunov (exp. only), small-gain (linear `L²`), safety inv. (fixed ctrl) | Contraction (Lohmiller–Slotine), incr. stab. (Angeli), Artstein CLF, Brockett, Ames CBF synthesis | No nonlinear ISS small-gain or asymptotic/ISS converse Lyapunov |
| 13 | Robust & MPC | Discrete recursive feas./terminal CLF, linear tube/RPI MPC, LMIs/IQCs | `L₂`-gain/KYP BRL analysis | DGKF two-Riccati `H_∞` synthesis, economic MPC, explicit/hybrid MPC, RTI | MPC is discrete-time; tube MPC is discrete linear additive |
| 14 | Inf-dim & PDE control | — | Bounded-operator Hilbert ARE (`RiccatiOperators.lean`) | Exact/approx/null PDE controllability, observability/admissibility, Carleman, HUM, spectral ineq., backstepping, Prieur | Controllability/observability exist **only for finite-dim bounded LTI**; 0 unbounded Riccati |
| 15 | Hyperbolic conservation laws | — | Adjacent linear wave & 1D singular transport-damping only | Kružkov entropy, Riemann/shocks, BV/`L¹`-stability, wave-front tracking, discont. optimal control | Zero nonlinear conservation-law theory |
| 16 | Stochastic analysis & SPDEs | Finite-dim Itô, Girsanov (bdd drift), strong SDE, stoch. stability | Doob `L²`/martingales, Prokhorov law tightness | **Brownian MRT (assumed!)**, Novikov/Kazamaki, path-space `C`/`D` tightness, Stroock–Varadhan, SPDEs, rough paths | Finite-dim `MultiState d` only; `HasMartingaleRepresentation` / `HasMultiMRT` unproved |
| 17 | Numerical PDEs | Céa's lemma, 1D+1D Barles–Souganidis, abstract splitting | 1D uniform `P1` FEM (`O(h)`/`O(h²)`) | Multi-D FEM, Babuška–Brezzi inf-sup/mixed, a posteriori/adaptive (Dörfler), Thomée parabolic, symplectic, num. VIs | Concrete FEM & monotone grid conv. are **1D space only** |
| 18 | PDE opt algorithms | Abstract / 1D `P1` mesh-indep. PG | Smooth Banach/Hilbert Newton, TR/cubic, finite-dim BFGS | Ulbrich SSN, PDAS, Newton–Krylov, reduced SQP/inexact adjoints, saddle-point precond., multigrid, sparse PDE opt | No function-space SSN or PDE linear-solver theory |
| 19 | Inverse problems | — | Tangential Tikhonov selection for VEs only | Ill-posed `Kx=y^δ`, source cond., Morozov discrepancy, Bregman reg., Bayesian inverse (Stuart) | Entirely missing as a dedicated domain |
| 20 | Shape & topology opt | — | 1D interval shape, box pullback material deriv., `L^∞` density deriv., 1D `H`-conv. | General Hadamard boundary formula, topological deriv., multi-D `H`/`G`-conv., Modica–Mortola Γ-conv. | No general domains, perimeter/BV compactness, or phase-field |
| 21 | MDPs & RL | Bellman contraction, measurable opt. policies, PI/MPI, LP duality, PG/NPG (`Fintype A`), SA/APT | Average-cost (Doeblin), CMDP (disc./bdd), tabular Q-learning/SARSA, actor–critic (`hF₁_bar_mono`) | Blackwell-opt., Feinberg multichain avg.-cost, end-to-end Markovian Q/AC, Borkar–Meyn stability | `QLearning` assumes martingale-diff/`hrec`; `TwoTimescaleAC` assumes strong monotonicity |
| 22 | Game learning & eq. dynamics | Nash, Rosen, GNE/QVI, Glicksberg, Harsanyi, potential, replicator, CE/RM/CFR+, no-regret, monotone | Last-iterate (Popov/strong-Minty), PoA/PoS/VCG | **OMWU** last-iterate (bilinear simplex), strict-saddle avoidance, PPAD/Lemke–Howson/AGT complexity | Strongest non-PDE area in the repo alongside Sec 10 |

---

## 3. Section 23 — Priority Flagship Books (`docs/references.bib` Check)

Checked directly against full BibTeX entries in `docs/references.bib` (526 entries):

| # | Authors & Book | `references.bib` Status | Lean Coverage |
| ---: | --- | --- | --- |
| 1 | Bressan & Piccoli — *Intro to Math. Theory of Control* | **Absent** | Partial (Sec 3 basic PMP/Filippov) |
| 2 | Tröltzsch — *Optimal Control of PDEs* | **Absent** | Partial (linear/1D semilinear; no SSC/multi-D) |
| 3 | Fleming & Soner — *Controlled Markov Processes & Viscosity Solutions* | **Absent** (only `flemingrishel1975`) | Partial (finite-dim/1D viscosity & stoch. DPP) |
| 4 | Cardaliaguet et al. — *Master Equation & Convergence in MFGs* (`arXiv:1509.02505`) | **Absent** (only `cardaliaguet2017`) | **Early Partial** (major gaps: `hessTr`, `D²_{μμ}`, `N`-player conv.) |
| 5 | Carmona & Delarue — *Probabilistic Theory of MFGs I–II* | **Present** (`carmona2018`, `carmonadelarue2018`) | Partial (no master eq., no MRT proof) |
| 6 | Neyman & Sorin — *Stochastic Games & Applications* | **Absent** (`benaim2005` mentions Sorin only) | Partial (discounted/Fink; no uniform/asymptotic) |
| 7 | Başar & Olsder — *Dynamic Noncooperative Game Theory* | **Absent** | Partial (open-loop/LQ/Riccati) |
| 8 | Rockafellar & Wets — *Variational Analysis* | **Absent** (`rockafellar1970`/`1970b`/`1976` only) | Partial (no Painlevé–Kuratowski/prox-reg./subdiff. Attouch) |
| 9 | Facchinei & Pang — *Finite-Dim VIs & Complementarity* | **Present** (`facchinei2004`, `facchinei2007`) | Checked / strong (Sec 10) |
| 10 | Hinze et al. — *Optimization with PDE Constraints* | **Absent** | Partial (linear/1D only) |
| 11 | Bardi & Capuzzo-Dolcetta — *Optimal Control & Viscosity Solutions* | **Present** (`bardi1997`) | Partial (finite-dim/1D) |
| 12 | Yong & Zhou — *Stochastic Controls* | **Present** (`yongzhou1999`, `maprotteryong1994`, `zhou1997`) | Partial (MRT assumed) |
| 13 | Bressan — *Hyperbolic Systems of Conservation Laws* | **Absent** | **Missing** |
| 14 | Ambrosio, Gigli & Savaré — *Gradient Flows* | **Present** (`ambrosio2008`) | Partial (no full JKO → FP) |
| 15 | Villani — *Optimal Transport: Old and New* | **Present** (`villani2009`) | Partial (no Benamou–Brenier / Otto) |
| 16 | Tucsnak & Weiss — *Observation & Control for Operator Semigroups* | **Absent** | **Missing** |
| 17 | Coron — *Control and Nonlinearity* | **Absent** | **Missing** |
| 18 | Puterman — *Markov Decision Processes* | **Present** (`puterman1994`) | Checked (discounted) / Partial (avg.-cost Doeblin) |
| 19 | Khalil — *Nonlinear Systems* | **Present** (`khalil2002`) | Partial (exp. converse only) |
| 20 | Dontchev & Rockafellar — *Implicit Functions & Solution Mappings* | **Absent** | Partial (`robinson_strong_regularity_vi` present) |
| 21 | Goebel, Sanfelice & Teel — *Hybrid Dynamical Systems* | **Present** (`goebel2012`) | Checked (Sec 12) |
| 22 | Aubin — *Viability Theory* | **Present** (`aubin1984`) | Partial (no differential-game viability reachability) |
| 23 | Rawlings, Mayne & Diehl — *Model Predictive Control* | **Absent** | Partial (discrete linear tube MPC) |
| 24 | Evans — *Partial Differential Equations* | **Present** (`evans2010`) | Partial (no multi-D `H²`/Rellich/Aubin–Lions) |
| 25 | Da Prato & Zabczyk — *Stochastic Equations in Infinite Dimensions* | **Absent** | **Missing** |

*(Also verified: `blum` in `references.bib` is `blum1954`/`blum2007`, not Blum–Oettli; `dafermos` is network equilibrium, not conservation laws.)*

---

## 4. Sections 24 & 25 — Architecture & Layer Mapping

### Keep Existing 23-Directory Layout (Do Not Rename to 30 Top-Level Dirs)
`DESIGN.md` freezes the baseline & 8 topic imports, `scripts/check_imports.py` hard-codes `FOUNDATION_AREAS` / `OPT_IN_AREAS`, `scripts/layer_build.py` pins `Foundations.*` / `Meta.*` to `L0`, and `registry/catalogue.json.gz` + `pinned.txt` bind 4,536/4,686 permanent `ODR-…` entries. Also `PDE/` cannot import `Game/`.

Nest new modules inside the existing layout:
- **Foundations / Sobolev / Analysis** → `Foundations/Analysis/Sobolev/`, `Foundations/Analysis/Semigroups/` (`L0`, zero upward imports, Mathlib-staging clean)
- **Stochastic Analysis / MRT** → `Foundations/Probability/Ito/` (`L0`)
- **VI / Variational Analysis / Γ-conv / Inf-Sup** → `Operator/`, `Prox/`, `VI/` (`FOUNDATION_AREAS`)
- **PDEs / Multi-D HJB / Conservation Laws / Numerical PDE** → `PDE/Elliptic/`, `PDE/Parabolic/`, `PDE/Hyperbolic/`, `PDE/ConservationLaws/`, `PDE/Viscosity/`, `PDE/HamiltonJacobi/` (cannot import `Game`/`Convergence`/`LowerBound`)
- **Control / Geometric / Inf-Dim / Inverse / Shape / Robust / MPC** → `OptimalControl/`, `Systems/`
- **Games / Master Eq. / Differential & Stochastic Games / Eq. Dynamics** → `Game/MeanField/`, `Game/Differential/`, `Game/Stochastic/`, `Game/Learning/` (`OPT_IN_AREAS`)
- **OT / MFC** → `Transport/`
- **RL / SA / Convergence** → `DecisionProcess/`, `Dynamics/`, `Convergence/`

### Section 25 (5-Layer Roadmap) vs Existing CI Build DAG (`scripts/layer_build.py`)
Already enforced as a 5-layer build DAG: `L0-foundations` (296) → `L1-core` (256) → `L2-mid` (349) → `L3-upper` (323) → `L4-top` (224). Map Roadmap Layers 1–5 directly onto `L0–L4` + `scripts/check_imports.py` rather than introducing parallel build scripts.

---

## 5. Dependency-Ordered Formalization Roadmap (Phases 1–3)

### Phase 1 — Close Hidden Hypothesis Gaps & High-Fanout Foundations
1. **Brownian Martingale Representation Theorem** (`Foundations/Probability/Ito/`): prove `HasMartingaleRepresentation` (`BSDE.lean:566`) and `HasMultiMRT` (`MultiItoProduct.lean:219`). Immediately discharges an assumed predicate across 6+ BSDE/FBSDE/SMP files (critical dependency for CDLL master equation & Buckdahn–Li).
2. **Hille–Yosida / Lumer–Phillips Generation + Aubin–Lions Compactness** (`Foundations/Analysis/`, `Dynamics/`): unlocks unbounded `C₀`-semigroup Riccati, PDE controllability/observability (Sec 14), nonlinear evolution PDEs, and Da Prato–Zabczyk SPDEs.
3. **Babuška–Brezzi Inf-Sup Stability + Painlevé–Kuratowski / Subdiff. Attouch & Dal Maso Γ-Convergence** (`Operator/`, `Prox/`): unlocks mixed FEM (Sec 17), saddle-point preconditioning (Sec 18), Modica–Mortola (Sec 20), and parametric stability (Sec 11).
4. **Multidimensional First-Order HJB Viscosity Package** (`PDE/Viscosity/`, `PDE/HamiltonJacobi/`): lift Perron, unbounded comparison, and Barles–Souganidis beyond 1D/bounded-UC; prove Hopf–Lax solves `u_t + H(Du) = 0`.
5. **Borkar–Meyn Stability & End-to-End Markovian Q-Learning / Actor–Critic** (`Convergence/RL/`): remove `hrec`, martingale-diff `ξ`, and `hF₁_bar_mono` assumptions.

### Phase 2 — Core Infinite-Dimensional, Nonlinear & Game-Theoretic Theorems
6. **Multidimensional Sobolev Embeddings, Rellich–Kondrachov & `H²` Elliptic Regularity** (`PDE/Elliptic/`): unlocks `n ≥ 2` Casas pointwise state-constrained KKT, `C²` semilinear Nemytskii, `n ≥ 2` `P1` FEM `O(h²)` Aubin–Nitsche, and multi-D shape/topology opt.
7. **CDLL Master Equation (`arXiv:1509.02505`)** (`Game/MeanField/`):
   - (a) Define second-order Hilbert–Lions derivative `D²_{μμ}` (`HilbertLions.lean`).
   - (b) Add `hessTr_eq` consistency field to `IsMasterEquationSolution` (`GeneralMasterEquation.lean`).
   - (c) Combine Phase 1 #1 (proved MRT) + `MultiFBSDEContinuation` + `CoupledHJBFokkerPlanck` + `MultidimParabolicComparison` for general nonlinear HJB–FP existence & linearized FBSDE master-eq. well-posedness.
   - (d) Connect to `ContinuousPropagationOfChaos` for `O(1/N)` `N`-player Nash → master equation convergence.
8. **Inf-Dim Observability–Controllability Duality, HUM & Unbounded Riccati** (`OptimalControl/`, `PDE/`).
9. **End-to-End Nonconvex Endpoint/State-Constrained PMP, Mordukhovich Coderivative Calculus + `∂²φ` + Prox-Regularity / Tilt Stability, and Semismooth Newton / PDAS in `Lᵖ`**.
10. **HJI / Stochastic Isaacs Viscosity Comparison + Elliott–Kalton / Fleming–Souganidis DPP (`V⁻ = V⁺`)** and **Full JKO → Fokker–Planck Limit + Benamou–Brenier Dynamic OT**.

### Phase 3 — Frontier Literature Expansions
11. Second-order sufficient conditions (SSC) & reduced Hessian for semilinear PDE control (depends on #6).
12. CDLL `N`-player convergence completion, general common-noise existence, & measure-space HJB (Pham–Wei / Gangbo–Święch; depends on #7).
13. Bewley–Kohlberg asymptotic value, Mertens–Neyman uniform value, & Tauberian theorem.
14. Nonlinear contraction, ISS converse/small-gain, Artstein/Sontag CLFs, Brockett obstruction, Ames CBFs, DGKF `H_∞` synthesis, economic & RTI MPC.
15. 1D scalar conservation laws (Kružkov / Riemann / `L¹`-contraction), Tikhonov/Morozov inverse problems, Blum–Oettli `EP(f,K)` & D-gap, OMWU last-iterate & strict-saddle avoidance, general Feinberg average-cost MDPs, and Lebeau–Robbiano heat null-controllability / Carleman estimates.

---

## 6. Isolation & Integration Boundary (Coexistence with Resource Frontier)

- **Branch naming:** create dedicated literature branches such as `codex/lit-foundations-<topic>` from `main` (`2cfec3a`). Never modify or overlap the Resource Frontier branch.
- **Disjoint module ownership:**
  - **Our scope:** `Foundations/` (pure upstreamable additions), `PDE/`, `Operator/`, `Prox/`, `VI/`, `OptimalControl/`, `Systems/`, `Game/{MeanField,Differential,Stochastic,Learning}/`, `DecisionProcess/`, `Transport/`, `Dynamics/{Lyapunov,GridApproximation,StochasticApproximation}/`, `Convergence/{RL,OptimalControl,GridApproximation,Splitting,Extragradient}/`.
  - **Hands off:** `Complexity/`, `LowerBound/`, `Oracle/`, and any Shuktas / ATG / resource-aware complexity modules.
  - **Shared hotspots (minimize churn):** `OptimizationDynamics.lean`, `OptimizationDynamics/All.lean`, `registry/catalogue.json.gz` (run `result_registry.py sync` right before merge to avoid rebase conflicts).
- **Safest downstream exports for Resource Frontier:** pure `L0` / `FOUNDATION_AREAS` defs & lemmas with no upward leakage — `Foundations/Analysis/` (Hille–Yosida, Aubin–Lions, Sobolev/Rellich), `Foundations/Probability/Ito/` (proved MRT), `Operator/`/`Prox/`/`VI/` (Babuška–Brezzi, Attouch, Γ-convergence, coderivatives/`∂²φ`, tilt stability), `PDE/Viscosity/` (multi-D HJB / Hopf–Lax), and `Game/MeanField/HilbertLions.lean` (`D²_{μμ}`).

---

## 7. Operational Readiness Checklist

- **Environment:** 4 CPUs, 15 GiB RAM free, 85 GiB disk free (ample headroom). `elan`, `lean`, `lake`, `.lake/`, and `~/.cache/mathlib/` are **not yet installed**.
- **Setup steps before compiling any Lean code:**
  1. Install `elan` (pulls pinned `leanprover/lean4:v4.34.1`).
  2. Create Python `.venv` and run `pip install -r requirements-dev.txt`.
  3. Run `lake exe cache get` to hydrate Mathlib cache.
  4. Branch off `main` (`2cfec3a`), e.g. `codex/lit-foundations-<topic>`.
- **Section 26 Policy & CI Gates (per PR):**
  - Apache-2.0 SPDX header (`scripts/lean_headers.py`) + `module` line + narrow imports obeying `scripts/check_imports.py` (`autoImplicit=false`, `maxSynthPendingDepth=3`, `--wfail`).
  - Canonical `docs/references.bib` (`scripts/bibtex.py`: lowercase key, capitalized `@Article`, mandatory `doi`/`eprint`/`url`, no unused keys) + `docs/literature_names.toml`; zero session/AI prose (`scripts/check_scholarly_content.py`).
  - No broken relative `.lean` links in docstrings (`doc-gen4`); no duplicate FQNs (`scripts/check_duplication.py --check`).
  - Run: `python scripts/check_imports.py --write` → `lake build --wfail` + `+OptimizationDynamics.All OptimizationDynamicsExamples OptimizationDynamicsTest` → `lake lint -- OptimizationDynamics.All` → `lake shake` (touched modules) → `lake exe audit` (only `propext`, `Classical.choice`, `Quot.sound`) → `docs/GettingStarted.lean` → `python scripts/check_citations.py --write` → `python scripts/pin_statements.py` → commit Lean sources → `python scripts/result_registry.py sync` → `bash scripts/check_all.sh` → `python scripts/layer_build.py check` → `python scripts/audit_formathlib_upstream.py --check`.
  - Post-merge on `main`: `kernel-check.yml` (`leanchecker` + `nanoda_bin`) and `publication.yml` (`doc-gen4` API + site).
