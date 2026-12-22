# Governance, Taxonomy, Scope, and Assumption Ledger (`27.13`, `27.15`, `27.16`, `27.22`)

This ledger consolidates the repository-wide governance audits across P0+P1 HEAD **`c55897e`**
(`301 Checked, 26 Partial, 308 Unassessed`, `412` BibTeX entries) and companion P2 branch
**`749526e`** (`codex/p2-formalization`: `85 Checked, 136 Partial, 414 Unassessed`, `147` P2-only
Lean modules).

## 1. Taxonomy Ledger (`27.13`)

`OptimizationDynamics/Meta/Taxonomy.lean` enforces controlled vocabularies via the `@[convergence]`
attribute and the `taxonomy` environment linter (mandatory for every public theorem under
`OptimizationDynamics.Convergence`).

### Vocabulary Counts

| Vocabulary | P0 (`c55897e`) | P2 (`749526e`) | Exact Delta (`P2 − P0`) |
| --- | ---: | ---: | --- |
| `problemClasses` | `28` | `29` | `+entropicTransport` (P2 only) |
| `algorithmClasses` | `56` | `54` | `+sinkhorn` (P2); `-augmentedLagrangian`, `-admm`, `-eulerMaruyama` (P0 only) |
| `modes` | `15` | `15` | identical |

> [!IMPORTANT]
> The Batch 35 unified sync (`#453`) takes the **exact union**: `29` `problemClasses`, `57`
> `algorithmClasses`, and `15` `modes`, keeping every existing key stable for result URLs and JSON
> exports.

### Control, Policy, Decision-Process, and Game Taxonomy Keys (already active on `c55897e`)

- **Problem classes:** `discountedMDP`, `discountedStochasticGame`, `finiteMarkovChain`,
  `markovChain`, `monotone`, `stronglyMonotone`, `cocoercive`, `cohypomonotone`, `minty`,
  `weakMinty`, `strongMinty`, `linear`, `convexConcave`, `bilinear`, `regularized`, `potential`,
  `harmonic`, `finiteNormalForm`, `bayesian`, `mobiusPricing`, `transportDamping`,
  `budgetedAuction`, `oligopoly`, `convexOptimization`, `smoothOptimization`,
  `polyakLojasiewicz`, `kurdykaLojasiewicz`, `general`.
- **Control / policy / game algorithm classes:** `valueIteration`, `qValueIteration`,
  `policyEvaluation`, `policyIteration`, `markovTransition`, `feedbackIteration`, `fictitiousPlay`,
  `bestResponse`, `betterResponse`, `bandit`, `smoothBestResponse`, `eulerMaruyama`,
  `robbinsMonro`, `consensus`, `langevin`, `mirrorFlow`, `gradientFlow`,
  `acceleratedGradientFlow`, `transportDampingFlow`.
- **Recommended next taxonomy extensions (non-breaking, for post-sync follow-up):**
  1. Broaden descriptions (without renaming keys) of `discountedMDP` and
     `discountedStochasticGame` to cover measurable-state `GeneralMDP` and `GeneralZeroSumGame`
     alongside finite models.
  2. Add optional problem classes `generalMarkovGame`, `meanFieldGame`, `optimalControl`,
     `stochasticControl` and algorithm classes `policyGradient`, `naturalPolicyGradient`, `cfrPlus`,
     `mccfr`, `swapRegret`, `sinkhorn` (ported from P2) as `Convergence/` expands into those areas.
- **Convergence modes (`15`):** `totalVariation`, `wassersteinOne`, `ergodic`, `lastIterate`,
  `flowTracking`, `bestIterate`, `subsequential`, `almostSure`, `inExpectation`, `inDistribution`,
  `highProbability`, `timeUniform`, `regret`, `lowerBound`, `nonConvergence`.

## 2. Full vs Restricted Literature Statements (`27.15`)

Every library theorem under `OptimizationDynamics/` carries explicit provenance (`@[main_result]`
with `relation := exact | adapted | specializes | generalizes`, or `@[folklore]`). The
`provenance` linter enforces that every `adapted` theorem documents its exact difference from the
cited source (`[bibkey]` + lowercase `"differs from"`).

### Provenance Distribution (`c55897e`)

| Tag / Relation | Count | Meaning |
| --- | ---: | --- |
| `@[main_result]` | `2258` | Headline provenance-tracked results |
| `@[convergence]` | `753` | Classified convergence theorems in `Convergence/` / `LowerBound/` |
| `@[complexity]` | `22` | Oracle/iteration complexity results |
| `@[folklore]` | `759` | Standard/helper results not attributed as a single-source headline |
| `relation := exact` | `146` | Statement matches the cited source without added restrictions |
| `relation := adapted` | `1304` | Statement differs in model, API, space, or phrasing (explained in docstring) |
| `relation := specializes` | `139` | More restrictive hypotheses than the cited source |
| `relation := generalizes` | `133` | Strictly weaker hypotheses or broader space than the cited source |

*(Note: `2` regex hits for `relation := r` correspond to prose examples inside docstrings/comments.)*

### Quantitative Prevalence of Restrictive Hypotheses (`c55897e`)

| Typeclass / Type | Files containing it | Total occurrences | Typical reason / status |
| --- | ---: | ---: | --- |
| `FiniteDimensional` | `86` | `219` | Legitimately required for Alexandrov/Crandall–Ishii, Brouwer/Kakutani in `ℝ^d`, finite-dim ODE compactness; absent in Banach VI, relaxed/Carathéodory ODE, and Hilbert prox layers |
| `EuclideanSpace` | `55` | `442` | Concrete `ℝ^d` witnesses, matrix/skew-rotation counterexamples, and finite-dim PDE/SDE coordinates |
| `Fintype` | `283` | `3412` | Finite games, finite action sets, finite player sets `ι`, finite-sum optimization, and finite-state baselines |
| `CompactSpace` | `54` | `140` | Compact metric action spaces in measurable games/MDPs, compact Young-measure spaces (Prokhorov) |
| `StandardBorelSpace` | `33` | `83` | Required for Mathlib `condDistrib` disintegration, Bayesian beliefs, and Kuratowski–Ryll-Nardzewski selection |
| `SeparableSpace` | `25` | `42` | Needed for Giry-to-Borel σ-algebra equality, measurable selection, and `MeasurableAdd₂` on Banach spaces |

### Representative Finite/Restricted vs General Counterparts

| Domain | Restricted / Finite Module | General Counterpart |
| --- | --- | --- |
| Markov chains | `Probability.FiniteMarkovKernel`, `FiniteInvariant`, `FinitePoisson` | `Convergence.MarkovChain.HarrisMixing`, `HarrisErgodic`, `HarrisWasserstein` |
| Discounted MDPs | `DecisionProcess.Finite.{Basic,OccupancyPolicy,HistoryOptimality}` | `DecisionProcess.General.{Basic,Bellman,LinearProgramming,PolicyGradient}` |
| Zero-sum stochastic games | `Game.Stochastic.{ZeroSum,History,Approximate}` | `Game.Stochastic.{ZeroSumGeneral,ZeroSumGeneralValue,ZeroSumGeneralApprox}` |
| General-sum Markov games | `Game.Stochastic.{Basic,StateDependent,StateDependentExistence}` | `Game.Stochastic.{GeneralMarkovGame,BestResponseNash,GeneralMPEExistence}` |
| Optimal control | `OptimalControl.FiniteHorizon`, `LQR` | `OptimalControl.{GeneralSystem,AdmissibleTrajectories,ConstrainedViability,Relaxed}` |
| Mean-field games | `Game.MeanField.{FiniteOccupancy,FiniteExistence,FiniteHistory}` | P2 `749526e`: `Game.MeanField.{ContinuousStateMFG,GeneralCommonNoiseMFG,GeneralMasterEquation}` |

## 3. Assumptions Not Yet Discharged by Existing APIs (`27.16`)

### Remaining `Partial` Roadmap Items (`26` on `c55897e`)

| Items | Status / Exact Undischarged Assumptions |
| --- | --- |
| `13.05`, `13.06` | Local-in-time/explosive maximal Carathéodory ODEs with blow-up alternative and Fréchet dependence on `(x₀, u)`; general Banach impulsive/BV/measure-valued open-loop controls. |
| `16.07`–`16.09` | Relaxed Young-measure SDE control tightness/chattering (`16.07`); Markovian feedback realization and Borel selection (`16.08`); continuous-time stochastic DPP semigroup equality (`16.09`). |
| `16.12` | `MultidimViscosity.lean` (`94180bf`) proves smooth-pair Taylor/local-max Ishii and backward-parabolic variable-doubling comparison, **assuming** the Alexandrov–Jensen matrix pairing `HasParabolicIshii` and Perron existence (discharged in finite dimension `MultiState d` in follow-up). |
| `16.13` | Multidimensional smooth and nonsmooth viscosity stochastic verification for `IsMultiSDESolution`. |
| `16.14` | Peng's second-order multidimensional stochastic maximum principle (spike variations + `(p, q)` adjoint BSDEs). |
| `16.15`–`16.17` | Full multidimensional predictable `L²` BSDE/FBSDE existence beyond current contraction regimes and linear stochastic adjoint duality. |
| `20.05`–`20.10` | **Completed on P2 (`749526e`)** (`23/23 Checked`); pending Batch 35 unified sync into `codex/p0-p1-p2-formalization`. |
| `27.01`–`27.03` | Automated cross-module duplicate-definition checker (`scripts/check_duplication.py`) and unified upstream dependency audit across `P0+P1+P2` (parallel Wave 16 assignment). |
| `27.13`, `27.15`, `27.16`, `27.18`, `27.20`, `27.22` | **Completed in this branch** (`docs/guides/DOMAIN_IMPORT_GUIDES.md`, `docs/FORMALIZATION_BLUEPRINTS.md`, `docs/guides/GOVERNANCE_AND_ASSUMPTION_LEDGER.md`). |

### Cross-API Mathematical Assumptions Still Explicitly Hypothesized

- **Discounted MDPs & stochastic games:** uniform cost boundedness (`bounded_cost`) and strict
  discounting (`discount < 1`) are required outside `WeightedBellman.lean` and finite-horizon
  undiscounted `ZeroSumGeneralApprox.lean`.
- **Action spaces in measurable MDPs/games:** `PolishSpace A` / `CompactSpace A` + `BorelSpace A`
  is required for Kuratowski–Ryll-Nardzewski / Measurable Berge selection and Prokhorov compactness
  of `ProbabilityMeasure A`.
- **POMDP Bayesian filtering (`ControlledObservation`, `ObservationModel`):** `StandardBorelSpace S`
  and `Nonempty S` are required for Mathlib's `condDistrib` disintegration of the latent state law.
- **Multi-player stochastic games (`GeneralPolicyGradient`, `GeneralMAPGConvergence`):** finite
  player set `I` (`Fintype I`); continuum-player limits live in `Game.MeanField.*`.
- **Non-separable Banach measurability:** `Measurable.add` for `IsOpenLoopAdmissible` requires
  `[MeasurableAdd₂ U]` (automatic under `[BorelSpace U] [SecondCountableTopology U]`).

## 4. Axiom Audits and Statement-Pinning Ledger (`27.22`)

### Pinned Toolchain & External Dependencies (`lean-toolchain`, `lakefile.lean`)

| Component | Exact Pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.34.1` |
| `mathlib4` | `https://github.com/leanprover-community/mathlib4.git` @ `v4.34.1` |
| `fixed-point-theorems-lean4` | `https://github.com/harfe/fixed-point-theorems-lean4.git` @ `d9c3aba7340f21a13df59c61d92bfe9622e40da2` |
| Library options | `autoImplicit := false`, `relaxedAutoImplicit := false`, `maxSynthPendingDepth := 3`, `weak.linter.mathlibStandardSet := true`, `weak.linter.style.longFile := 1500` |

### Automated Audit & Pinning Artifacts (`c55897e`)

| Artifact / Tool | Current Scale (`c55897e`) | Purpose |
| --- | --- | --- |
| `lake exe audit` (`scripts/Audit.lean`) | Every declaration in `OptimizationDynamics` & `FixedPointTheorems` | Verifies axioms ⊆ `{propext, Classical.choice, Quot.sound}` (rejects `sorry`, `admit`, `native_decide`, custom axioms) |
| `OptimizationDynamicsTest/pinned.txt` | `2565` pinned entries (`2721` lines) | Locked headline theorem signatures checked against drift |
| `OptimizationDynamicsTest/Pinned/*.lean` | `65` generated Lean files | `#guard_msgs` statement-pinning regression checks |
| `docs/CITATIONS.md` | `3143` lines | Generated provenance table (`scripts/check_citations.py`) |
| `docs/LITERATURE_NAMES.md` | `2391` lines | Generated human-readable titles synced with `docs/literature_names.toml` |
| `docs/RESULTS_MATRIX.md` | `947` lines | Generated `problemClass × algorithmClass` matrix |
| `docs/RESULT_REGISTRY.md` | `282` lines | Persistent citable result-registry documentation |
| `docs/references.bib` | `412` entries | Canonical sorted bibliography (`scripts/bibtex.py --check`) |

### Standard Verification Commands

```bash
lake build --wfail
lake lint -- OptimizationDynamics.All
lake exe audit
python3 scripts/lean_headers.py --check
python3 scripts/bibtex.py --check docs/references.bib
python3 scripts/check_scholarly_content.py
python3 scripts/check_citations.py --check
python3 scripts/pin_statements.py --check
python3 scripts/result_registry.py validate --verify
```

All `2258` `@[main_result]` declarations and `753` `@[convergence]` declarations are kept
continuously free of `sorry`, `admit`, custom axioms, `implemented_by`, `unsafe`, and
`native_decide`, and are verified on every integration batch via `scripts/check_all.sh`.
