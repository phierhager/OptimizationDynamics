# Differential inclusions, Marchaud maps, and Filippov solutions (`3.06`–`3.08`)

This guide documents the Lean formalization deepening Section 3 entries `3.06` (Filippov solutions),
`3.07` (differential inclusion existence), and `3.08` (Marchaud maps) in
`OptimizationDynamics/Foundations/Analysis/ODE/`:

## Modules

1. **`DifferentialInclusion/SupportWeakL1.lean`**
   - Support-function calculus (`ODE.supportFun`, `le_supportFun`, `abs_supportFun_le_of_norm_le`,
     `mem_of_forall_le_supportFun`, `mem_of_forall_dense_le_supportFun`,
     `limsup_supportFun_le_of_upperHemicontinuous`, `supportFun_eq_iSup_of_castaing`,
     `aemeasurable_supportFun_of_isEffrosMeasurable`).
   - Real-valued Reverse Fatou inequality (`ODE.limsup_integral_le_integral_limsup`) for
     `L¹`-dominated sequences.
   - Sequential weak-`L¹` compactness in separable real Hilbert spaces
     (`ODE.exists_subseq_weakL1_hilbert`) via `L²` truncation, Eberlein–Šmulian reflexivity,
     Cantor diagonalization, and an `ε/3` tail estimate.

2. **`DifferentialInclusion/MeasurableNonautonomous.lean`** (`3.07`, `[aubin1984]`)
   - `ODE.IsCaratheodoryInclusionOn`: Effros-measurable time dependence, nonempty closed convex
     fibers, weakly upper-semicontinuous support function in state, and `L¹` linear growth
     `‖v‖ ≤ k t * (1 + ‖x‖)`.
   - `ODE.exists_hilbert_measurable_inclusion_solution`: finite-interval AC existence with
     exponential `L¹`-Grönwall envelope in separable real Hilbert spaces.
   - `ODE.exists_global_hilbert_measurable_inclusion_solution`: global forward continuation on
     `[a, ∞)` under `L¹_loc` linear growth.
   - `ODE.exists_measurable_nonautonomous_inclusion_solution`: finite-dimensional real normed-space
     existence under ordinary `UpperHemicontinuous` compact convex fibers (no weak-to-weak
     continuity hypothesis required).

3. **`DifferentialInclusion/MarchaudCalculus.lean`** (`3.08`, `[aubin1984]`)
   - Closure calculus for `ODE.IsMarchaudMap`: `const`, `of_continuousLinearMap`, `smul`, `add`,
     `prod`, `comp_clm`, `inter_of_isClosed_graph`.
   - `ODE.IsWeakMarchaudMap` on separable real Hilbert spaces with `const`,
     `of_continuousLinearMap`, and `ODE.IsWeakMarchaudMap.exists_global_solution`.
   - `ODE.marchaud_parameter_stability`: uniform Arzelà–Ascoli + weak-`L¹` stability under
     graph-clustering perturbations.
   - `ODE.marchaud_solution_funnel_isCompact`: nonemptiness and compactness of the Marchaud
     solution funnel in `C([a, b], E)`.

4. **`Filippov/NonautonomousMaximal.lean`** (`3.06`, `[filippov1988]`)
   - Reflexive Banach nonemptiness and weak compactness of `filippovSet`:
     `ODE.nonempty_filippovSet_of_reflexive`,
     `ODE.isCompact_toWeakSpace_filippovSet_of_reflexive`.
   - Nonautonomous essential convexification `ODE.nonautonomousFilippovSet μ f t x :=
     filippovSet μ (f t) x`: null-in-space modification invariance
     (`ODE.nonautonomousFilippovSet_congr_ae`), Tonelli support-function measurability
     (`ODE.measurable_supportFun_nonautonomousFilippovSet`), and Effros measurability via
     countable dense dual separation (`ODE.isEffrosMeasurable_nonautonomousFilippovSet`).
   - `ODE.exists_nonautonomous_filippov_solution`: global forward AC existence on `[a, ∞)` for
     jointly measurable vector fields with `L¹_loc` linear growth.
   - `ODE.IsLocalFilippovSol` and `ODE.filippov_maximal_forward_extension`: open-domain local
     existence and Zorn maximal forward continuation with compact-set escape.
   - `ODE.exists_hilbert_filippov_solution`: separable real Hilbert-space Filippov existence.

## Verification

- Test module: `OptimizationDynamicsTest/OptimalControl/InclusionsMarchaudFilippovTest.lean` exercising concrete
  time-switching inclusions (`3.07`), Marchaud closure calculus + weak Marchaud existence + funnel
  compactness (`3.08`), nonautonomous discontinuous Filippov sliding ODE + open-domain maximal
  continuation (`3.06`), and `#print axioms` on all 12 `@[main_result]` declarations.
- Bibliography: `aubin1984` (existing) and `filippov1988` (added to `docs/references.bib`).
- Literature names: 12 entries added under `[results]` in `docs/literature_names.toml`.
