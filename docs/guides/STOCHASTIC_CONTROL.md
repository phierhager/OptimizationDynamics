# Stochastic Differential Inclusions and Stochastic Optimal Control

This guide documents the Lean formalization of **Section 4.22** (stochastic differential inclusions) and **Section 16** (`16.01`–`16.17`, stochastic optimal control, HJB/viscosity equations, BSDEs/FBSDEs, and the Pontryagin stochastic maximum principle) on the library's continuous-path Wiener space `C(ℝ≥0, ℝ)` (`wienerMeasure`, `wienerFiltration`).

## Modules Added

| Topic | Module | Summary |
| :--- | :--- | :--- |
| `4.22` | `OptimizationDynamics.Probability.StochasticInclusion` | Strong Lipschitz SDI existence/non-uniqueness, Marchaud closed-graph Euler–Maruyama approximations, and predictable Filippov control recovery |
| `16.01`–`16.03` | `OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl` | Controlled stochastic processes, adapted/predictable/progressive filtrations, right-continuous progressive measurability, and `WienerAdmissibleControl` |
| `16.04`, `16.05`, `16.08` | `OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE` | Random/controlled Picard–Volterra SDE existence & pathwise uniqueness, affine continuous linear control-to-state operators, strong vs. weak formulations, and Lipschitz Markovian feedback controls |
| `16.06`, `16.07` | `OptimizationDynamics.OptimalControl.Stochastic.RelaxedAndExistence` | Constrained LQ stochastic control existence & variational optimality, measurable Bellman feedback selectors, relaxed kernel controls, Dirac embedding, and Aumann–Richter drift purification |
| `16.10`–`16.12` | `OptimizationDynamics.OptimalControl.Stochastic.GeneratorHJB` | Controlled diffusion generator, Dynkin identity, stochastic HJB Hamiltonian & classical solutions, measurable feedback selection, second-order viscosity solutions, and strict parabolic comparison |
| `16.09`, `16.13` | `OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin`, `OptimizationDynamics.OptimalControl.Stochastic.DynamicProgramming` | Time-dependent controlled Dynkin formula, Grönwall second-moment bounds, stochastic dynamic programming principle (`stochastic_dpp_implies_hjb`), and global verification (`stochastic_verification`) |
| `16.15` | `OptimizationDynamics.OptimalControl.Stochastic.ItoProduct`, `OptimizationDynamics.OptimalControl.Stochastic.ItoFormulaPathwiseTD`, `OptimizationDynamics.OptimalControl.Stochastic.BSDE`, `OptimizationDynamics.OptimalControl.Stochastic.BSDEStability`, `OptimizationDynamics.OptimalControl.Stochastic.BSDEExistence` | Predictable Itô product & time-dependent Itô formulas, `L²` BSDE energy/stability/uniqueness, Pardoux–Peng existence under martingale representation (`existsUnique_wiener_bsde_of_mrt`), Markovian PDE representation, and positivity comparison |
| `16.16` | `OptimizationDynamics.OptimalControl.Stochastic.FBSDE`, `OptimizationDynamics.OptimalControl.Stochastic.FBSDEContraction` | Decoupled FBSDE well-posedness, Ma–Protter–Yong four-step Markovian decoupling (`exists_markovian_coupled_fbsde`), and small-horizon coupled FBSDE Banach contraction |
| `16.14`, `16.17` | `OptimizationDynamics.OptimalControl.Stochastic.MaximumPrinciple`, `OptimizationDynamics.OptimalControl.Stochastic.NecessaryMaximumPrinciple` | Linear stochastic adjoint BSDEs (`existsUnique_stochastic_adjoint`), duality identity, sufficient SMP (`sufficient_stochastic_maximum_principle`), LQ adjoint optimality, and convex-control necessary SMP (`necessary_stochastic_maximum_principle_convex`) |

Regression tests live in:
- `OptimizationDynamicsTest.StochasticInclusion`
- `OptimizationDynamicsTest.StochasticControl`
- `OptimizationDynamicsTest.StochasticDynamicProgramming`
- `OptimizationDynamicsTest.StochasticMaximumPrinciple`

---

## 1. Stochastic Differential Inclusions (`4.22`)

Given set-valued drift `F : ℝ → Set ℝ` and diffusion `G : ℝ → Set ℝ` on `[0, T]`, a predictable path-continuous trajectory `X` paired with square-integrable predictable integrands `(β, H)` solves the stochastic differential inclusion `dX_t ∈ F(X_t) dt + G(X_t) dW_t` (`IsWienerSDISolution`) when:
- `β(t, ω) ∈ F(X_t(ω))` and `H(t, ω) ∈ G(X_t(ω))` almost everywhere under `trimMeasureT T wienerFiltration`, and
- `X_t = x₀ + ∫₀ᵗ β_s ds + ∫₀ᵗ H_s dW_s` simultaneously for all `t ≤ T` almost surely.

Main results in `OptimizationDynamics.Probability.StochasticInclusion`:
- **`exists_wiener_lipschitz_sdi` / `exists_global_wiener_lipschitz_sdi`**: Under nonempty compact convex values with Hausdorff-Lipschitz bounds (`IsSetLipschitz`), the 1D Steiner/midpoint Lipschitz selections produce finite-horizon and global strong solutions.
- **`exists_distinct_wiener_sdi_solutions`**: Whenever extremal lower/upper selections differ at `x₀`, the SDI admits distinct non-equivalent strong solutions.
- **`exists_wiener_marchaud_euler_inclusion`**: For general non-Lipschitz closed-graph correspondences `(F, G)` satisfying linear growth, Kuratowski–Ryll-Nardzewski (`Correspondence.exists_measurable_forall_mem`) supplies Borel selections generating adapted continuous Euler–Maruyama inclusion approximations (`IsWienerEulerInclusionApprox`) with step-size-uniform exponential `L²` moment bounds.
- **`exists_predictable_control_of_sdi_solution`**: Any solution of a coupled SDI `F(x) = {(b(x, u), σ(x, u)) : u ∈ U_set}` with compact nonempty `U_set` and jointly continuous `(b, σ)` admits a predictable `U_set`-valued control process `u(t, ω)` satisfying `(b(X_t, u_t), σ(X_t, u_t)) = (β_t, H_t)` a.e.

---

## 2. Stochastic Control Foundations (`16.01`–`16.08`)

### `16.01`–`16.03`: Processes, Admissible Controls, Progressive Measurability
In `OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl`:
- `IsStronglyProgressive ℱ X` requires `(t, ω) ↦ X t ω` restricted to `[0, T] × Ω` to be strongly measurable with respect to `Borel(Iic T) ⊗ ℱ T` for every `T : ℝ≥0`.
- **`stronglyAdapted_isStronglyProgressive_of_rightContinuous`** (and `stronglyAdapted_isStronglyProgressive_of_leftContinuous`) proves that every strongly adapted right-continuous (or left-continuous) process taking values in a pseudometrizable topological space is strongly progressive via dyadic freezing approximations.
- `ControlledStochasticProcess`, `AdmissibleControl`, and `WienerAdmissibleControl` package adapted/predictable `U_set`-valued controls with closure under convex combinations and stopping-time concatenation.

### `16.04`, `16.05`, `16.08`: Controlled SDEs, Strong/Weak Formulations, Markovian Feedback
In `OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE`:
- **`exists_unique_random_lipschitz_sde`** extends the library's Picard–Volterra fixed-point engine to random predictable state-Lipschitz coefficients `(b, σ)` on any filtered Brownian space.
- **`exists_unique_controlled_wiener_sde` (`16.04`)**: Every predictable square-integrable control `u : WienerAdmissibleControl T U_set` yields a pathwise unique predictable continuous solution `(X, H)` of `dX_t = b(X_t, u_t) dt + σ(X_t, u_t) dW_t`, `X₀ = x₀`.
- **`linearControlledStateCLM` / `linearControlledTerminalCLM`**: For linear controlled dynamics `dY_t = (a Y_t + c u_t) dt + (p Y_t + q u_t) dW_t`, iterated Volterra contraction bounds invert the resolvent `I - K` as a continuous linear operator on `PredictableL2` and `Lp ℝ 2 wienerMeasure`.
- **`StrongControlledSystem` / `WeakControlledSystem` / `weakValue_le_strongValue` (`16.05`)**: Formalizes both fixed-Wiener strong systems and arbitrary-probability-space weak systems, proving the canonical embedding `S.toWeak` preserves cost and `V_weak ≤ V_strong`.
- **`MarkovFeedback` / `exists_unique_markov_feedback_wiener_sde` (`16.08`)**: Every Lipschitz Markovian feedback `π : ℝ → U_set` yields a pathwise unique closed-loop trajectory `X^π` inducing an open-loop predictable control `u^π(t, ω) = π(X^π_t(ω))`.

### `16.06`–`16.07`: Existence of Optimal Controls & Relaxed Controls
In `OptimizationDynamics.OptimalControl.Stochastic.RelaxedAndExistence`:
- **`existsUnique_optimal_constrained_lq_control` & `existsUnique_optimal_box_lq_control` (`16.06`)**: By embedding the control-to-(state, terminal-state, control) linear map into the product Hilbert space `LQProductSpace T` (`WithLp 2`), any nonempty closed convex constraint set `K ⊆ PredictableL2` (including predictable box bounds `boxControlSet T α β`) yields a unique optimal control `u* ∈ K` satisfying the first-order stochastic variational inequality when `r > 0`.
- **`exists_measurable_bellman_feedback` (`16.06`)**: Measurable Berge selection constructs Borel-measurable optimal feedback policies on state-dependent compact Effros-measurable action sets.
- **`RelaxedControl`, `relaxedEval_toRelaxedControl`, `relaxedEval_mem_convexHull` (`16.07`)**: Models relaxed controls as predictable Markov kernels supported on `U_set` with square-integrable envelopes, embeds strict controls via Dirac kernels with identical evaluations, and locates relaxed drifts inside `convexHull ℝ (f '' U_set)`.
- **`exists_strict_control_integral_eq_of_relaxed` (`16.07`)**: Combines intrinsic atomlessness of `timeMeasureT T` (`timeMeasureT_isAtomless`), Richter–Aumann purification (`exists_integrableSelection_integral_eq_of_convexHull`), and measurable Berge minimization to prove that any time-measurable relaxed drift integral over a compact nonempty `U_set` is matched exactly by a measurable strict control.


---

## 3. Generators, Stochastic HJB, Dynamic Programming, and Viscosity (`16.09`–`16.13`)

- **`16.10`–`16.12` (`GeneratorHJB.lean`):**
  - `controlledGenerator`, `controlled_wiener_dynkin_at`, `controlled_wiener_compensated_expectation_zero`: pointwise controlled infinitesimal generator `L^a V = b(x, a) ∂_x V + ½ σ(x, a)² ∂_{xx} V` and Dynkin expectation formula along controlled Wiener SDEs.
  - `stochasticHJBHamiltonian`, `IsClassicalStochasticHJBSolution`, `exists_measurable_hjb_feedback`: backward stochastic HJB PDE and measurable Berge selection of an HJB-minimizing feedback policy `(t, x) ↦ π(t, x) ∈ U_set` over compact control sets.
  - `IsSecondOrderViscositySubsolution`, `IsSecondOrderViscositySupersolution`, `classical_isSecondOrderViscositySolution`, `secondOrderViscosity_strict_comparison`: Crandall–Ishii–Lions test-function framework, consistency of `C^{1,2}` classical solutions, lattice stability (`sup`/`inf`), and viscosity-versus-smooth parabolic comparison on bounded cylinders `[0, T] × [a, b]`.
- **`16.09`, `16.13` (`TimeDependentDynkin.lean`, `DynamicProgramming.lean`):**
  - `controlled_wiener_dynkin_td`, `integral_gronwall_le`, `controlled_wiener_increment_second_moment_le`: time-dependent Itô/Dynkin identity and quadratic increment moment bounds.
  - `stochastic_dpp_submartingale`, `stochastic_dpp_martingale_equality`, `stochastic_dpp_implies_hjb` (`16.09`): Bellman cost-to-go supermartingale/martingale characterization and rigorous derivation of the classical backward HJB PDE from the two-sided dynamic programming principle.
  - `stochastic_verification_lower_bound`, `stochastic_verification_of_minimizing_control`, `stochastic_verification` (`16.13`): global optimality and value function identification `S*.cost = V(0, P.x₀)` for HJB-minimizing Lipschitz Markov feedback policies.

---

## 4. Backward and Forward–Backward SDEs (`16.15`, `16.16`)

- **`16.15` (`ItoProduct.lean`, `ItoFormulaPathwiseTD.lean`, `BSDE.lean`, `BSDEStability.lean`, `BSDEExistence.lean`):**
  - Predictable Itô product formula (`wienerItoProduct_expected_eq`) and pathwise time-dependent Itô formula (`wiener_ito_formula_td`).
  - `IsWienerBSDESolution`, `bsde_exponential_bound`, `bsde_stability_le`, `bsde_uniqueness_of_lipschitz`: exponentially weighted `L²` a priori bounds, stability, and pathwise uniqueness for Lipschitz BSDEs.
  - `existsUnique_wiener_bsde_of_mrt`: Pardoux–Peng global existence and uniqueness of Lipschitz BSDEs under `HasMartingaleRepresentation T` via `1/2`-contraction on weighted `PredictableL2 × PredictableL2`.
  - `exists_markovian_bsde_from_pde`, `linear_bsde_zero_z_nonneg`: Markovian Feynman–Kac BSDE representation from `C^{1,2}` semilinear parabolic PDEs and positivity comparison for `Z`-independent linear BSDEs.
- **`16.16` (`FBSDE.lean`, `FBSDEContraction.lean`):**
  - `IsCoupledWienerFBSDESolution`, `existsUnique_decoupled_wiener_fbsde`: decoupled FBSDE well-posedness under `HasMartingaleRepresentation T`.
  - `exists_markovian_coupled_fbsde`: Ma–Protter–Yong four-step PDE decoupling scheme constructing coupled Markovian FBSDE solutions `(X, H, Y = V(t, X), Z = V_x(t, X) H)` from classical decoupling fields.
  - `coupled_wiener_fbsde_uniqueness_small_horizon`, `existsUnique_coupled_wiener_fbsde_small_horizon`, `existsUnique_coupled_wiener_fbsde_small_horizon_drift`: small-horizon Banach contraction existence and uniqueness for fully coupled Lipschitz FBSDEs under weak diffusion coupling `4 e Lg² max(Lσy², Lσz²) < 1 / 16` (and unconditionally when `σ` is independent of `(y, z)`).

---

## 5. Stochastic Maximum Principle and Adjoint BSDEs (`16.14`, `16.17`)

- **`16.17` (`MaximumPrinciple.lean`):**
  - `IsStochasticAdjointSolution`, `existsUnique_stochastic_adjoint`: first-order linear adjoint BSDE `-dp_t = (b_x p_t + σ_x q_t + ℓ_x) dt - q_t dW_t`, `p_T = g_x(X_T)` and its existence/uniqueness under `HasMartingaleRepresentation T`.
  - `stochastic_duality_identity`, `stochastic_duality_diff_identity`: exact Itô–BSDE duality identity linking terminal adjoint pairings `(X_T - X*_T) p_T` to drift, diffusion, and running-cost perturbations.
- **`16.14` (`MaximumPrinciple.lean`, `NecessaryMaximumPrinciple.lean`):**
  - `sufficient_stochastic_maximum_principle`: global optimality of an admissible control–state pair whenever `P.terminalCost` is convex at `X*_T` and the Pontryagin Hamiltonian `H(x, u, p, q) = b(x, u) p + σ(x, u) q + ℓ(x, u)` satisfies the first-order convexity/minimality inequality.
  - `lq_stochastic_adjoint_exists`, `lq_stochastic_adjoint_optimality`: LQ adjoint well-posedness and global optimality from the feedback condition `B p_t + D q_t + R u*_t = 0`.
  - `necessary_stochastic_maximum_principle_convex`: necessary first-order Pontryagin stochastic maximum principle for `C^{1,1}` problems with convex control set `U_set`, proving `(b_u p_t + σ_u q_t + ℓ_u)(v - u*_t) ≥ 0` almost everywhere on `(0, T] × Ω` for every `v ∈ U_set` via convex control perturbations, `L²` forward stability, and dominated segment-FTC convergence.

---

## 6. Generality Boundaries

- **General topological / pseudometrizable spaces (`16.01`–`16.03`):** `ControlledStochasticProcess`, `AdmissibleControl`, `IsStronglyProgressive`, `stronglyAdapted_isStronglyProgressive_of_rightContinuous`, and `stronglyAdapted_isStronglyProgressive_of_leftContinuous` hold on arbitrary filtered measurable spaces `(Ω, mΩ, ℱ)` and arbitrary `[TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]` value spaces.
- **Canonical scalar Wiener space (`16.04`–`16.17`):** Theorems using stochastic integration, martingale representation (`HasMartingaleRepresentation`), HJB/viscosity comparison, BSDEs, coupled FBSDEs, and the Pontryagin SMP operate on `C(ℝ≥0, ℝ)` equipped with `wienerMeasure` and `wienerFiltration`, reflecting the scalar 1D `L²` Itô calculus and `TimeDependentDynkin`/`ItoFormulaPathwiseTD` infrastructure in `OptimizationDynamics.Probability` and `MathFin`.
- **Scalar viscosity comparison (`16.12`):** `secondOrderViscosity_strict_comparison` uses one-dimensional space-time compactness and parabolic contact derivatives on `Icc 0 T ×ˢ Icc a b`.
