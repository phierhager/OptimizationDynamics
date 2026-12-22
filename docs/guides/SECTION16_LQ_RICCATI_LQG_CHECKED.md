# Section 16.18–16.20: Stochastic LQ, Riccati Equations, and LQG Control

This note documents the Lean 4 formalization upgrading roadmap entries **`16.18`**, **`16.19`**,
and **`16.20`** from `Unassessed` to `Checked`.

## Modules

| Module | Roadmap | Main Theorems (`@[main_result]`) |
|---|---|---|
| `OptimizationDynamics/OptimalControl/Stochastic/StochasticLyapunov.lean` | helper (`16.19`) | Diamond-free Frobenius norm utilities, `matInt` / `MatHasDerivWithinAt`, fundamental matrices, `linear_lyapunov_exists_unique_psd`, `linear_lyapunov_posSemidef` |
| `OptimizationDynamics/OptimalControl/Stochastic/StochasticRiccati.lean` | `16.19` | `stochastic_riccati_exists_unique` (`[wonham1968]`), `stochastic_riccati_comparison` (`[yongzhou1999]`) |
| `OptimizationDynamics/OptimalControl/Stochastic/StochasticLQCutoff.lean` | helper (`16.18`) | `MultiState`–matrix bridge, `C²` quintic radial cutoff `cutC2`, compactly supported `C¹` extension `matExt`, `quadCutoffData`, uniform bound `quadCutoffData_fxx_unif_bound` |
| `OptimizationDynamics/OptimalControl/Stochastic/StochasticLQ.lean` | `16.18` | `hilbert_lq_completion_of_squares` (general real Hilbert spaces), `stochastic_lq_completion_of_squares_sde` (`[yongzhou1999]`), `stochastic_lq_optimal_feedback` (`[yongzhou1999]`), `stochastic_lq_discounted_verification` (`[wonham1968]`) |
| `OptimizationDynamics/OptimalControl/Stochastic/LinearQuadraticGaussian.lean` | `16.20` | `kalman_bucy_riccati_exists_unique` (`[kalman1961]`), `lqg_value_dual_identity` (`[kalman1961]`), `lqg_separation_principle` (`[flemingrishel1975]`) |
| `OptimizationDynamicsTest/OptimalControl/Section16LQChecked.lean` | tests | Concrete `d = 2, k = 1, m = 1` multiplicative-noise Riccati/comparison, Kalman–Bucy duality, coupled LQG trace conservation, discounted ARE verification, and `#print axioms` |

## Proof Highlights

1. **Linear stochastic Lyapunov ODE (`StochasticLyapunov.lean`):** Uses a diamond-free entrywise
   Bochner interval integral `matInt` and entrywise derivative `MatHasDerivWithinAt` (avoiding
   `Matrix.Norms.Frobenius` topological diamonds with `instTopologicalSpaceMatrix`). A fundamental
   matrix pair `(Ψ, Θ)` turns the backward linear equation into a positive Volterra operator whose
   Picard iterates remain PSD and converge uniformly via factorial bounds.
2. **Stochastic Riccati equation (`StochasticRiccati.lean`):** Proves global existence, uniqueness,
   symmetry, and PSDness via Wonham's monotone policy iteration (`0 ⪯ P_{n+1} ⪯ P_n ⪯ P_0`),
   monotone quadratic-form convergence with polarization, uniform norm bounds, dominated
   convergence, and Lipschitz continuity of the integral. Both uniqueness and Loewner comparison
   follow from `stochClosedLoopRHS_eq_riccati_add` and `linear_lyapunov_posSemidef`.
3. **Stochastic LQ control (`StochasticLQ.lean`):** Includes a dimension-free real Hilbert-space
   completion-of-squares lemma. On `MultiState d`, the quadratic Dynkin identity for
   `V(t, x) = ⟨x, P(t) x⟩` is deduced directly from `multi_sde_dynkin_trace` using a `C²` quintic
   radial cutoff and dominated convergence. Optimal feedback synthesis constructs the closed-loop
   SDE trajectory `(X*, u*)` via `existsUnique_multi_nonautonomous_sde` and establishes both
   global optimality and a.e. uniqueness.
4. **LQG control and Kalman–Bucy duality (`LinearQuadraticGaussian.lean`):** Obtains global
   existence, uniqueness, and PSDness of the forward Kalman–Bucy error-covariance Riccati ODE by
   exact time-reversal duality from `stochastic_riccati_exists_unique`. Establishes the coupled
   control–filtering trace conservation identity by the matrix FTC and proves the Pythagorean
   conditional-expectation separation principle directly over `PartialObsControlledProcess` via
   `MeasureTheory.integral_condExp`.
