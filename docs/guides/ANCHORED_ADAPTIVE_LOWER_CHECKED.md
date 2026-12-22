# Anchored, Adaptive, and Lower-Bound VI Results (`7.21`, `7.22`, `7.23`)

This note summarizes the formalization of Section 7 items `7.21` (anchored extragradient rates),
`7.22` (adaptive and parameter-free VI methods), and `7.23` (monotone VI first-order oracle
complexity lower bounds).

## Modules and Main Results

### `7.21` — [`AnchoredRates.lean`](../../OptimizationDynamics/Convergence/Extragradient/AnchoredRates.lean)
Generalizes to arbitrary real inner product spaces `H` (no completeness, compactness, or finite
dimension required):
- `halpern_residual_le_two_div_succ` (`[lieder2021]`): exact sharp rate
  `‖x_k - T x_k‖ ≤ 2 ‖x₀ - x*‖ / (k + 1)` for Halpern iteration with `α_k = 1 / (k + 2)`.
- `halpern_residual_sq_le_four_div_succ_sq` (`folklore`): squared-residual corollary
  `‖x_k - T x_k‖² ≤ 4 ‖x₀ - x*‖² / (k + 1)²`.
- `eag_c_operator_norm_sq_le` (`[yoon2021]`): `O(1 / (k + 1)²)` last-iterate squared operator-norm
  rate `‖F(x_k)‖² ≤ 5 exp 4 * ‖x₀ - x*‖² / (α² (k + 1)²)` for constant-step Extra-Anchored Gradient
  (`eagCIter`) with `0 < α` and `2 α² L² ≤ 1`.

### `7.22` — [`AdaptiveGRAAL.lean`](../../OptimizationDynamics/Convergence/Extragradient/AdaptiveGRAAL.lean)
Generalizes to arbitrary real inner product spaces `H` without passing the Lipschitz constant `L`
to the algorithm:
- `adaptive_eg_backtracking_exists` (`[malitsky2020]`): finite termination of geometric backtracking
  `α_j = α₀ ρ^j` under `AdaptiveEGAccepted`, with uniform step-size floor
  `min α₀ (c ρ / L) ≤ α` for `L > 0`.
- `adaptive_eg_residual_sum_sq_le` (`[malitsky2020]`): parameter-free finite-horizon bound
  `∑_{k < N} ‖F(x_k)‖² ≤ ‖x₀ - x*‖² / ((1 - c²) * α_min²)`.
- `adaptive_eg_residual_convergence` (`folklore`): `‖F(x_k)‖ → 0` for `adaptiveEGSeq`.
- `graal_step_lower_bound` (`[malitsky2020graal]`): uniform positive floor
  `min λ₀ (φ / (4 L)) ≤ λ_k` for adaptive Golden Ratio step-size updates with growth factors
  `r_k ≥ 1`.

### `7.23` — [`MonotoneVILowerBound.lean`](../../OptimizationDynamics/LowerBound/MonotoneVILowerBound.lean)
Uses the skew-symmetric bidiagonal bilinear game `hardBilinearOp (T + 1) L R` on
`BilinearSpace (T + 1) = EuclideanSpace ℝ (Fin (T + 1)) × EuclideanSpace ℝ (Fin (T + 1))`:
- `vi_linear_span_operator_norm_lower_bound` (`[ouyang2021]`): exact monotonicity, `L`-Lipschitz
  continuity, zero `z*` with `‖z*‖ = R`, and lower bounds
  `L R / (2 √((T + 1)(k + 1))) ≤ ‖F(z k)‖` for all `k ≤ T` and
  `L R / (2 (T + 1)) ≤ ‖F(z T)‖` for every `IsLinearSpanTrajectory`.
- `vi_linear_span_operator_norm_sq_lower_bound` (`folklore`): matching
  `L² R² / (4 (T + 1)²) ≤ ‖F(z T)‖²` bound, tight up to a universal constant against
  `eag_c_operator_norm_sq_le`.

## Tests and Axiom Audit

Concrete non-vacuous instantiations and `#print axioms` checks for all nine classified theorems
live in [`AnchoredAdaptiveLowerChecked.lean`](../../OptimizationDynamicsTest/VI/AnchoredAdaptiveLowerChecked.lean).
