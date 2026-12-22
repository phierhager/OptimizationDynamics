# Strongly Adaptive, Exp-Concave, and Online Newton Step (`12.04`–`12.06`)

This note summarizes the formalization of Section 12 items **`12.04`**, **`12.05`**, and
**`12.06`** (`Unassessed` → `Checked`).

## Modules

1. **`OptimizationDynamics/Convergence/OnlineLearning/StronglyAdaptive.lean`** (`12.04`,
   `[daniely2015]`):
   - Geometric covering (dyadic) intervals `dyadicInterval` and finite index set `dyadicIndexSet`.
   - `dyadic_interval_partition_exists_and_sqrt_sum_le`: exact pairwise-disjoint dyadic partition
     of every contiguous interval `[q, s)` with `q < s ≤ T` and square-root length bound
     `∑ √|I_r| ≤ 8 √(s - q)`.
   - `saol_sleeping_expert_regret_le`: sleeping-experts meta-regret bound
     `(2 log |ℐ_T| + 1) √|I|` on arbitrary strategy spaces `X` using the `SAOL` Algorithm 1
     per-interval learning rate `η_I = min (1 / 2) (1 / √|I|)`.
   - `strongly_adaptive_interval_regret_le`: uniform `8 (M + B) √(s - q)` interval regret over
     all `0 ≤ q < s ≤ T`.
   - `strongly_adaptive_hilbert_ogd_regret_le`: end-to-end instantiation with projected Online
     Gradient Descent base learners on arbitrary real Hilbert spaces `H`.

2. **`OptimizationDynamics/Convergence/OnlineLearning/ExpConcave.lean`** (`12.05`,
   `[hazan2007]`):
   - `IsExpConcaveOn`: concavity of `x ↦ exp(-α f x)` on a convex set `K`.
   - `exp_concave_directional_curvature_le`: Lemma 3 of `[hazan2007]`,
     `f x - f y ≤ ⟪g, x - y⟫ - (β / 2) ⟪g, x - y⟫²` with `β = min(1 / (4 G D), α) / 2` on
     arbitrary real Hilbert spaces `H`.
   - `strongly_convex_implies_exp_concave_le`: `μ`-strong convexity with `G`-bounded directional
     slope along segments implies `(μ / G²)`-exp-concavity.
   - `exp_concave_log_loss_quadratic_lower_bound`: universal affine log-loss `x ↦ -log ⟪a, x⟫` is
     `1`-exp-concave on `{x | 0 < ⟪a, x⟫}` in any real Hilbert space `H`.
   - `ewoo_mixable_regret_le`: exact `(1 / α) log |ι|` Bayes-mixture regret bound over any finite
     dictionary in any real vector space `E` (zero `√T` term).

3. **`OptimizationDynamics/Convergence/OnlineLearning/OnlineNewtonStep.lean`** (`12.06`,
   `[hazan2007]`):
   - `ons_mahalanobis_pythagorean_le`: generalized Pythagorean inequality for `A`-norm projection
     with any symmetric positive definite `A : Matrix (Fin d) (Fin d) ℝ`.
   - `ons_rank_one_log_det_potential_le`: exact rank-one determinant ratio via `Matrix.det_add_mul`
     and telescoping bound `∑_{t < T} g_tᵀ A_{t+1}⁻¹ g_t ≤ d log(1 + G² T / (d ε))` (documenting
     the essential rank/dimension dependence `d` of the log-determinant trace potential).
   - `ons_regret_le`: `O(d log T)` regret bound of `ONS` for directional-curvature losses.
   - `ons_exp_concave_regret_le`: end-to-end `O(d (G D + 1 / α) log T)` regret bound for
     `α`-exp-concave losses with `ε = 1 / (β² D²)`.

## Verification

- `OptimizationDynamicsTest/OnlineLearning/StrongAdaptiveExpONSChecked.lean` provides concrete witnesses and
  `#print axioms` checks on all 12 `@[main_result]` declarations.
- `python3 scripts/bibtex.py --check docs/references.bib` validates the new `daniely2015` and
  `hazan2007` entries.
