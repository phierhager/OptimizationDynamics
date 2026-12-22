# Frank–Wolfe and Block-Coordinate Descent Deepening (`5.08`, `5.10`, `5.11`)

This guide documents the Lean 4 formalizations advancing Section 5 entries `5.08` (Frank–Wolfe methods), `5.10` (Coordinate descent), and `5.11` (Randomized block-coordinate descent) from `Partial` to `Checked` at Hilbert/Banach generality.

## New Modules

| Entry | Module | Generality | Citations |
| --- | --- | --- | --- |
| `5.08` | `OptimizationDynamics/Convergence/FrankWolfe/CurvatureAndLinear.lean` | Arbitrary real normed spaces `E` (no completeness or finite dimension) | `[jaggi2013]`, `[garber2015]`, `[guelat1986]` |
| `5.10` | `OptimizationDynamics/Convergence/BlockCoordinate/CyclicComplexity.lean` | Finite products `PiLp 2 E` of arbitrary real Hilbert spaces (no finite dimension or completeness) | `[beck2013]` |
| `5.11` | `OptimizationDynamics/Convergence/BlockCoordinate/CompositeRandomized.lean` | Finite products `PiLp 2 E` of arbitrary real Hilbert spaces (`CompleteSpace` only for proximal existence) | `[richtarik2014]`, `[fercoq2019]` |

## Main Results

### `5.08` — Frank–Wolfe Methods (`CurvatureAndLinear.lean`)

- `HasFWCurvature` & `hasFWCurvature_of_lipschitz`: Defines Jaggi's affine-invariant curvature constant `C_f` on arbitrary convex sets in arbitrary real normed spaces and derives `C_f ≤ L * diam(C)²` when gradients are `L`-Lipschitz.
- `frankWolfe_curvature_objective_le`: Proves `f(x_k) - f(z) ≤ 2 C_f / (k + 2)` for canonical step sizes `γ_k = 2 / (k + 2)` without assuming Lipschitz gradients.
- `frankWolfe_curvature_exists_gap_le`: Derives the affine-invariant Frank–Wolfe VI gap certificate `≤ 9 C_f / (2 (K + 1))` at an actual iterate in `[K, 2K]`.
- `IsStronglyConvexSet` & `stronglyConvexSet_linear_gap_ge`: Defines `α`-strongly convex constraint sets in arbitrary real normed spaces and derives the linear gap lower bound `α c_g / 2 * ‖x - z‖²`.
- `frankWolfe_strongly_convex_set_linear_rate`: Proves global linear convergence `(1 - min(1/2, α c_g / (8 L)))^k` for short-step Frank–Wolfe over strongly convex sets with gradient lower bound `c_g`.
- `frankWolfe_interior_optimum_linear_rate`: Proves global linear convergence `(1 - min(1/2, μ r² / (L diam(C)²)))^k` for `μ`-strongly convex objectives with an interior optimum at distance `r` from the boundary.
- `blockCoordinateFW_expected_objective_le`: Defines randomized block-coordinate Frank–Wolfe on finite products of compact convex sets over `Measure.infinitePi` and proves the expected `O(m² (∑ C_{f,i}) / (k + 2m))` objective rate.

### `5.10` — Coordinate Descent (`CyclicComplexity.lean`)

- `cyclicBlockGradientSweep_descent`: Derives the global Lipschitz constant `L_g = M * L_max` from convexity and blockwise smoothness via Baillon–Haddad, and proves the exact full-sweep descent bound `f(sweep x) ≤ f x - κ⁻¹ ‖g x‖²` with `κ = 4 L_max + 4 M L_g² / L_min`.
- `cyclicBlockGradient_convex_objective_le`: Proves `f(x_k) - f(z) ≤ max (f(x₀) - f(z)) (4 κ R²) / (k + 1)` on bounded initial sublevels of radius `R`.
- `cyclicBlockGradient_pl_linear_rate` & `cyclicBlockGradient_strong_convex_linear_rate`: Proves global linear convergence `(1 - 2 μ / κ)^k * (f(x₀) - f(z))` per cyclic sweep under `μ`-PL and `μ`-strong convexity.

### `5.11` — Randomized Block-Coordinate Descent (`CompositeRandomized.lean`)

- `importanceWeights`, `importancePMF`, `sum_le_of_weighted_bound`, `importancePMF_one_weighted_eq`: Formalizes arbitrary `α`-importance sampling `p_i = L_i^α / ∑_j L_j^α` and proves exact optimality of `α = 1` (`∑_i L_i ≤ C` for every PMF satisfying `L_i ≤ C p_i`).
- `compositeObj`, `IsBlockProxMap`, `exists_blockProxMap`: Models separable composite objectives `Φ(x) = f(x) + ∑_i ψ_i(x_i)` over product constraints `∀ i, x_i ∈ C_i`, reusing `OptimizationDynamics.Prox.proximalPoints_nonempty` to construct exact block-proximal maps on complete real Hilbert blocks.
- `composite_randomized_bcd_convex_rate`: Proves the sharper weighted-radius expected rate `𝔼[Φ(x_k) - Φ(x*)] ≤ 2 max ((Φ(x₀) - Φ(x*)) / p_min) R_w² / (k + 2 / p_min)` where `R_w² = ∑_i (L_i / p_i) ‖x_i - x*_i‖²`.
- `composite_randomized_bcd_strong_convex_rate`: Proves global linear convergence `(1 - min p_min μ_w)^k` under `μ_w`-strong convexity in the weighted norm.
- `composite_randomized_bcd_importance_strong_convex_rate`: Specializes to `α = 1` importance sampling, attaining `(1 - μ / ∑_j L_j)^k` under Euclidean `μ`-strong convexity (`μ ≤ L_i`).
- `adaptiveBlockEpochStop`, `adaptiveBlockEpochStop_gt_congr_prefix`, `adaptive_block_restart_discounted_pl_le`, `adaptive_block_restart_pl_rate`: Formalizes history-dependent adaptive restart epochs driven by an arbitrary computable trigger predicate (without passing `μ` to the algorithm), proves finite-prefix adaptedness, establishes the exact discounted optional-stopping contraction `𝔼[(1 - μ / C)⁻¹ ^ τ * (f(x_τ) - fmin)] ≤ f(x₀) - fmin`, and derives multi-epoch geometric decay `(1 - μ / C)^R`.

## Scope and Boundaries

- **Regularity in `5.08`**: `frankWolfe_curvature_objective_le` and `frankWolfe_curvature_exists_gap_le` require only convexity, compactness, differentiability, and finite curvature `C_f`. The linear rates use short steps and either strong set convexity with gradient lower bound or an interior optimum.
- **Regularity in `5.10`**: All bounds operate on `PiLp 2 E` over arbitrary real Hilbert blocks without assuming finite dimension or completeness; no separate global Lipschitz constant is assumed beyond blockwise smoothness and convexity.
- **Regularity in `5.11`**: Composite objectives use real-valued convex `ψ_i` on convex constraint sets `C_i` (combining smooth-plus-nonsmooth penalties with arbitrary convex constraints). The adaptive restart rule operates on smooth PL objectives with any history-dependent trigger predicate and deterministic epoch cap `K ≥ 1`.

## Regression Tests

`OptimizationDynamicsTest/Convex/FrankWolfeBlockCoordinateChecked.lean` provides concrete non-vacuous witnesses and `#print axioms` checks for all 13 `@[main_result]` theorems.
