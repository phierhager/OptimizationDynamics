# Section 5 Checked Formalizations: Central Paths, Interior-Point Methods, and Cutting Planes

This guide summarizes the formalizations upgrading Section 5 roadmap entries **`5.05`**, **`5.07`**,
and **`5.22`** from `Partial` to `Checked` on branch `work/p0-sec5-ipm-cp-checked`.

## Modules

1. **`OptimizationDynamics/Convex/CentralPath.lean`** (`5.07`, 7 `@[main_result]` theorems)
   - General self-concordant barrier central-path theory on an arbitrary Hilbert space `E` under a
     continuous linear equality constraint `A x = b`:
     - `centralPath_unique` (`[nesterov1994]`, Section 3.1): uniqueness for all `t ≥ 0`.
     - `centralPath_exists` (`[nesterov1994]`, Section 3.1): existence and uniqueness under a
       compact sublevel set.
     - `centralPath_duality_gap_slice` (`[nesterov1994]`, Proposition 3.1.1): duality gap bound
       `⟪c, x*(t) - y⟫ ≤ ν / t` for every feasible `y ∈ dom`, `A y = b`.
     - `centralPath_tendsto_analyticCenter` (`[nesterov1994]`, Section 3.1): convergence to the
       analytic center `x_ac = x*(0)` in the local Dikin norm as `t → 0⁺`.
     - `centralPath_dikin_ratio_le` (`[nesterov1994]`, Section 3.1): global Dikin-metric regularity
       bound `‖x₂ - x₁‖_{x₁} / (1 + ‖x₂ - x₁‖_{x₁}) ≤ √ν |t₂ - t₁| / t₁`.
     - `sdp_primalDual_centralPath` (`[nesterov1994]`, Section 5.4.5): exact matrix complementarity
       `X S = (1 / t) I` and duality gap `|n| / t` for the log-det SDP barrier.
     - `socp_primalDual_centralPath` (`[nesterov1994]`, Section 5.4.3): exact Jordan algebra
       complementarity `z ∘ s = (2 / t) e` and duality gap `2 / t` for the infinite-dimensional
       Hilbert Lorentz cone barrier.

2. **`OptimizationDynamics/Convex/InteriorPoint.lean`** (`5.05`, 6 `@[main_result]` theorems)
   - Arbitrary-`ν` path-following methods and Mizuno–Todd–Ye predictor–corrector complexity:
     - `longStep_outer_excess_le` (`[nesterov1994]`, Section 3.2.2): outer-iteration penalized
       barrier excess bound `(γ - 1) ν`.
     - `longStep_pathFollowing_complexity` (`[nesterov1994]`, Theorem 3.2.2): explicit
       `O(ν log(ν / (t₀ ε)))` outer-plus-inner damped-Newton complexity.
     - `shortStep_algorithm_complexity` (`[nesterov1994]`, Theorem 3.2.1): short-step Newton
       decrement invariance `λ_k ≤ 1 / 9` and `O(√ν log(ν / (t₀ ε)))` iteration complexity.
     - `mty_predictor_step` (`[mizuno1993]`, Lemma 2.1): affine-scaling predictor step from
       `N₂(1/4)` into `N₂(1/2)` with `α = 1 / (2 √m)`.
     - `mty_corrector_step` (`[mizuno1993]`, Lemma 2.2): centering corrector step from `N₂(1/2)`
       back to `N₂(1/4)` with unchanged complementarity average `μ`.
     - `mty_predictor_corrector_complexity` (`[mizuno1993]`, Theorem 3.1): explicit
       `O(√m log(m μ₀ / ε))` predictor–corrector complexity.
   - Also includes `shortStep_parameter_shift_bound` and `sdp_mty_scaled_error_le` (Frobenius-norm
     scaled error bound in `SymMatrix n`).

3. **`OptimizationDynamics/Convex/VolumetricCuttingPlane.lean`** (`5.22`, 4 `@[main_result]`
   theorems)
   - Matrix determinant lemmas, leverage scores, Vaidya's volumetric barrier, and ACCPM:
     - `leverageScore_sum_eq_dim` (`[vaidya1996]`, Section 2): `∑ i, σ_i = |n|`.
     - `vaidya_volumetric_hessian_lb` (`[vaidya1996]`, Lemma 1): `Q ≤ 3 Q - 2 T = ∇²V`.
     - `vaidya_method_complexity` (`[vaidya1996]`, Theorem 1): explicit
       `O(n log(√(M / n) R / r))` volumetric cutting-plane iteration bound.
     - `accpm_complexity` (`[goffin1996]`, Theorem 3.2): analytic-center cutting-plane iteration
       bound via log-determinant potential growth.
   - Also includes `det_add_vecMulVec`, `det_sub_vecMulVec`, and `det_le_trace_div_card_pow`.

4. **`OptimizationDynamicsTest/Convex/IPMCentralPathCuttingPlane.lean`**
   - Concrete instantiations exercising all three modules (`Fin 2` SDP, `ℝ` Hilbert SOCP,
     long-step / short-step / MTY predictor–corrector on `Fin 2`, 2D box leverage scores and
     Vaidya Hessian lower bound, Vaidya and ACCPM complexity bounds) plus `#print axioms` on all
     17 `@[main_result]` declarations.

## Citations Added to `docs/references.bib`

- `goffin1996` (`doi: 10.1137/S1052623493258635`)
- `mizuno1993` (`doi: 10.1287/moor.18.4.964`)
- `vaidya1996` (`doi: 10.1007/BF02592205`)

All `nesterov1994` references reuse the pre-existing bibliography entry.
