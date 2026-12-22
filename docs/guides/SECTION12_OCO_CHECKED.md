# General, Dynamic, and Adaptive Online Convex Optimization (`12.01`–`12.03`)

Formalization upgrades for roadmap entries **`12.01`**, **`12.02`**, and **`12.03`**, adding
13 `@[main_result]` (all `@[convergence]`) theorems across three new modules under
`OptimizationDynamics/Convergence/OnlineLearning/` without modifying any existing library module or
shared index file.

## `12.01` — General Online Convex Optimization

Module:
[`OnlineConvexOpt.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/OnlineConvexOpt.lean)
(references: `[zinkevich2003]`, `[hazan2016]`).

- `ogd_regret_le`: telescoping static regret bound `D² / (2 η) + (η / 2) ∑ ‖g t‖²` for projected
  Online Gradient Descent (`OGD`) on closed convex sets in arbitrary complete real inner product
  spaces.
- `ogd_sqrt_regret_le`: tuned `η = D / (G √T)` bound `D G √T`.
- `ogd_strongly_convex_log_regret_le`: `α`-strongly convex `O(log T)` bound
  `(G² / (2 α)) (1 + log T)` with step size `η t = 1 / (α (t + 1))`.
- `omd_regret_le` and `omd_sqrt_regret_le`: Bregman Online Mirror Descent (`OMD`) static regret
  bounds reusing `BregmanRegularizerOn` and `ProxOracleOn` on arbitrary real normed spaces.

## `12.02` — Dynamic Regret

Module:
[`DynamicRegret.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/DynamicRegret.lean)
(references: `[zinkevich2003]`, `[jadbabaie2015]`).

- `pathLength`: comparator path length `P_T = ∑ t ∈ range (T - 1), ‖u (t + 1) - u t‖`.
- `ogd_dynamic_regret_le`: `((D² + 2 D P_T) / (2 η)) + (η / 2) G² T` in arbitrary complete real
  inner product spaces.
- `ogd_dynamic_regret_sqrt_le`: tuned `G √(T (D² + 2 D P_T))` (`O(√(T (1 + P_T)))`).
- `ogd_strongly_convex_dynamic_regret_le`: `O(1 + P_T)` tracking bound
  `(L / (1 - ρ)) (‖x 0 - u 0‖ + P_T)` under linear tracking contraction.
- `omd_dynamic_regret_le`: Bregman OMD dynamic regret
  `(D_ψ(u 0, x 0) + L_ψ P_T) / η + (η / (2 c)) G² T` on arbitrary real normed spaces.

## `12.03` — Adaptive Regret

Module:
[`AdaptiveRegret.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/AdaptiveRegret.lean)
(references: `[hazan2009]`, `[daniely2015]`).

- `flh_adaptive_regret_le`: unconditional Follow-the-Leading-History (`FLH`) interval regret
  bound `log (s + 1) / η + (η / 2) (s - r)` for all `[r, s)`, discharging the one-step log-MGF
  bound via `exp_neg_le_quadratic`.
- `flh_adaptive_regret_sqrt_le`: tuned `√(2 T log (T + 1))` bound holding simultaneously on every
  contiguous sub-interval `[r, s) ⊆ [0, T)`.
- `flh_ogd_hilbert_adaptive_regret_le`: end-to-end composition of FLH with base OCO learners on
  arbitrary closed convex sets in complete real inner product spaces via Jensen convexity.
- `strongly_adaptive_interval_regret_of_partition`: Cauchy–Schwarz composition across arbitrary
  finite interval partitions (`B √(m (b - a))`).

## Verification

Tested in
[`Section12OCOChecked.lean`](../../OptimizationDynamicsTest/OnlineLearning/Section12OCOChecked.lean) with concrete
instantiations and `#print axioms` checks confirming all 13 declarations depend only on standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
