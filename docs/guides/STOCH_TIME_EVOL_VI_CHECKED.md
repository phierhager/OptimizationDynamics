# Stochastic, Time-Dependent, and Evolutionary Variational Inequalities (`7.06`–`7.08`)

This document summarizes the `Checked` upgrades for roadmap entries `7.06`, `7.07`, and `7.08` on
**arbitrary complete real Hilbert spaces `H`** (no finite-dimensional, `EuclideanSpace`, or
`Fintype` restrictions).

## 1. `OptimizationDynamics/Dynamics/VI/Stochastic.lean` (`7.06`)

- `stochastic_vi_projected_rm_ae_convergence` (`[robbins1971]`, `[robbins1951]`): almost-sure
  convergence of projected Robbins–Monro iterates
  `x (n + 1) = P (x n - γ n • (F (x n) + ξ n))` to a constrained VI solution `xStar ∈ C` (allowing
  nonzero boundary field `F xStar ≠ 0`) under one-point strong monotonicity, linear growth relative
  to `xStar`, conditionally centered noise with `μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - xStar‖²`, and
  `∑ γ n = ∞`, `∑ γ n² < ∞`.
- `stochastic_vi_projected_rm_l2_rate` (`[robbins1951]`, `[juditsky2011]`): non-asymptotic
  constant-stepsize geometric `L²` tracking bound
  `𝔼‖x n - xStar‖² ≤ q^n 𝔼‖x 0 - xStar‖² + d / (1 - q)`.
- `stochastic_vi_saa_error_bound_and_l2` (`[facchinei2004]`, `[juditsky2011]`): deterministic SAA
  error inequality `κ * ‖xN - xStar‖ ≤ ‖F_N xStar - F xStar‖` and finite-sample `L²` bound
  `𝔼‖xN - xStar‖² ≤ σ² / (κ² N)` for uncorrelated centered samples.
- `stochastic_vi_saa_compact_consistency` (`[facchinei2004]`): general non-strongly-monotone SAA
  consistency on compact subsets of arbitrary real Hilbert spaces under uniform convergence.

## 2. `OptimizationDynamics/VI/TimeDependent.lean` (`7.07`)

- `catchingUpIterate`, `catchingUpInterp`: discrete Moreau catching-up projection sequence and
  its piecewise-linear interpolant for moving closed convex sets `C : ℝ → Set H`.
- `moreau_catching_up_discrete_variation_and_lipschitz` (`[moreau1965]`, `[brezis1973]`): exact
  feasibility, discrete velocity bound `‖x (k + 1) - x k‖ ≤ L * h`, and uniform `L`-Lipschitzness.
- `moreau_catching_up_two_solution_contraction` (`[moreau1965]`, `[brezis1973]`): exact
  nonexpansiveness `‖x k - y k‖ ≤ ‖x₀ - y₀‖` and interpolant nonexpansiveness.
- `moreau_catching_up_uniform_convergence_and_existence` (`[brezis1973]`, `[moreau1965]`): dyadic
  Cauchy refinement proof with explicit `O(√h)` uniform convergence rate on `[0, T]` to an
  `L`-Lipschitz sweeping trajectory satisfying `u 0 = x₀`, `u t ∈ C t`, and `-u'(t) ∈ N_{C t}(u t)`
  at every differentiability point `t ∈ (0, T)`.
- `time_dependent_vi_stability_and_tracking` (`[facchinei2004]`): moving-set strongly monotone VI
  stability bound and one-step forward-backward tracking contraction.

## 3. `OptimizationDynamics/Dynamics/VI/Evolutionary.lean` (`7.08`)

Reuses `SetValuedOperator.normalCone`, `IsMaximallyMonotone.add_normalCone`,
`IsMaximallyMonotone.add_of_continuous`, and Crandall–Liggett mild/strong monotone flow theory
(`Dynamics/MonotoneFlow/`):

- `evolutionary_vi_maximal_monotone_well_posedness` (`[brezis1973]`, `[bauschke2017]`): qualified
  maximal monotone evolutionary VI `0 ∈ u'(t) + A(u(t)) + N_C(u(t))` well-posedness, nonexpansive
  integral semiflow, and a.e. strong equation on `(0, ∞)`.
- `evolutionary_vi_continuous_monotone_strong_solution` (`[brezis1973]`): continuous monotone
  evolutionary VI on any nonempty closed convex `C ⊆ H` without interior qualification.
- `evolutionary_vi_strong_monotone_exponential_decay` (`[brezis1973]`, `[bauschke2017]`): exact
  exponential contraction `‖u t - v t‖ ≤ exp (-κ t) * ‖u 0 - v 0‖` via `(1 + κ h)⁻¹`-contractivity
  of the resolvent and the nonlinear exponential formula.
- `evolutionary_vi_steady_state_iff_static_vi` (`[bauschke2017]`): constant integral evolutionary
  VI solutions coincide with static VI solutions.

## Tests

- `OptimizationDynamicsTest/VI/StochTimeEvolVIChecked.lean` exercises concrete witnesses on `ℝ` and
  `[0, ∞)` (including nonzero boundary field, moving interval `[t, t + 1]`, and strongly monotone
  evolutionary decay).
