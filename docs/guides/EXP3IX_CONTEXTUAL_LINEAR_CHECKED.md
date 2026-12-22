# Implicit-Exploration Bandits, Contextual Bandits, and Linear Bandits (`12.13`, `12.14`, `12.15`)

This note documents the Lean 4 formalization of roadmap entries **`12.13`**, **`12.14`**, and
**`12.15`** (`Unassessed` → `Checked`), reusing existing self-normalized martingale concentration
(`VectorSelfNormalized.lean`) and building the sequential EXP3-IX / EXP4 / OFUL theory cleanly
on actual filtered probability spaces `(Ω, mΩ, μ, ℱ)`.

## Modules

1. **`OptimizationDynamics/Convergence/OnlineLearning/Exp3IX.lean` (`12.13`, 4 `@[main_result]`)**
   - `exp3ix_lemma1_mgf` (`[neu2015]`): Exact scalar conditional MGF inequality for implicit
     exploration (`p * exp(β ℓ / (p + γ)) + (1 - p) ≤ exp(β ℓ)` for `β ∈ [0, 2γ]`), proved via
     `(1 - u) * exp(2u) ≤ 1 + u`.
   - `exp3ix_estimated_regret_le` (`[neu2015]`): Deterministic exponential-weights potential bound
     on the IX-estimated losses.
   - `exp3ix_estimator_high_prob_le` (`[neu2015]`): Sequential supermartingale upper-tail bound
     union-bounded over all arms `Fin K`.
   - `exp3ix_high_prob_regret_le` (`[neu2015]`): End-to-end high-probability EXP3-IX regret bound
     `(log K + log(K / δ)) / η + η K T + K log(K / δ)` on any filtered probability space using
     the exact identity `ℓ(a) - ∑ p_i ℓ̂_i = γ ∑ ℓ̂_i` (no extra Azuma–Hoeffding step needed).

2. **`OptimizationDynamics/Convergence/OnlineLearning/ContextualBandits.lean` (`12.14`,
   4 `@[main_result]`)**
   - `exp4_estimated_regret_le` (`[auer2002]`): Deterministic EXP4 potential bound over `N`
     policies reusing `exp3ix_estimated_regret_le` and Jensen's inequality.
   - `exp4_expected_regret_le` (`[auer2002]`): Expected regret bound
     `log N / η + (η / 2) K T` on any filtered probability space.
   - `exp4_ix_high_prob_regret_le` (`[beygelzimer2011]`): Simultaneous high-probability EXP4-IX
     regret bound over all `N` policies combining `exp3ix_estimator_high_prob_le` on actions and
     policies.
   - `contextual_bandit_iw_reg_reduction` (`folklore`): Importance-weighted regression-oracle
     regret reduction under minimum exploration floor `p_min > 0`.

3. **`OptimizationDynamics/Convergence/OnlineLearning/LinearBandits.lean` (`12.15`,
   4 `@[main_result]`)**
   - Reuses `outerProd`, `ridgeGram`, `ridgeGram_posDef`, `posDef_det_le_trace_div_pow`, and
     `abbasi_yadkori_vector_self_normalized` from `VectorSelfNormalized.lean`.
   - Explicit `ℝ^d` (`Fin d → ℝ`) dimension dependence documented (essential for the
     log-determinant potential `d log(1 + T L² / (d λ₀))`).
   - `elliptical_potential_lemma` (`[abbasiyadkori2011]`): Exact rank-one determinant lemma
     and telescoping log-determinant bound `∑ min(1, x_tᵀ V_t⁻¹ x_t) ≤ 2 d log(1 + T L² / (d λ₀))`.
   - `oful_confidence_ellipsoid_contains_true` (`[abbasiyadkori2011]`): Simultaneous confidence
     ellipsoid containment for the ridge estimator on any filtered probability space.
   - `oful_regret_le_on_good_event` (`[abbasiyadkori2011]`): Deterministic optimistic regret bound.
   - `oful_high_prob_regret_le` (`[abbasiyadkori2011]`): End-to-end high-probability
     `O(d √T log T)` OFUL / LinUCB regret bound on any filtered probability space.

## Regression Tests & Axioms

`OptimizationDynamicsTest/OnlineLearning/Exp3IXContextualLinearChecked.lean` provides non-vacuous numerical
witnesses for `12.13` (`exp3ix_lemma1_mgf` at `p = 1/2, γ = 1/2, ℓ = 1, β = 1`), `12.14`
(`contextual_bandit_iw_reg_reduction` and `exp4_estimated_regret_le`), and `12.15`
(`elliptical_potential_lemma` and `posDef_det_add_outerProd` in `ℝ^2`) and verifies `#print axioms`
on all 12 `@[main_result]` declarations.

## New Bibliography Entries

- `beygelzimer2011` (`https://proceedings.mlr.press/v15/beygelzimer11a.html`)
- `neu2015` (`doi:10.48550/arXiv.1506.03271`)
