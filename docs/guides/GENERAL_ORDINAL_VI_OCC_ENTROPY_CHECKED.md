# Section 17.28–17.32: Ordinal MPG, Policy Monotonicity, VI, Occupancy, and Entropy

This guide summarizes the formalization of roadmap items **17.28**–**17.32** on
`GeneralMarkovGame` (arbitrary measurable state spaces `S`, finite player sets `ι`, compact metric
Borel action spaces `A i`, and player-specific discounts `discount i < 1`).

## Modules

1. **`OptimizationDynamics/Game/Stochastic/GeneralOrdinalMPGAndVI.lean`** (`17.28`–`17.30`):
   - **`17.28` (`Ordinal Markov potential games`, `[monderer1996]`, `[leonardos2022]`):**
     - `weighted_mpg_implies_ordinal_and_gap_bound`: exact ⇒ weighted ⇒ ordinal hierarchy,
       weighted Nash-gap bound `w i * (Φ κ - Φ_min)`, and finite-improvement path bound.
     - `ordinal_mpg_monotone_transform_invariance`: invariance under strictly increasing `ψ : ℝ → ℝ`.
     - `ordinal_mpg_minimizer_is_nash_and_acyclic`: global ordinal minimizers are full-history
       policy-space Nash equilibria; strict unilateral improvement cycles cannot exist.
   - **`17.29` (`Monotonicity of policy-space game operators`, `[rosen1965]`):**
     - `stagewise_zero_sum_nikaido_isoda_skew_symm`: diagonal vanishing and exact zero-sum
       skew-symmetry on arbitrary compact metric Borel action spaces.
     - `rosen_strict_monotonicity_unique_equilibrium`: uniqueness under Rosen strict monotonicity
       and strong monotonicity of strongly convex differentiable potentials on Hilbert products.
   - **`17.30` (`Variational characterizations of Markov equilibria`, `[facchinei2004]`,
     `[facchinei2007]`):**
     - `mpe_iff_stagewise_vi`: exact `iff` equivalence between Markov perfect equilibria and
       coupled stagewise variational inequalities over admissible action laws.
     - `stationary_nash_iff_nikaido_isoda_vi`: exact `iff` equivalence between full-history /
       stationary policy-space Nash equilibria, `nashGap = 0`, and Nikaidô–Isoda VI.
     - `nikaido_isoda_stampacchia_to_minty_of_monotone`: Stampacchia ⇒ Minty under monotone
       Nikaidô–Isoda bifunctions plus the general-TVS Minty converse lemma.

2. **`OptimizationDynamics/Game/Stochastic/GeneralOccupancyAndEntropy.lean`** (`17.31`–`17.32`):
   - **`17.31` (`Occupancy measure formulations`, `[altman1999]`):**
     - `general_game_occupancy_flow_conservation`: discounted flow conservation and total mass.
     - `general_game_occupancy_return_and_tv_bound`: exact linearity and TV Lipschitz bound.
     - `nash_iff_occupancy_lp_optimality`: exact `iff` equivalence between full-history Nash
       equilibria and playerwise linear optimality over `IsDiscountedFlow`.
   - **`17.32` (`Entropy-regularized stochastic games`, `[geist2019]`, `[cen2021]`, `[cen2022]`):**
     - `gibbs_variational_identity_and_unique_min`: exact KL gap identity and unique softmax min.
     - `soft_min_nonexpansive_and_bias_bound`: `1`-Lipschitzness and `0 ≤ min - softMin ≤ τ log |B|`.
     - `entropy_reg_bellman_contraction_general`: `γ`-contraction on `BoundedMeasurable S` and
       `τ log |B| / (1 - γ)` fixed-point bias bound.
     - `entropy_reg_qre_approx_nash`: `τ log |A_i| / (1 - γ_i)` unregularized Nash gap bound for
       quantal response equilibria on arbitrary measurable state spaces.

3. **`OptimizationDynamicsTest/VI/GeneralOrdinalVIOccEntropyChecked.lean`**:
   - Concrete witnesses for Rosen strict monotonicity (`Fin 2 → ℝ`) and Gibbs variational duality
     (`Fin 2`), plus `#print axioms` on all 15 `@[main_result]` declarations.
