# Section 9.10–9.12: Monotone Interpolation, Bregman Interpolation, and Resisting Oracles

This guide documents the three new library modules closing roadmap entries **`9.10`**, **`9.11`**,
and **`9.12`** on branch `work/p0-sec9-monotone-bregman-oracle-checked` (base `927ad5b`).

## New Modules

1. **`OptimizationDynamics/Complexity/Interpolation/Monotone.lean`** (`9.10`, 4 `@[main_result]`)
   - Arbitrary real Hilbert / inner product spaces `H` and arbitrary index types `I`, reusing
     `SetValuedOperator`, `Matrix.gram`, and `kirszbraun_onePointExtension`.
   - `monotone_operator_interpolation_iff` (`[ryu2020]`): exact `iff` for maximal monotone
     interpolation via Zorn's lemma, plus Gram-matrix equivalence.
   - `strongly_monotone_interpolation_iff` (`[ryu2020]`): exact `iff` for arbitrary modulus
     `μ : ℝ` (including `μ < 0`) via `u i ↦ u i - μ • x i`, plus Gram-matrix equivalence.
   - `lipschitz_operator_interpolation_iff` (`[ryu2020]`): global single-valued `L`-Lipschitz
     extension on arbitrary real Hilbert spaces via `kirszbraun_onePointExtension` and Zorn's lemma.
   - `cocoercive_operator_interpolation_iff` (`[ryu2020]`): global single-valued `β`-cocoercive
     extension via the reflection bijection `T ↔ 2 β T - Id`, plus Gram-matrix equivalence.

2. **`OptimizationDynamics/Complexity/Interpolation/Bregman.lean`** (`9.11`, 4 `@[main_result]`)
   - Arbitrary real normed spaces `E`, reusing `bregmanDivergence` and `BregmanRegularizerOn`.
   - `bregman_relative_smooth_convex_interpolation_nec` (`[dragomir2022]`): necessity of the
     `(μ, L)`-relative-smooth / relative-strongly-convex Bregman interpolation inequalities and
     symmetrized Bregman monotonicity.
   - `bregman_convex_interpolation_suff` (`[dragomir2022]`): sufficiency of convex first-order
     interpolation via the polyhedral supremum `z ↦ sup_i (v i + g i (z - x i))`.
   - `bregman_relative_smooth_interpolation_iff` (`[dragomir2022]`): exact `iff` for
     `L`-relative-smooth upper-envelope interpolation via dual transformation `ψ = L h - f`.
   - `bregman_gradient_tight_rate_and_lower_bound` (`[dragomir2022]`): tight `O(1/k)` Bregman
     gradient upper bound `f (x k) - f w ≤ L D_ψ(w, x 0) / k` paired with an explicit `Ω(1/(k+1))`
     sharpness witness proving non-accelerability up to a constant factor.

3. **`OptimizationDynamics/Complexity/ResistingOracle.lean`** (`9.12`, 4 `@[main_result]`)
   - Unrestricted deterministic adaptive `T`-query first-order methods on real Hilbert spaces `H`
     (no linear-span restriction), plus bridge to `IsLinearSpanTrajectory`.
   - `resisting_oracle_indistinguishable_lower_bound` (`[nemirovski1983]`): adaptive transcript
     indistinguishability principle.
   - `orthogonal_subspace_resisting_oracle` (`[nemirovski1983]`): unit vector orthogonal to any `m`
     vectors when `¬ FiniteDimensional ℝ H ∨ m < Module.finrank ℝ H`.
   - `smooth_convex_multi_query_lower_bound_resisting` (`[nemirovski1983]`): unrestricted adaptive
     `T`-query `L R² / (32 (T + 1)²)` lower bound via the rotated quadratic-chain resisting oracle.
   - `resisting_oracle_zero_chain_reduction` (`[nemirovski1983]`): compatibility bridge with
     `IsLinearSpanTrajectory` (`OptimizationDynamics/Oracle/LinearSpan.lean`).

4. **`OptimizationDynamicsTest/Geometry/MonotoneBregmanOracleChecked.lean`**
   - Concrete witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 5)` plus `#print axioms` on all 12
     `@[main_result]` declarations.

New canonical BibTeX entries in `docs/references.bib`: `dragomir2022`, `nemirovski1983`, `ryu2020`.
