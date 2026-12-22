# Section 5 Conic, Simplex, Hilbert-Cone, and Barrier Formalization (`5.01`–`5.04`, `5.06`)

This note summarizes the modules upgrading Section 5 roadmap entries `5.01`, `5.02`, `5.03`,
`5.04`, and `5.06` to full Hilbert/Banach and algorithmic generality:

## Modules

1. **`OptimizationDynamics/Convex/InfiniteConicDuality.lean` (`5.01`, `5.02`)**
   - Weak duality (`banach_conic_weak_duality`, `banach_lp_weak_duality`) and complementary
     slackness (`banach_conic_complementary_slackness`, `banach_lp_complementary_slackness`)
     for arbitrary real Banach spaces `X`, `Y`.
   - Strong duality and dual attainment under Robinson / Zowe–Kurcyusz algebraic-interior
     (`IsAlgebraicInterior` / `core`) qualifications, requiring neither reflexivity, finite
     dimensionality, surjectivity of `A`, nor nonempty topological interior of the cone `K`:
     `banach_conic_strong_duality_of_core`, `banach_conic_strong_duality_eq_of_core`,
     `banach_lp_strong_duality_of_core`, and `banach_conic_ineq_strong_duality_of_core`.
   - Citations: `[zowe1979]`, `[robinson1976]`.

2. **`OptimizationDynamics/Convex/SimplexAlgorithm.lean` (`5.01`)**
   - Basic feasible simplex bases (`SimplexBasis`), multipliers, reduced costs, optimality and
     unbounded-ray certificates, explicit pivot matrix updates (`pivot`, `pivot_rows`,
     `pivot_basisSet`, `pivot_basicSolution`, `pivot_cost`).
   - Deterministic Bland's anti-cycling rule (`blandStep`, `blandNext`, `blandSeq`,
     `IsBlandTerminal`) and finite termination theorem (`simplex_bland_terminates`).
   - Citations: `[bland1977]`.

3. **`OptimizationDynamics/Convex/HilbertCones.lean` (`5.03`, `5.04`)**
   - Complex Hermitian PSD cone `hermPSDCone n` on the real Hilbert space `HermMatrix n`
     under `⟪A, B⟫_ℝ = (A * B).trace.re`: `isSelfDualCone_hermPSDCone`,
     `herm_psd_complementary_slackness`, `mem_interior_hermPSDCone_iff`, and
     `herm_sdp_strong_duality_of_primalSlater`.
   - Infinite-dimensional real Banach space `SelfAdjointOp H` of bounded self-adjoint operators
     on an arbitrary real Hilbert space `H`, with closed convex pointed cone `operatorPSDCone H`,
     coercivity interior criterion `mem_interior_operatorPSDCone_of_coercive`, and Banach-space
     strong duality `operator_sdp_strong_duality_of_core`.
   - Infinite-dimensional Hilbert SOCP strong duality under algebraic-interior qualification
     (`hilbert_socp_strong_duality_of_core`, `hilbert_socp_ineq_strong_duality_of_core`).
   - Spin-factor Euclidean Jordan algebra on `WithLp 2 (ℝ × H)`: `socMul`, `socUnit`,
     `socMul_jordan`, `mem_secondOrderCone_iff_exists_sq`, `soc_spectral_decomposition`, and
     `soc_inner_eq_zero_iff_socMul_eq_zero`.
   - Citations: `[boyd2004]`, `[vandenberghe1996]`, `[zowe1979]`, `[robinson1976]`.

4. **`OptimizationDynamics/Convex/ConicBarriers.lean` (`5.06`)**
   - `lorentzBarrier_isSelfConcordantBarrier`: `-log(t² - ‖x‖²)` is a `2`-self-concordant
     barrier on the open Lorentz cone in any real inner product space `H`, proved via an
     explicit isometric Lorentz boost (`lorentzBoost`).
   - `logDetBarrier_isSelfConcordantBarrier`: `-log det(X)` is a `|n|`-self-concordant barrier
     on the open positive definite cone in `SymMatrix n`, proved via Jacobi's formula,
     spectral square-root congruence, and Frobenius submultiplicativity.
   - Citations: `[nesterov1994]`.

5. **Tests: `OptimizationDynamicsTest/Convex/ConicChecked.lean`**
   - Concrete instantiations of Bland termination, Banach conic strong duality, Hermitian and
     operator PSD cones, Hilbert Lorentz Jordan algebra identities, both barriers, and
     `#print axioms` checks for all 19 `@[main_result]` declarations.

## Verification

- `taskset -c 0-3 lake build --wfail` on all 4 library modules and `ConicChecked`.
- `taskset -c 0-3 lake lint --` on all 4 library modules.
- `taskset -c 0-3 lake shake --fix` on all 4 library modules and `ConicChecked`.
- `python3 scripts/lean_headers.py --check`, `python3 scripts/bibtex.py --check docs/references.bib`,
  and `python3 scripts/check_scholarly_content.py`.
