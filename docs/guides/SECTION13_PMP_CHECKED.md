# Section 13 Pontryagin Maximum Principle, Adjoints, and Sufficiency (`13.15`–`13.17`)

This document summarizes the `Partial` → `Checked` upgrades for roadmap entries
`13.15` (adjoint equations), `13.16` (Pontryagin maximum principle), and `13.17`
(sufficient optimality conditions), building on the existing `OptimalControl`
infrastructure (`Caratheodory.lean`, `Variations.lean`, `Pontryagin.lean`) and
following the sign conventions of `[clarke1990]` and `[vinter2000]`.

## Modules Added

| Module | Roadmap ID | Main Theorems (`@[main_result]`) |
| --- | --- | --- |
| `OptimizationDynamics/OptimalControl/MeasureAdjoint.lean` | `13.15` | `isMeasureAdjointCostate_zero_iff`, `existsUnique_measure_adjoint_costate`, `rightContinuous_of_isMeasureAdjointCostate`, `boundedVariation_of_isMeasureAdjointCostate`, `measure_adjoint_duality` |
| `OptimizationDynamics/OptimalControl/RadonFritzJohn.lean` | `13.15`, `13.16` | `exists_radon_multiplier_fritz_john`, `exists_radon_multiplier_slater` |
| `OptimizationDynamics/OptimalControl/ConstrainedPontryagin.lean` | `13.16` | `state_constrained_convex_pmp`, `free_terminal_time_pmp_autonomous`, `endpoint_constrained_pmp_nonconvex` |
| `OptimizationDynamics/OptimalControl/NonsmoothSufficiency.lean` | `13.17` | `clarke_mangasarian_sufficient_optimality`, `clarke_arrow_sufficient_optimality`, `clarke_free_terminal_time_sufficient`, `banach_clarke_arrow_sufficient_optimality` |
| `OptimizationDynamicsTest/OptimalControl/Section13PMPChecked.lean` | `13.15`–`13.17` | Concrete non-vacuous witnesses and `#print axioms` checks for all 14 main results |

## Summary of Results

### `13.15` Measure-Valued Adjoint Equations and Banach–Riesz Multipliers
* **`MeasureAdjoint.lean`**: Extends `IsAdjointCostate` on arbitrary real Hilbert
  spaces `H` to Lebesgue–Stieltjes measure-valued backward adjoint equations
  `p(t) = p_b + ∫_t^b (A(s)* p(s) - g(s)) ds - ∫_{(t, b]} η(s) dμ(s)` driven by a
  finite Borel measure `μ` and bounded measurable vector field `η`. Proves
  existence and uniqueness via a Bielecki exponential weight contraction,
  right-continuity (càdlàg regularity), bounded variation `BoundedVariationOn p (Icc a b)`,
  zero-measure equivalence with `IsAdjointCostate`, and exact Fubini duality
  against Carathéodory linearized state trajectories.
* **`RadonFritzJohn.lean`**: Combines geometric Hahn–Banach separation with the
  Riesz–Markov representation theorem on compact Hausdorff spaces `X` to prove an
  infinite-dimensional Fritz–John multiplier theorem (`exists_radon_multiplier_fritz_john`)
  handling affine equalities, finitely many `C¹` inequalities, and a compact-path
  inequality `G_path(v) ≤ 0` (covering both normal and abnormal cases), together
  with its Slater Lagrange multiplier specialization (`exists_radon_multiplier_slater`).

### `13.16` Constrained, Free-Terminal-Time, and Nonconvex Endpoint PMP
* **`state_constrained_convex_pmp`**: Composes `exists_radon_multiplier_fritz_john`,
  `existsUnique_measure_adjoint_costate`, and `measure_adjoint_duality` to obtain a
  nontrivial multiplier tuple `(λ₀, ν_eq, ν_ineq, μ, p)` with complementary slackness,
  `BV` right-continuous measure-valued adjoint costate, and Hamiltonian variational
  inequality over convex continuous controls `K ⊆ C([a, b], V)`.
* **`free_terminal_time_pmp_autonomous`**: Establishes the autonomous Hamiltonian
  transversality identity `H(T*, x*(T*), u*(T*), p(T*)) = ∂_T Φ` for free terminal
  time `T* ∈ (a, T_max)` under terminal stopping/extension optimality.
* **`endpoint_constrained_pmp_nonconvex`**: Applies Ekeland's variational principle
  to the penalized endpoint functional `endpointPenalty`, extracts a unit-sphere
  multiplier subsequence in `S^{m + r}`, and passes to the limit to obtain a
  nontrivial normal-or-abnormal multiplier tuple, complementary slackness, adjoint
  costate, and global a.e. Hamiltonian maximization on nonconvex control sets `U_set`.

### `13.17` Nonsmooth Clarke–Hamiltonian Sufficient Optimality
* **`clarke_mangasarian_sufficient_optimality`**: Hilbert-space Bolza sufficiency
  for locally Lipschitz convex terminal costs and terminal inequalities (with Clarke
  subgradients), state-path inequality constraints driven by a finite Borel measure
  and `BV` measure adjoint, and jointly concave possibly nonsmooth Hamiltonians.
* **`clarke_arrow_sufficient_optimality`**: Drops convexity of `U_set` using Clarke
  supergradients of the negated maximized Hamiltonian `-H⁰`.
* **`clarke_free_terminal_time_sufficient`**: Free-terminal-time Clarke–Arrow
  sufficiency over `T ∈ [a, T_max]` (handling both `T ≥ T*` and `T < T*`).
* **`banach_clarke_arrow_sufficient_optimality`**: Full Banach-space Clarke–Arrow
  sufficiency on an arbitrary real Banach space `E` with dual-valued measure adjoint
  `p : ℝ → StrongDual ℝ E` (`IsBanachMeasureAdjointCostate`) and no convexity
  assumption on `U_set`.

## References
* `[clarke1990]` F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990.
* `[vinter2000]` R. Vinter, *Optimal Control*, Birkhäuser, 2000.
