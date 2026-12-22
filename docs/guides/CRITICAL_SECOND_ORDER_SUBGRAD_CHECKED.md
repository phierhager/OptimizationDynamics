# General Criticality, Nonsmooth Second-Order Optimality, and Subgradient Methods (`6.01`, `6.02`, `6.13`)

This note documents the `Checked` formalizations completing the final three `Partial` entries of
Section 6 (`6.01`, `6.02`, and `6.13`):

- **Section `6.01` — General criticality notions**
  ([`GeneralCriticality.lean`](../../OptimizationDynamics/Nonconvex/GeneralCriticality.lean),
  `[mordukhovich2006]`, `[clarke1990]`, `[borwein1987]`):
  - `criticality_hierarchy_frechet_limiting_clarke`: on arbitrary real normed spaces `E`,
    `frechetSubdiff f x ⊆ limitingSubdiff f x ⊆ clarkeSubdiff f x` with no Lipschitz, completeness,
    or finite-dimensional assumptions.
  - `limiting_constrained_fermat_of_smooth`: smooth constrained local minima satisfy
    `-f' ∈ frechetNormalCone S x₀ ⊆ limitingNormalCone S x₀` on arbitrary real normed spaces `E`.
  - `limiting_fuzzy_sum_hilbert`: countable sequential fuzzy sum rule extracted from
    `frechetSubdiff_fuzzy_sum_hilbert` on arbitrary complete real Hilbert spaces `H`.
  - `limiting_constrained_fermat_hilbert`: constrained nonsmooth fuzzy-normal Fermat rule for
    locally Lipschitz objectives on arbitrary closed (possibly nonconvex) sets in complete real
    Hilbert spaces `H`.
  - `ekeland_frechet_eps_stationary_hilbert`: genuine `(11 * ε / δ)`-Fréchet-critical point
    existence for proper lower-semicontinuous extended-real objectives on complete real Hilbert
    spaces `H` (via `borwein_preiss_smooth_variational`).
  - `ekeland_variational_principle` and `ekeland_clarke_eps_stationary`: Banach-space Ekeland
    variational principle and `(ε / δ)`-Clarke-critical point existence for locally Lipschitz
    objectives (via the seminormed Clarke sum rule).

- **Section `6.02` — Nonsmooth and set-constrained second-order stationarity**
  ([`NonsmoothSecondOrder.lean`](../../OptimizationDynamics/Nonconvex/NonsmoothSecondOrder.lean),
  `[penot1998]`, `[bonnans2000]`):
  - `secondOrderTangentSet`: parabolic second-order tangent set `T²_S(x, d)` with tangent-cone
    inclusion `mem_posTangentConeAt_of_secondOrderTangent`.
  - `nonsmooth_second_order_necessary_directional`: parabolic second-order directional necessary
    condition on arbitrary real normed spaces `E`.
  - `set_constrained_second_order_necessary`: `C²` first- and second-order necessary conditions
    over ANY constraint set `S ⊆ H` on arbitrary real Hilbert spaces `H` (no convexity, closedness,
    LICQ, or finite dimensionality).
  - `finite_max_second_order_necessary`: second-order necessary condition for finite pointwise
    maxima of `C²` functions over arbitrary sets `S ⊆ H`.
  - `set_constrained_strict_saddle_not_min`: non-minimality from strictly negative parabolic
    curvature along any `w ∈ secondOrderTangentSet S x d`.
  - `convex_set_second_order_sufficient`: strict local quadratic growth on finite-dimensional real
    Hilbert spaces `H` (where unit-sphere compactness is essential) for arbitrary convex sets `S`.

- **Section `6.13` — Nonsmooth subgradient methods**
  ([`NonsmoothSubgradient.lean`](../../OptimizationDynamics/Convergence/Nonconvex/NonsmoothSubgradient.lean),
  `[polyak1964]`, `[zhang2020]`):
  - `polyak_subgradient_rate`: Fejér monotonicity and `O(1/√N)` best-iterate gap bound derived
    directly from the projected Polyak-stepsize subgradient iteration
    `x (k + 1) = P (x k - α k • g k)` on `s ⊆ H` with `g k ∈ subdifferentialOn f s (x k)`.
  - `polyak_subgradient_sharp_linear`: geometric convergence under sharp error bounds for the same
    projected Polyak-stepsize iteration.
  - `diminishing_subgradient_rate` and `diminishing_subgradient_ergodic_rate`: best-iterate and
    weighted ergodic `O((D² + M² ∑ α_k²) / ∑ α_k)` bounds derived from projected subgradient steps.
  - `stoch_convex_subgradient_rate`: expected weighted ergodic gap bound derived via the
    Bochner-integral one-step inequality for `x (k + 1) ω = Π (x k ω - α k • g k ω)` under an
    unbiased stochastic subgradient oracle and second-moment bound `∫ ‖g k ω‖² ∂P ≤ G²`.
  - `goldsteinSubdiff`, `IsGoldsteinStationary`, and `goldstein_limit_clarke_stationary`:
    Goldstein `(δ, ε)`-stationarity and exact limit `0 ∈ clarkeSubdiff f x` as `δ, ε → 0` on
    arbitrary real normed spaces `E` (zero finite-dimensionality or weak-star compactness).
  - `zhang_goldstein_inner_loop_step` and `zhang_goldstein_outer_complexity`: deterministic
    inner-loop contraction via Lebourg's nonsmooth mean value theorem
    (`exists_mem_openSegment_clarkeSubdiff_eq`) and termination at an actual `(δ, ε)`-Goldstein
    stationary point in at most `K ≤ 4 * (f x0 - lb) / (δ * ε)` outer steps and
    `m ≤ (K + 1) * (64 * L² / (9 * ε²))` total inner-loop contractions for arbitrary globally
    `L`-Lipschitz objectives bounded below on arbitrary complete real Hilbert spaces `H`.

## Verification

- Concrete theorem instantiations and `#print axioms` checks for all `@[main_result]` theorems
  are collected in
  [`CriticalSecondOrderSubgradChecked.lean`](../../OptimizationDynamicsTest/Convex/CriticalSecondOrderSubgradChecked.lean).
- New bibliography keys added to `docs/references.bib`: `bonnans2000`, `penot1998`, `zhang2020`
  (reusing existing `borwein1987`, `clarke1990`, `mordukhovich2006`, and `polyak1964`).
