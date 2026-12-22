# Section 16 Multidimensional Stochastic HJB and Second-Order Viscosity (`16.10`–`16.12`)

This note documents the Lean modules upgrading Section 16 roadmap entries **`16.10`** and
**`16.11`** from `Partial` to `Checked`, and advancing **`16.12`** (which remains `Partial`
pending Alexandrov–Jensen `HasParabolicIshii` and Perron existence) on branch
`work/p0-sec16-hjb-viscosity-checked`.

## Scope and Cross-References

| Entry | New Module | Existing Related Modules | Core Results |
| :--- | :--- | :--- | :--- |
| **`16.10`** | `OptimizationDynamics/OptimalControl/Stochastic/MultidimGenerator.lean` | `GeneratorHJB.lean`, `Probability/Multidim/LyapunovFokkerPlanck.lean` | Multidimensional controlled diffusion generator in covariance-Hessian trace form `∂_t F + D_x F(b) + ½ Tr(D²F (σ σᵀ))`, controlled Wiener Dynkin formula (trace form & stopped form), compensated martingale-problem identity, and compensated Lévy–Itô jump-measure integral generator with exact integrability and positive-maximum-principle monotonicity. |
| **`16.11`** | `OptimizationDynamics/OptimalControl/Stochastic/MultidimHJB.lean` | `GeneratorHJB.lean`, `DynamicProgramming.lean` | Multidimensional backward stochastic HJB Hamiltonian `H(t, x, p, X)`, Loewner/PSD degenerate ellipticity, measurable Berge feedback selection over compact Polish action spaces, global `C^{1,2}` verification on `MultiState d`, and global Lipschitz/midpoint-semiconcave regularity of the value function. |
| **`16.12`** | `OptimizationDynamics/OptimalControl/Stochastic/MultidimViscosity.lean` | `GeneratorHJB.lean`, `PDE/Viscosity/Basic.lean` | Arbitrary finite-dimensional `MultiState d` parabolic second-order semijets `𝒫^{2,±}_Q`, classical-to-viscosity consistency, lattice (`sup`/`inf`) and pointwise `sSup` stability, sup-convolution approximation bounds, smooth-pair Crandall–Ishii block matrix inequality, variable-doubling viscosity-vs-viscosity comparison on bounded cylinders `[0, T] × closedBall 0 R`, and uniqueness. |

## Generality Boundaries

- **`16.10` (`MultidimGenerator.lean`):** Controlled diffusion Dynkin identities hold on
  arbitrary filtered probability spaces `(Ω, mΩ, ℱ, μ)` with arbitrary `m`-dimensional orthogonal
  filtered Brownian systems `W : Fin m → ℝ≥0 → Ω → ℝ`, arbitrary `ℱ₀`-measurable `L²` initial
  states `X₀`, arbitrary state dimension `d`, and arbitrary control type `U`. The compensated
  Lévy–Itô jump generator `levyJumpGenerator` holds on arbitrary measurable jump spaces `(E, ν)`
  with general small-jump truncation sets `S₀`.
- **`16.11` (`MultidimHJB.lean`):** Degenerate ellipticity holds for any compact nonempty control
  set `U_set`; measurable Berge feedback selection holds for any compact nonempty Polish metric
  Borel control space `U`; global verification holds on arbitrary `d`-dimensional states and
  `m`-dimensional Brownian noise.
- **`16.12` (`MultidimViscosity.lean`):** Semijets, consistency, stability, sup-convolution
  bounds, smooth-pair Crandall–Ishii matrix inequality, and variable-doubling comparison hold for
  all finite dimensions `MultiState d = EuclideanSpace ℝ (Fin d)`. Because the finite-dimensional
  Alexandrov–Jensen theorem (a.e. twice differentiability of convex functions in `ℝ^d`) is not
  yet in Mathlib, the matrix pairing step from a local maximum of the backward-parabolic doubled
  function `u(t, x) - v(t, y) - (α / 2) ‖x - y‖² - δ / t` on `(0, T] × closedBall 0 R ×`
  `closedBall 0 R` is factored cleanly as the explicit hypothesis `HasParabolicIshii T R u v`
  (proved outright for smooth `C²` pairs in `multi_crandall_ishii_smooth_pair`).

## Verification

Regression tests and `#print axioms` checks for all 12 `@[main_result]` theorems live in
`OptimizationDynamicsTest/OptimalControl/Section16HJBChecked.lean`.

Standard citations used (already in `docs/references.bib`): `[flemingrishel1975]`,
`[yongzhou1999]`, and `[crandallishii1992]`.
