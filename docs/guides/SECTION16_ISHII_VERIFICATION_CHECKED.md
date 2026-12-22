# Section 16: Unconditional Crandall–Ishii Lemma, Perron Existence, and Viscosity Verification (`16.12`–`16.13`)

This note documents the Lean 4 formalization upgrading roadmap entries **`16.12`** and **`16.13`**
from `Partial` to `Checked` on top of the approved Section 16 base (`94180bf`: `16.10`–`16.11`
`Checked`, `16.12` `Partial`).

## Scope and Mathematical Architecture

All modules live under `OptimizationDynamics/OptimalControl/Stochastic/` without modifying
`MultidimGenerator.lean`, `MultidimHJB.lean`, `MultidimViscosity.lean`, or any shared index file.

### Finite-Dimensional Essentiality

All Alexandrov–Jensen and Crandall–Ishii results are formalized on
`MultiState d = EuclideanSpace ℝ (Fin d)`. Finite dimension is mathematically essential here:
Alexandrov's twice-differentiability theorem, Rademacher's theorem, Vitali covering bounds, and
Lebesgue-measure positivity in Jensen's lemma do not hold in infinite-dimensional Hilbert or
Banach spaces.

### Modules Added

1. **`MultidimAlexandrov.lean`** (`16.12` foundation, from first principles):
   - Lusin's condition `(N)` for Lipschitz maps (`volume_image_eq_zero_of_lipschitzOn`) via
     Hausdorff measure scaling.
   - Hahn–Banach subgradients of continuous convex functions on open sets
     (`exists_subgradient_of_convexOn_open`).
   - **Jensen's Lemma** (`jensen_lemma_pos_measure`, `[crandallishii1992]` Lemma A.3): positive
     Lebesgue measure of the upper contact set of any continuous `C`-semiconvex function with a
     strict quadratic maximum.
   - Moreau–Yosida resolvent (`moreauResolvent`), firm nonexpansiveness, global `1`-Lipschitzness,
     slab volume bound (`volume_slab_le`), and Lipschitz Sard lemma at singular points
     (`volume_image_singular_eq_zero`).
   - **Alexandrov's Theorem** (`alexandrov_convex_lipschitz_ae` and `alexandrov_twice_diff_ae`,
     `[crandallishii1992]` Theorem A.2; `[evans2010]` Theorem 6.4): almost-everywhere second-order
     Taylor expansion with symmetric Hessian for locally semiconvex functions on open balls.

2. **`MultidimViscosityIshii.lean`** (`16.12` engine):
   - Elliptic and parabolic second-order semijets and their closures
     (`IsMultiEllipticSuperjetClosure`, `IsMultiEllipticSubjetClosure`,
     `IsMultiParabolicSuperjetClosure`, `IsMultiParabolicSubjetClosure`) plus closure stability
     lemmas for continuous Hamiltonians.
   - Symmetric matrix entry bounds and subsequence compactness (`exists_subseq_symm_matrix`).
   - Exact space-time-to-parabolic Taylor projection (`parabolic_superjet_of_spacetime_taylor`).
   - Coupled-pair Jensen–Alexandrov engine (`jensen_alexandrov_coupled_pair`) on
     `MultiState (n + n)`.

3. **`MultidimCrandallIshii.lean`** (`16.12` Theorems 3.2, 3.3):
   - Spatial sup-convolution (`multiSupConvSpace`), semiconvexity, continuity, and Crandall–Ishii
     Lemma A.5 jet transfer (`multiSupConvSpace_taylor_transfer`).
   - **`multi_elliptic_crandall_ishii_continuous`** (`[crandallishii1992]` Theorem 3.2):
     unconditional Crandall–Ishii matrix inequality `IsCrandallIshiiMatrixIneq α X Y` for
     *arbitrary continuous* functions `u, v : MultiState d → ℝ` via the exact `ε = 1 / (3 α)`
     sup-convolution shift and Cauchy–Schwarz (`‖ξ - η‖² ≤ 3 (‖a - b‖² + ‖a - ξ‖² + ‖b - η‖²)`).
   - **`multi_elliptic_viscosity_comparison`** (`[crandallishii1992]` Theorem 3.3): unconditional
     elliptic comparison principle for arbitrary continuous subsolution and supersolution pairs and
     arbitrary state-dependent diffusion.

4. **`MultidimParabolicComparison.lean`** (`16.12` Theorems 8.2, 8.3):
   - **`multi_parabolic_ishii_semiconvex_doubled`** (`[crandallishii1992]` Theorem 8.3):
     discharges the parabolic Crandall–Ishii matrix pairing (with closure jets, exact time-slope
     relation `a - b = -(δ / tstar²)`, and `IsCrandallIshiiMatrixIneq α X Y`) directly on
     `MultiState (1 + d)`, accounting for the concavity of `t ↦ -δ / t` by applying
     `jensen_alexandrov_coupled_pair` with `C_tot = C + 2 δ / (tstar / 2)³`.
   - **`multi_viscosity_comparison_semiconvex`**: parabolic viscosity comparison `u ≤ v` on
     `[0, T] × closedBall 0 R` proved directly from `multi_parabolic_ishii_semiconvex_doubled`
     with no assumed `HasParabolicIshii` hypothesis.

5. **`MultidimPerronAux.lean` & `MultidimPerron.lean`** (`16.12` Theorem 4.1):
   - Upper and lower semicontinuous envelopes (`uscEnv`, `lscEnv`), barrier pinning, Perron
     admissible family (`perronFamily`), candidate (`perronCandidate`), smooth bump subsolution,
     and local gluing helper (`MultidimPerronAux.lean`).
   - **`multi_perron_existence_unique`** (`[crandallishii1992]` Theorem 4.1): Perron's method
     existence and uniqueness of a continuous viscosity solution `W` trapped between continuous
     barriers `u_sub ≤ W ≤ u_sup` agreeing on the parabolic boundary, proved via
     `√((s - t₀)² + η²)` smoothing for the USC envelope subsolution lemma and a quadratic bump
     function for the LSC envelope supersolution lemma.

6. **`MultidimViscosityVerification.lean`** (`16.13` Checked):
   - Smooth touch-above/touch-below parabolic semijet inclusions
     (`multi_smooth_touch_above_mem_superjet`, `multi_smooth_touch_below_mem_subjet`) and test
     function inequalities (`multi_viscosity_subsolution_touch_test`,
     `multi_viscosity_supersolution_touch_test`).
   - **`multi_hjb_verification_supersolution`** (`[yongzhou1999]` Chapter 4): classical `C^{1,2}`
     supersolution upper bound along any controlled `IsMultiSDESolution`.
   - **`multi_viscosity_approx_subsolution_lower_bound`** (`[zhou1997]` Theorem 3.1): nonsmooth
     viscosity verification lower bound via vanishing-defect `C^{1,2}` approximate subsolutions.
   - **`multi_viscosity_verification_optimality`** (`[flemingrishel1975]` Chapter VI): two-sided
     verification optimality over all admissible `IsMultiSDESolution` trajectories starting at `x₀`.
   - **`multi_dpp_is_viscosity_subsolution_const_ctrl`** (`[yongzhou1999]` Chapter 5): right-limit
     derivation of the HJB viscosity subsolution inequality from the backward stochastic DPP and
     `controlled_multi_dynkin_trace` along constant controls.

## Roadmap Upgrades

| ID | Old Status | New Status | Key Theorems |
| --- | --- | --- | --- |
| `16.12` | `Partial` | `Checked` | `multi_elliptic_crandall_ishii_continuous`, `multi_elliptic_viscosity_comparison`, `multi_parabolic_ishii_semiconvex_doubled`, `multi_viscosity_comparison_semiconvex`, `multi_perron_existence_unique` |
| `16.13` | `Partial` | `Checked` | `multi_hjb_verification_supersolution`, `multi_viscosity_approx_subsolution_lower_bound`, `multi_viscosity_verification_optimality`, `multi_dpp_is_viscosity_subsolution_const_ctrl` |

## Citation Verification

- `crandallishii1992`, `evans2010`, `flemingrishel1975`, `yongzhou1999`: reused from `docs/references.bib`.
- `zhou1997` (Zhou, Yong, Li, *SIAM J. Control Optim.* 35(1), 243–253, 1997,
  DOI `10.1137/S0363012995279973`): added to `docs/references.bib` in canonical alphabetical order.
