# Mixed, linear, and nonlinear complementarity theory (`7.09`–`7.11`)

This note summarizes the formalization promoting roadmap entries **`7.09`**, **`7.10`**, and
**`7.11`** to **`Checked`** across arbitrary real normed, reflexive Banach, and complete real
Hilbert spaces:

## Modules

1. **`OptimizationDynamics/VI/MixedComplementarity.lean`** (`7.09`):
   - `IsMixedCP`, `prodDual`, `IsBoxMCP`, `fischerBurmeister`, `fbMerit`, `fbVectorMerit`,
     `IsP0SignReversal`.
   - `mixed_cp_iff_product_cone_vi` (`[facchinei2004]`): exact product-cone VI equivalence on
     arbitrary real normed spaces `E₁ × E₂`.
   - `box_mcp_iff_vi_and_residual` (`[facchinei2004]`): simultaneous equivalence between box MCPs,
     box VIs, and the clamping natural residual on `Icc l u`.
   - `fischer_burmeister_ncp_iff` (`[facchinei2004]`): scalar NCP characterization, vector merit
     equivalence, and zero-point Fréchet differentiability of `fbMerit`.
   - `fischer_burmeister_merit_stationary_iff_ncp` (`[facchinei2004]`): exact stationarity
     equivalence under `IsP0SignReversal Mᵀ`.
   - `mcp_existence_uniqueness_schur_hilbert` (`[facchinei2004]`): existence, uniqueness, and
     linear Schur-complement reduction for strongly monotone MCPs on arbitrary complete real
     Hilbert spaces `H₁ × H₂`.

2. **`OptimizationDynamics/VI/LinearComplementarity.lean`** (`7.10`):
   - `IsLCP`, `IsPMatrix`, `HasNoSignReversal`, `IsCopositive`, `IsStrictlyCopositive`,
     `IsCopositivePlus`.
   - `p_matrix_lcp_unique` (`[facchinei2004]`): uniqueness under `HasNoSignReversal`.
   - `p_matrix_lcp_lipschitz_and_error_bound` (`[facchinei2004]`): global sup-norm error bound and
     Lipschitz solution stability via compactness of the `ℓ^∞` unit sphere.
   - `p_matrix_lcp_exists_unique` (`[facchinei2004]`): Samelson–Thrall–Wesler existence and
     uniqueness proved by induction on `n`, Lipschitz continuity, and IVT.
   - `copositive_plus_lcp_existence` (`[facchinei2004]`): existence for strictly copositive and
     copositive-plus matrices under the Cottle–Pang–Stone recession condition via Tikhonov
     regularization `M + ε I`, Ky Fan compact-VI existence, and Bolzano–Weierstrass.
   - `hoffman_error_bound_polyhedron` (`[hoffman1952]`): classical Hoffman error bound on
     arbitrary infinite-dimensional complete real Hilbert spaces `H` via active-set Farkas duality
     and Carathéodory conic reduction.

3. **`OptimizationDynamics/VI/NonlinearComplementarity.lean`** (`7.11`):
   - `IsConeNCP`, `IsHilbertConeNCP`, `isConeNCP_iff_isVISolution`,
     `isHilbertConeNCP_iff_isVISolution`.
   - `cone_ncp_moreau_projection_iff` (`[facchinei2004]`): Moreau–Rockafellar equivalence between
     Hilbert cone NCPs, cone VIs, metric-projection fixed points, natural-residual zeros, and the
     Jordan-product characterization on `secondOrderCone H`.
   - `cone_ncp_karamardian_existence` (`[facchinei2004]`): reflexive Banach-space Karamardian
     existence for pseudomonotone pairing-coercive cone NCPs (plus
     `cone_ncp_exists_of_strictly_copositive_homog`).
   - `cone_ncp_strong_monotone_unique_and_error_bound` (`[facchinei2004]`): uniqueness, quadratic
     gap growth, and natural-residual error bound on arbitrary complete real Hilbert spaces.
   - `cone_ncp_positive_homogeneous_scaling` (`[facchinei2004]`): conic scaling and zero-solution
     uniqueness under strict copositivity on arbitrary real normed spaces.

4. **`OptimizationDynamicsTest/VI/ComplementarityChecked.lean`**:
   - Non-symmetric 2×2 `P`-matrix witness, Fischer–Burmeister evaluation witness, and
     `#print axioms` on all 14 `@[main_result]` declarations.
