# General Mean-Field Games and Lions Calculus (`20.09`, `20.10`, `20.12`, `20.20`, `20.21`)

This guide documents the Lean 4 / Mathlib formalization upgrading the five remaining `Partial`
Section 20 mean-field game and Wasserstein-differentiability entries to `Checked` at maximal
mathematical generality.

## Modules and Coverage

1. **`OptimizationDynamics/Game/MeanField/HilbertLions.lean` (`20.20` — Lions derivatives)**
   - **Arbitrary separable Hilbert spaces `H`**: replaces scalar `ℝ` (`Lions.lean`) with arbitrary
     `[NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
     [SecondCountableTopology H]` (`[CompleteSpace H]` where Bochner commutativity or `W₂`
     optimal-coupling existence is used) and native `L²(Ω, P; H) → P₂(H)` pushforward `law`.
   - **Coherent Hilbert Lions derivative (`HasHilbertLionsDerivativeAt`)**: proves automatic
     `MemLp g 2 μ` square integrability (`.memLp`), a.e. uniqueness (`.unique_ae`), sum/scalar/
     difference/chain rules (`.add`, `.smul`, `.sub`, `.comp`), `1`-Lipschitz contractivity
     (`lipschitz_law`), Bochner mean & variance gradients (`hasHilbertLionsDerivativeAt_variance`),
     `C^{1,1}` potential energy (`hasHilbertLionsDerivativeAt_potentialEnergy`), and `C^{1,1}`
     pairwise interaction energy via Fubini symmetry (`hasHilbertLionsDerivativeAt_interactionEnergy`).
   - **Fixed atomless-reference equivalence (`hasHilbertLionsDerivativeAt_iff_unitInterval`)**:
     on any `[StandardBorelSpace H]` separable real Hilbert space, constructs quantile/Borel
     inverse-transform realizations of arbitrary countable `L²(Ω, P; H)` sequences on
     `((0, 1), Lebesgue)` (`unitIntervalProb`), proving exact equivalence between coherent
     differentiability over all sample spaces `(Ω : Type, P)` and on `(0, 1)` alone.

2. **`OptimizationDynamics/Game/MeanField/WassersteinDifferentiability.lean` (`20.21` — Wasserstein differentiability)**
   - **Transport rays & `L²` curves**: linear transport path `transportPath μ V t := (id + t • V)# μ`,
     speed bound `dist (transportPath μ V t) μ ≤ |t| * ‖V‖` (`transportPath_dist_le`), directional
     `o(t)` Taylor expansion (`wasserstein_taylor_transport`), and arbitrary `L²`-curve chain rule
     (`hilbert_lions_chain_rule_l2_curve`).
   - **Intrinsic optimal-coupling `W₂` differentiability**: `IsOptimalWassersteinTwoCoupling`,
     general `o(W₂(μ, ν))` Taylor expansion over arbitrary optimal couplings from uniform `L²`-lift
     differentiability (`wasserstein_taylor_of_uniform_lift`), exact quadratic Taylor identity for
     the second moment (`secondMoment_wasserstein_taylor`), and explicit `O(W₂(μ, ν)²)` optimal-
     coupling Taylor bounds for `C^{1,1}` potential energies (`potential_energy_wasserstein_taylor`)
     and `C^{1,1}` pairwise interaction energies (`interaction_energy_wasserstein_taylor`).

3. **`OptimizationDynamics/Game/MeanField/LasryLionsMonotonicity.lean` (`20.09` — Lasry–Lions monotonicity)**
   - **Measure-space monotonicity & mixture calculus**: `llPairing F μ ν`, `IsLasryLionsMonotone`,
     `IsStrictLasryLionsMonotone`, convex mixtures `probMix μ ν t`, `IsMixtureConvex`, and
     `HasMixtureDerivative`.
   - **Convexity–monotonicity equivalence**: exact equivalence between mixture convexity of a
     potential `E` on `𝒟` and Lasry–Lions monotonicity of its first variation `F`
     (`mixture_convex_iff_lasry_lions_monotone`, plus strict equivalence
     `strict_mixture_convex_iff_strict_lasry_lions_monotone`).
   - **Canonical infinite-dimensional couplings**: Hilbert-space feature kernel monotonicity with
     exact `‖∫ Φ dμ - ∫ Φ dν‖_K²` identity (`hilbert_kernel_lasry_lions_monotone`) and monotone
     density-dependent local congestion (`density_congestion_lasry_lions_monotone`).

4. **`OptimizationDynamics/Game/MeanField/VariationalMFG.lean` (`20.10` & `20.12` — Variational MFGs & Uniqueness)**
   - **Variational MFGs (`20.12`)**: measure-space Nash equilibrium (`IsMeasureMFGEquilibrium`) ↔
     variational inequality (`IsMeasureMFGVI`), first-order equilibrium optimality for potential
     minimizers without convexity (`measure_mfg_equilibrium_of_isMinOn_potential`), full
     equilibrium ↔ global minimizer equivalence under Lasry–Lions monotonicity
     (`measure_mfg_equilibrium_iff_potential_minimizer`), and weak-compact existence on arbitrary
     compact sets `𝒞 ⊆ ProbabilityMeasure X` (`exists_measure_mfg_equilibrium_of_compact`) and
     compact Hausdorff Borel spaces via Prokhorov (`exists_measure_mfg_equilibrium_compact_space`).
   - **Equilibrium uniqueness (`20.10`)**: general measure-MFG uniqueness under strict Lasry–Lions
     monotonicity (`measure_mfg_unique_of_strict_lasry_lions_monotone`), and continuous-time
     HJB–Fokker–Planck MFG duality collapse (`hjb_fokker_planck_mfg_unique`), yielding both
     all-time density uniqueness (`hjb_fokker_planck_mfg_unique_measures`) and optimal-control /
     gradient collapse under strictly convex Hamiltonians (`hjb_fokker_planck_mfg_unique_gradients`).

## Generality and Mathematical Boundaries

- **Arbitrary separable Hilbert spaces `H`**: `HilbertLions.lean` and
  `WassersteinDifferentiability.lean` work over any separable real inner-product / Hilbert space `H`
  (no finite-dimensional `ℝ^d` or Euclidean restriction); `[CompleteSpace H]` is only assumed
  where Bochner-integral commutativity (`integral_inner`) or optimal-coupling existence is used.
- **Global `C^{1,1}` gradients vs. local growth**: `hasHilbertLionsDerivativeAt_potentialEnergy`,
  `hasHilbertLionsDerivativeAt_interactionEnergy`, `potential_energy_wasserstein_taylor`, and
  `interaction_energy_wasserstein_taylor` assume global `LipschitzWith L` gradients on `H`, ensuring
  unconditional `L²` integrability across all of `P₂(H)` (polynomial growth without global
  Lipschitz derivatives is outside this uniform hypothesis class).
- **Atomless equivalence & `L²` lift**: `hasHilbertLionsDerivativeAt_iff_unitInterval` uses
  standard Borel `ℝ`-embedding and quantile inverse-transform sampling on `((0, 1), Lebesgue)`;
  this relies on `[SecondCountableTopology H] [StandardBorelSpace H]`.
- **Weak HJB–Fokker–Planck PDE duality**: `hjb_fokker_planck_mfg_unique` takes the integrated
  weak HJB–Fokker–Planck duality pairing as a structured hypothesis (`hduality`) rather than
  re-formalizing second-order parabolic PDE existence/regularity, and derives the Lasry–Lions
  Bregman + monotonicity cancellation, density uniqueness, and control-gradient collapse from it.
- **Existing files preserved**: `Lions.lean`, `FinitePotential.lean`, `FiniteExistence.lean`,
  `FirstOrderLinearQuadratic.lean`, and `LawDependent.lean` remain untouched.
