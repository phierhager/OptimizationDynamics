# PALM/iPALM, General DCA, and Inexact/Stochastic MM/MISO (`6.08`–`6.10`)

This note documents the formalization deepening roadmap entries `6.08` (block-coordinate
minimization), `6.09` (difference-of-convex programming), and `6.10` (majorization–minimization)
to full real Hilbert-space generality without finite-dimensionality assumptions.

## Modules

- **`OptimizationDynamics.Convergence.BlockCoordinate.PALM`** (`6.08`,
  [bolte2014], [pock2016]):
  - Multi-block composite extended-real objective `palmObj H f x = (H x : EReal) + ∑ i, f i (x_i)`
    on `PiLp 2 E` of **arbitrary real Hilbert spaces** `E : Fin (m + 1) → Type*`.
  - `IsPALMStep`, `palm_sufficient_decrease` (Lemma 3), `palm_residual_le` (Lemma 4, actual
    norm-limiting subgradient via `mem_frechetSubdiff_sum_piLp_iff` and
    `mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt`), `palm_comparison_le`, `palm_residual_rate`
    (`O(1/N)` without compactness or KL), `palm_kl_convergence` (Theorem 1), and
    `palm_kl_rate_trichotomy` (finite at `θ = 0`, geometric on `(0, 1/2]`, polynomial on
    `(1/2, 1)`).
  - Multi-block inertial PALM (`IsIPALMStep`): `ipalm_lyapunov_descent` (Lemma 3.1) and
    `ipalm_residual_rate` (`O(1/N)` squared-step decay).

- **`OptimizationDynamics.Nonconvex.DCAGeneral`** (`6.09`,
  [toland1979], [tao1997], [attouch2013]):
  - Toland–Singer duality via `fenchelConjugateOn`: `toland_duality_iff_lower_bound`,
    `toland_duality_sInf_eq`, `dca_dual_monotone_sandwich`, and `dca_primal_dual_tendsto_same`.
  - Infinite-dimensional Hilbert cluster stationarity: `dca_weak_cluster_stationarity_hilbert`
    (removes `[FiniteDimensional ℝ H]` using Eberlein–Šmulian weak sequential compactness of closed
    balls) and `dca_cluster_stationarity_of_compact_dual`.
  - Rates and nonsmooth bridges: `dca_strong_convexity_rate` (`O(1/N)`),
    `dc_critical_directional_ineq`, and `dc_critical_mem_frechet_and_limiting` (Fréchet,
    norm-limiting, and Clarke subdifferential membership).
  - Inertial proximal DCA (`IsInertialDCAStep`): `inertial_dca_lyapunov_descent` and
    `inertial_dca_rate` (`O(1/N)`).
  - KL convergence and exponent rates for DCA in arbitrary real Hilbert spaces:
    `dca_kl_convergence` and `dca_kl_rate_trichotomy`.

- **`OptimizationDynamics.Nonconvex.StochasticMM`** (`6.10`,
  [razaviyayn2013], [mairal2013], [attouch2013]):
  - Inexact MM (`IsInexactMMSequence`): `inexact_mm_descent`, `inexact_mm_sufficient_decrease`,
    `inexact_mm_residual_rate` (`O(1/N)` with cumulative tolerance `∑ ε_k ≤ E`),
    `inexact_mm_cluster_stationarity`, and `inexact_mm_rel_kl_convergence` (relative inexactness
    `η < μ / 8`).
  - First-order surrogates (`IsFirstOrderSurrogateOn`): `firstOrderSurrogate_grad_norm_le` and
    `firstOrderSurrogate_grad_rate` (`O(1/N)` squared gradient norm).
  - Stochastic MM on arbitrary probability spaces and real Hilbert spaces:
    `stochastic_mm_one_step_expected`, `stochastic_mm_const_step_rate`,
    `stochastic_mm_sqrt_t_rate` (`O(T^{-1/2})` expected squared gradient norm), and
    `stochastic_mm_diminishing_rate`.
  - Incremental MISO (`misoAnchorUpdate`, `misoAnchorPrefix`, `misoAnchorSeq`):
    `miso_one_step_contraction` and `miso_expected_linear_rate` (exact geometric contraction
    `(1 - (1 - q) / n) ^ k` over `Measure.infinitePi`).

## Regression Tests

- `OptimizationDynamicsTest.DCAMMPALMChecked`: concrete two-block coupled nonsmooth `PALM`
  descent test, concrete DCA primal–dual monotone sandwich and `O(1/N)` rate, and concrete
  `Measure.infinitePi` two-term MISO expected linear rate (`(5 / 8) ^ k * 2`).

## Primary References

- Bolte, Sabach, & Teboulle (2014), *Math. Program.* 146, 459–494 (`[bolte2014]`).
- Pock & Sabach (2016), *SIAM J. Imaging Sci.* 9(4), 1756–1787 (`[pock2016]`).
- Toland (1979), *Arch. Rational Mech. Anal.* 71(1), 41–61 (`[toland1979]`).
- Pham Dinh Tao & Le Thi Hoai An (1997), *Acta Math. Vietnam.* 22, 289–355 (`[tao1997]`).
- Mairal (2013), *ICML / PMLR* 28(3), 783–791 (`[mairal2013]`).
- Razaviyayn, Hong, & Luo (2013), *SIAM J. Optim.* 23(2), 1126–1153 (`[razaviyayn2013]`).
- Attouch, Bolte, & Svaiter (2013), *Math. Program.* 137, 91–129 (`[attouch2013]`).
