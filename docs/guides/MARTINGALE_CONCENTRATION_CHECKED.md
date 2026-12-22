# Checked martingale CLT, sharp Freedman/Bernstein, and Abbasi-Yadkori self-normalized concentration

Seven modules under `OptimizationDynamics/Foundations/Probability/Martingale/` establish full-generality
results for items **4.15**, **4.16**, and **4.17** on arbitrary filtered probability spaces, with
no global boundedness assumption on increments or variance proxies and no `sorry` or extra axioms.

## Shared engine: extended-real Ville inequality

[ENNRealVille.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/ENNRealVille.lean)
proves `MeasureTheory.ennreal_supermartingale_ville` and `ennreal_supermartingale_ville_real` for
nonnegative `ℝ≥0∞`-valued adapted processes satisfying
`∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ` for every `ℱ n`-measurable set `A`.
By decomposing the crossing event into disjoint first-hitting sets, this avoids any global
integrability or finiteness assumption on `M`. The helper `lintegral_set_exp_step_le` lifts
conditional MGF inequalities directly to `ℝ≥0∞` exponential supermartingales using simple-function
approximation and monotone convergence, so Tonelli's theorem applies cleanly to continuous Laplace
mixtures.

## 4.15 — Triangular-array Lindeberg–Feller martingale CLT

[LindebergCLT.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/LindebergCLT.lean)
proves `OptimizationDynamics.triangular_martingale_lindeberg_clt` (Brown 1971; Dvoretzky 1972;
Hall & Heyde 1980, Theorem 3.2):

- Each row `n` lives on an arbitrary filtered probability space `(Ω n, mΩ n, μ n, ℱ n)` with
  arbitrary row length `k n`.
- Increments `ξ n j` are `ℱ n (j + 1)`-measurable, `MemLp (ξ n j) 2 (μ n)`, and conditionally
  centered (`(μ n)[ξ n j | ℱ n j] =ᵐ[μ n] 0`). **No uniform boundedness is assumed.**
- The actual conditional variance sum `V n = ∑_{j < k n} E[(ξ n j)² | ℱ n j]` converges in
  probability to a deterministic `v : ℝ≥0` (including the degenerate case `v = 0`).
- For every `ε > 0`, the **conditional Lindeberg sum**
  `∑_{j < k n} E[(ξ n j)² 1_{|ξ n j| > ε} | ℱ n j]` converges in probability to `0`.
- Conclusion: `∑_{j < k n} ξ n j` converges in distribution to `gaussianReal 0 v`.

A corollary `triangular_martingale_lindeberg_clt_of_integral` derives the same conclusion from the
unconditional Lindeberg condition `∑_{j < k n} E[(ξ n j)² 1_{|ξ n j| > ε}] → 0` via Markov's
inequality and the tower property.

The proof stops the conditional variance predictably at level `a = v + 1` using
`I_{n,j} = 1_{∑_{i ≤ j} σ_{n,i}² ≤ a}`, obtaining bounded total predictable variance `Ṽ_n ≤ a`,
global quadratic-plus-cubic imaginary exponential bounds
(`norm_exp_mul_I_sub_quadratic_lindeberg`), the global compensation estimate
`abs_exp_mul_one_sub_sub_one_le_global` (`|e^q(1 - q) - 1| ≤ (q²/2) e^q` for all `q ≥ 0`), a
dense rational rotation proof of `‖μ[f | m]‖ ≤ μ[‖f‖ | m]` a.s., and Lévy convergence.

## 4.16 — Sharp one-sided Freedman/Bernstein and unbounded sub-exponential Bernstein

[SharpFreedman.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/SharpFreedman.lean)
removes the two-sided bound and conservative constants from earlier bounds. Under only a
**one-sided** upper bound `d_k ≤ M` a.s. and `MemLp (d_k) 2 μ`:

- **Bennett–Freedman** (`one_sided_bennett_freedman`):
  `P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-(v / M²) · h(M t / v))`,
  where `h(u) = (1 + u) log(1 + u) - u` and `V_N = ∑_{k<N} E[d_k² | ℱ_k]`.
- **Sharp one-sided Freedman** (`one_sided_freedman_sharp`):
  `P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-t² / (2 (v + M t / 3)))` for all `M, v, t ≥ 0`
  (including the degenerate boundary cases `t = 0`, `v = 0`, and `M = 0`).
- **Sharp one-sided finite-horizon Bernstein** (`one_sided_bernstein_sharp`) and
  **sharp two-sided Freedman** (`two_sided_freedman_sharp`) with prefactor `2`.

[SubexpBernstein.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/SubexpBernstein.lean)
proves **unbounded conditional sub-exponential Freedman and Bernstein inequalities** with no
boundedness assumption on increments `d_n` or predictable variance proxies `W_n`:

- `conditional_subexp_freedman`: for `0 ≤ b` and predictable `W_n ≥ 0` with
  `μ[exp(λ d_n) | ℱ_n] ≤ exp(λ² W_n / (2 (1 - b λ)))` for `0 ≤ λ, b λ < 1`,
  `P(∃ N, t ≤ ∑_{k<N} d_k ∧ ∑_{k<N} W_k ≤ v) ≤ exp(-t² / (2 (v + b t)))` for all `v, t ≥ 0`.
  Predictable variance truncation `I_k = 1_{∑_{j ≤ k} W_j ≤ v}` combined with
  `ennreal_supermartingale_ville_real` eliminates any global integrability assumption.
- `condExp_exp_mul_le_of_bernstein_moments`: derives both exponential integrability and the
  conditional sub-exponential MGF bound from the classical moment condition
  `μ[|d|^k | m] ≤ (k! / 2) W b^(k - 2)` for all `k ≥ 2`.
- Two-sided (`conditional_subexp_freedman_two_sided`) and deterministic-variance finite-horizon
  (`conditional_subexp_bernstein`) corollaries.

## 4.17 — Unbounded sub-Gaussian, vector, matrix, and Hilbert Abbasi-Yadkori bounds

[SelfNormalizedSubGaussian.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/SelfNormalizedSubGaussian.lean)
proves the exact 1D Gaussian Laplace mixture identity (`lintegral_gaussian_laplace_mixture_1d`) and
time-uniform self-normalized bound (`self_normalized_subgaussian_bound`) for unbounded
conditionally sub-Gaussian martingale differences with predictable variance proxies `W_n ≥ 0`:

`P(∃ N, |S_N| ≥ √(2 (V_N + λ₀) log(√((V_N + λ₀) / λ₀) / δ))) ≤ δ`.

[VectorSelfNormalized.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/VectorSelfNormalized.lean)
proves:

- `lintegral_multivariate_gaussian_laplace`: exact `d`-dimensional Gaussian Laplace integral
  via the spectral theorem (`Matrix.IsHermitian.spectral_theorem`), translation invariance,
  orthogonal invariance (`Real.map_matrix_volume_pi_eq_smul_volume_pi`), and product Gaussian
  integration.
- `abbasi_yadkori_vector_self_normalized`: Abbasi-Yadkori–Pál–Szepesvári (2011) Theorem 1 for
  predictable `X_k : Ω → Fin d → ℝ` and unbounded conditionally `R`-sub-Gaussian scalar noise `ξ_k`:
  `P(∃ N, S_Nᵀ V_N⁻¹ S_N ≥ 2 R² log(√(det V_N / λ₀^d) / δ)) ≤ δ`,
  where `V_n = λ₀ I_d + ∑_{k<n} X_k X_kᵀ`.
- `posDef_det_le_trace_div_pow` and `abbasi_yadkori_vector_trace_bound`: AM–GM determinant–trace
  corollary in terms of `∑_{k<N} ‖X_k‖₂²`.

[MatrixHilbertSelfNormalized.lean](../../OptimizationDynamics/Foundations/Probability/Martingale/MatrixHilbertSelfNormalized.lean)
extends this to:

- `abbasi_yadkori_matrix_frobenius_bound`: sharp matrix self-normalized Frobenius-norm
  concentration (no union-bound `log m` loss!) via the exact product Gaussian Laplace mixture over
  `Θ ∈ ℝ^{d × m}` for conditionally `R`-sub-Gaussian vector noise `Y_k : Ω → Fin m → ℝ`:
  `P(∃ N, ∑_{j < m} (S_N j)ᵀ V_N⁻¹ (S_N j) ≥ 2 R² log(√(det V_N / λ₀^d)^m / δ)) ≤ δ`.
- `abbasi_yadkori_hilbert_subspace_bound`: projected time-uniform Abbasi-Yadkori concentration for
  predictable features `X_k : Ω → H` in an arbitrary real inner product space `H`.

## Regressions

- [OptimizationDynamicsTest/Core/SharpFreedman.lean](../../OptimizationDynamicsTest/Core/SharpFreedman.lean)
- [OptimizationDynamicsTest/Core/LindebergCLT.lean](../../OptimizationDynamicsTest/Core/LindebergCLT.lean)
- [OptimizationDynamicsTest/Core/VectorSelfNormalized.lean](../../OptimizationDynamicsTest/Core/VectorSelfNormalized.lean)
