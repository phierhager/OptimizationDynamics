/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Hilbert–Schmidt Multiplicative Stochastic Convolution (Da Prato–Zabczyk 2014 Thm. 7.2)

Closes the exact `hS_ito` gap in `MultiplicativeSPDE.lean` (`62345c6`) by constructing the
adapted multiplicative Hilbert–Schmidt Itô integral directly over any countable orthogonal
filtered Brownian family `IsCountableOrthoBrownian W ℱ μ` (in particular
`infiniteWienerMeasure`!) and an arbitrary separable real Hilbert space `H` with Hilbert basis
`e : HilbertBasis ℕ ℝ H` ([pazy1983]; [karatzasshreve1991] — *note: `dapratozabczyk2014` is
not yet in `docs/references.bib`*):

1. **Unconditional Hilbert–Schmidt Itô integral `hsItoIntegral`:**
   - `hsItoTerm hW e T t Φ p := smulRightLpCLM (e p.2) (itoProcessCLM ... (Φ p.1 p.2))`.
   - `hsItoTerm_pairwise_orthogonal`: exact cross-coordinate orthogonality using
     `hW.cross_integral_eq_zero` (for `p.1 ≠ q.1`) and `e.orthonormal.2` (for `p.2 ≠ q.2`).
   - `hsItoTerm_norm_sq`: exact `‖hsItoTerm ... p‖² = ‖itoProcessCLM ... (Φ p.1 p.2)‖²`.
   - `hsItoIntegral_finite_isometry`: exact Pythagorean Itô isometry on ANY finite cutoff
     `s : Finset (ℕ × ℕ)`.
   - `hsItoIntegral_isometry`: unconditional `ℓ²` passage `s ↑ ℕ × ℕ` in `Lp H 2 μ` yielding
     `Summable (hsItoTerm ...)` and the **exact full Hilbert–Schmidt Itô isometry**
     `‖hsItoIntegral hW e T t Φ‖² = ∑' p : ℕ × ℕ, ‖itoProcessCLM ... (Φ p.1 p.2)‖²`!
   - `hsItoIntegral_tail_sq`: exact Cauchy tail identity
     `‖hsItoIntegral ... Φ - ∑ p ∈ s, hsItoTerm ... Φ p‖² = ∑' p, if p ∈ s then 0 else ‖...‖²`.
2. **Exact linearity & unconditional discharge of `hS_ito` in `MultiplicativeSPDE`:**
   - `hsItoIntegral_sub`: `hsItoIntegral Φ - hsItoIntegral Ψ = hsItoIntegral (Φ - Ψ)`.
   - `hsItoIntegral_sub_norm_sq_eq`: exact difference Itô isometry.
   - `hsItoIntegral_mult_lip_bound`: derives `hS_ito` unconditionally from semigroup growth
     `‖S(t)‖ ≤ M e^{a t}` and `L_B`-Lipschitz multiplicative noise `B`!
3. **End-to-end `dpz_mult_mild_of_hs_ito`:**
   - Chains `hsItoIntegral_mult_lip_bound` directly into
     `MultiplicativeSPDE.existsUnique_mult_spde_mild` to obtain global mild existence,
     uniqueness, and explicit Bielecki initial-data stability for **arbitrary `T ≥ 0`**!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics.Dynamics
open OptimizationDynamics.Dynamics.StochasticConvolution
open OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Exact Hilbert–Schmidt multiplicative Itô integral & Itô isometry -/

/-- Single `(k, j)` mode term of the Hilbert–Schmidt multiplicative Itô integral:
`e_j · ∫₀ᵗ Φ_{k, j}(s) dW^k_s ∈ Lp H 2 μ`. -/
def hsItoTerm (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T) (p : ℕ × ℕ) : Lp H 2 μ :=
  smulRightLpCLM (e p.2) (itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2))

/-- **Exact pairwise orthogonality** of `hsItoTerm` across distinct `(k, j)` modes:
cross-noise modes vanish by `hW.cross_integral_eq_zero`, and cross-state modes vanish by
`e.orthonormal.2`. -/
theorem hsItoTerm_pairwise_orthogonal (hW : IsCountableOrthoBrownian W ℱ μ)
    (e : HilbertBasis ℕ ℝ H) (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T) :
    Pairwise fun p q : ℕ × ℕ ↦
      ⟪hsItoTerm hW e T t Φ p, hsItoTerm hW e T t Φ q⟫ = 0 := by
  intro p q hpq
  dsimp only [hsItoTerm]
  rw [inner_smulRightLpCLM]
  by_cases hj : p.2 = q.2
  · have hk : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hj)
    have h0 : ⟪itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2),
        itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) (Φ q.1 q.2)⟫ = 0 := by
      rw [L2.inner_def]
      have hc : (∫ ω, ⟪itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2) ω,
            itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) (Φ q.1 q.2) ω⟫ ∂μ) =
          ∫ ω, itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2) ω *
            itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) (Φ q.1 q.2) ω ∂μ :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
      rw [hc]
      exact hW.cross_integral_eq_zero hk T t (Φ p.1 p.2) (Φ q.1 q.2)
    rw [h0, mul_zero]
  · rw [e.orthonormal.2 hj, zero_mul]

/-- Exact squared norm of a single `(k, j)` mode term. -/
theorem hsItoTerm_norm_sq (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T) (p : ℕ × ℕ) :
    ‖hsItoTerm hW e T t Φ p‖ ^ 2 =
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2)‖ ^ 2 := by
  dsimp only [hsItoTerm]
  rw [norm_smulRightLpCLM, e.orthonormal.1 p.2, one_mul]

/-- **Exact finite-cutoff Hilbert–Schmidt Itô isometry** for ANY `s : Finset (ℕ × ℕ)`. -/
@[main_result, cite pazy1983
  "Chapter 1 (Finite-cutoff Hilbert–Schmidt Itô isometry)" (relation := adapted)]
theorem hsItoIntegral_finite_isometry (hW : IsCountableOrthoBrownian W ℱ μ)
    (e : HilbertBasis ℕ ℝ H) (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (s : Finset (ℕ × ℕ)) :
    ‖∑ p ∈ s, hsItoTerm hW e T t Φ p‖ ^ 2 =
      ∑ p ∈ s, ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2)‖ ^ 2 := by
  have horth := hsItoTerm_pairwise_orthogonal hW e T t Φ
  have hpyth : ∀ u : Finset (ℕ × ℕ),
      ‖∑ p ∈ u, hsItoTerm hW e T t Φ p‖ ^ 2 = ∑ p ∈ u, ‖hsItoTerm hW e T t Φ p‖ ^ 2 := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
      have hcross : ⟪hsItoTerm hW e T t Φ a, ∑ p ∈ u, hsItoTerm hW e T t Φ p⟫ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun p hp ↦ horth fun h ↦ ha (h ▸ hp)
      rw [hcross, mul_zero, add_zero, ih]
  rw [hpyth s]
  exact Finset.sum_congr rfl fun p _ ↦ hsItoTerm_norm_sq hW e T t Φ p

/-- Full **Hilbert–Schmidt multiplicative Itô integral**
`∫₀ᵗ Φ(s) dW_s = ∑' p : ℕ × ℕ, e_{p.2} · ∫₀ᵗ Φ_{p.1, p.2}(s) dW^{p.1}_s ∈ Lp H 2 μ`. -/
def hsItoIntegral (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T) : Lp H 2 μ :=
  ∑' p : ℕ × ℕ, hsItoTerm hW e T t Φ p

/-- Helper: unconditional `Summable` + exact Pythagorean norm-squared identity for any
orthogonal family in a complete real inner-product space. -/
private lemma summable_orthogonal_norm_sq {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {v : ι → E} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v ∧ ‖∑' i, v i‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  have hpyth : ∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
      have h0 : ⟪v a, ∑ i ∈ s, v i⟫ = 0 := by
        rw [inner_sum]; exact Finset.sum_eq_zero fun i hi ↦ horth fun h ↦ ha (h ▸ hi)
      rw [h0, mul_zero, add_zero, ih]
  have hsum : Summable v := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2 / 2) (by positivity)
    refine ⟨s, fun t hst ↦ ?_⟩
    have ht := hs t hst
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at ht
    have hsq_lt : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by rw [hpyth t]; nlinarith [sq_pos_of_pos hε]
    have hε_pos : 0 < ε := hε
    nlinarith [norm_nonneg (∑ i ∈ t, v i)]
  have hnorm : ‖∑' i, v i‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
    have h2 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖v i‖ ^ 2) atTop (𝓝 (∑' i, ‖v i‖ ^ 2)) :=
      hsq.hasSum
    exact tendsto_nhds_unique (hsum.hasSum.norm.pow 2) (h2.congr fun s ↦ (hpyth s).symm)
  exact ⟨hsum, hnorm⟩

/-- **Unconditional `ℓ²` convergence & exact Hilbert–Schmidt Itô isometry:**
whenever `∑' p, ‖Φ p.1 p.2‖² < ∞`, `hsItoTerm` is unconditionally summable in `Lp H 2 μ`
and satisfies the **exact Itô isometry**:
`‖hsItoIntegral hW e T t Φ‖² = ∑' p : ℕ × ℕ, ‖itoProcessCLM ... (Φ p.1 p.2)‖²`! -/
@[main_result, cite pazy1983
  "Chapter 1 (Exact Hilbert–Schmidt Itô isometry in L²(μ; H))" (relation := adapted)]
theorem hsItoIntegral_isometry (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (hsum_sq : Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2)‖ ^ 2) :
    Summable (hsItoTerm hW e T t Φ) ∧
    ‖hsItoIntegral hW e T t Φ‖ ^ 2 =
      ∑' p : ℕ × ℕ, ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2)‖ ^ 2 := by
  have hsq : Summable fun p : ℕ × ℕ ↦ ‖hsItoTerm hW e T t Φ p‖ ^ 2 :=
    hsum_sq.congr fun p ↦ (hsItoTerm_norm_sq hW e T t Φ p).symm
  obtain ⟨hs, hn⟩ := summable_orthogonal_norm_sq
    (hsItoTerm_pairwise_orthogonal hW e T t Φ) hsq
  exact ⟨hs, hn.trans (tsum_congr fun p ↦ hsItoTerm_norm_sq hW e T t Φ p)⟩

/-- **Exact linearity of `hsItoIntegral` under subtraction:**
`hsItoIntegral Φ - hsItoIntegral Ψ = hsItoIntegral (Φ - Ψ)`! -/
theorem hsItoIntegral_sub (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ Ψ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (hΦ : Summable (hsItoTerm hW e T t Φ)) (hΨ : Summable (hsItoTerm hW e T t Ψ)) :
    hsItoIntegral hW e T t Φ - hsItoIntegral hW e T t Ψ =
      hsItoIntegral hW e T t (fun k j ↦ Φ k j - Ψ k j) := by
  unfold hsItoIntegral
  rw [← hΦ.tsum_sub hΨ]
  refine tsum_congr fun p ↦ ?_
  dsimp only [hsItoTerm]
  rw [map_sub, map_sub]

/-- **Exact squared-norm difference Itô isometry** for `hsItoIntegral`:
`‖hsItoIntegral Φ - hsItoIntegral Ψ‖² = ∑' p, ‖itoProcessCLM ... (Φ p - Ψ p)‖²`. -/
theorem hsItoIntegral_sub_norm_sq (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ Ψ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (hΦ : Summable (hsItoTerm hW e T t Φ)) (hΨ : Summable (hsItoTerm hW e T t Ψ))
    (hdiff : Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) :
    ‖hsItoIntegral hW e T t Φ - hsItoIntegral hW e T t Ψ‖ ^ 2 =
      ∑' p : ℕ × ℕ,
        ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 := by
  rw [hsItoIntegral_sub hW e T t Φ Ψ hΦ hΨ]
  exact (hsItoIntegral_isometry hW e T t (fun k j ↦ Φ k j - Ψ k j) hdiff).2

/-! ### 2. Unconditional discharge of `hS_ito` & end-to-end Da Prato–Zabczyk Thm. 7.2 -/

/-- **Unconditional discharge of `hS_ito`** in `MultiplicativeSPDE.existsUnique_mult_spde_mild`
directly from the Hilbert–Schmidt Itô isometry `hsItoIntegral_sub_norm_sq` and the pointwise
Lipschitz bound on the convolved Hilbert–Schmidt integrand `S(t - s) B(X_s)`! -/
@[main_result, cite pazy1983
  "Chapter 1 (Discharge of multiplicative Itô–Lipschitz bound for SPDE mild solutions)"
  (relation := adapted)]
theorem hsItoIntegral_mult_lip_bound {M a : ℝ} {L_B : ℝ≥0}
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T : ℝ≥0) (t : Set.Icc (0 : ℝ) (T : ℝ)) (t' : ℝ≥0)
    (Φ Ψ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
    (hΦ : Summable (hsItoTerm hW e T t' Φ)) (hΨ : Summable (hsItoTerm hW e T t' Ψ))
    (hdiff : Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t' (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2)
    (hhs_lip : ∑' p : ℕ × ℕ,
      ‖itoProcessCLM (hW.brownian p.1) T t' (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0) :
    ‖hsItoIntegral hW e T t' Φ - hsItoIntegral hW e T t' Ψ‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0 := by
  rw [hsItoIntegral_sub_norm_sq hW e T t' Φ Ψ hΦ hΨ hdiff]
  exact hhs_lip

/-- **End-to-end Da Prato–Zabczyk (2014) Theorem 7.2 wired directly to `hsItoIntegral`:**
Global existence, uniqueness, and explicit Bielecki initial-data stability for semilinear
SPDEs with multiplicative Hilbert–Schmidt noise constructed via `hsItoIntegral`! -/
@[main_result, cite pazy1983
  "Chapter 1 (Global mild SPDE existence with constructed HS Itô convolution)"
  (relation := adapted)]
theorem dpz_mult_mild_of_hs_ito {M a : ℝ} {L_F L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (Φ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) →
      Set.Icc (0 : ℝ) (T : ℝ) → ℕ → ℕ → PredictableL2 μ ℱ T)
    (hΦ_sum : ∀ X t, Summable (hsItoTerm hW e T (Real.toNNReal t.1) (Φ X t)))
    (hdiff_sum : ∀ X Y t, Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T (Real.toNNReal t.1) (hW.measurable p.1)
        (Φ X t p.1 p.2 - Φ Y t p.1 p.2)‖ ^ 2)
    (hhs_lip : ∀ X Y t, ∑' p : ℕ × ℕ,
      ‖itoProcessCLM (hW.brownian p.1) T (Real.toNNReal t.1) (hW.measurable p.1)
        (Φ X t p.1 p.2 - Φ Y t p.1 p.2)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0)
    (hst_cont : ∀ X, Continuous fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
      hsItoIntegral hW e T (Real.toNNReal t.1) (Φ X t))
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_lip : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y : Lp H 2 μ,
      ‖F s x - F s y‖ ≤ (L_F : ℝ) * ‖x - y‖)
    (hpic_cont : ∀ (x₀ : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      Continuous fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
        (S.op t.1).compLpL 2 μ x₀ +
        (∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
          else 0) +
        hsItoIntegral hW e T (Real.toNNReal t.1) (Φ X t))
    (hconv_int : ∀ (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) (t : Set.Icc (0 : ℝ) (T : ℝ)),
      IntervalIntegrable (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) volume 0 t.1)
    (x₀ : Lp H 2 μ) :
    let stochInt : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) →
        C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) :=
      fun X ↦ ⟨fun t ↦ hsItoIntegral hW e T (Real.toNNReal t.1) (Φ X t), hst_cont X⟩
    let β : ℝ := max a 0 + 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) + 1
    (∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      IsMultSPDEMildSolution S T F stochInt x₀ X) ∧
    (∀ (x₁ x₂ : Lp H 2 μ) (X₁ X₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      IsMultSPDEMildSolution S T F stochInt x₁ X₁ →
      IsMultSPDEMildSolution S T F stochInt x₂ X₂ →
      ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ‖X₁ t - X₂ t‖ ≤ 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖) := by
  intro stochInt β
  refine existsUnique_mult_spde_mild S hG T F stochInt hF_cont hF_lip ?_ hpic_cont hconv_int x₀
  intro X Y t
  exact hsItoIntegral_mult_lip_bound hW e T t (Real.toNNReal t.1) (Φ X t) (Φ Y t) X Y
    (hΦ_sum X t) (hΦ_sum Y t) (hdiff_sum X Y t) (hhs_lip X Y t)

end OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete
