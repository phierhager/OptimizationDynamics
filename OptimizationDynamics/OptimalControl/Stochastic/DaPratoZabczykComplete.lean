/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonLocality
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.SDEGlobal
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Group.Tannery
public import OptimizationDynamics.Dynamics.StochasticConvolution
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry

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

set_option linter.style.longFile 3500

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics.Dynamics

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : ∑' a, ENNReal.ofReal (f a) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le (c := (∑' a, ENNReal.ofReal (f a)).toReal) hf fun s ↦ ?_
  have h1 : ENNReal.ofReal (∑ a ∈ s, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hf a]; exact ENNReal.sum_le_tsum s
  have h2 := ENNReal.toReal_mono h h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ ↦ hf a)] at h2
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

/-- **Exact finite-cutoff Hilbert–Schmidt Itô isometry** for ANY `s : Finset (ℕ × ℕ)`.
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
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
`‖hsItoIntegral hW e T t Φ‖² = ∑' p : ℕ × ℕ, ‖itoProcessCLM ... (Φ p.1 p.2)‖²`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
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
Lipschitz bound on the convolved Hilbert–Schmidt integrand `S(t - s) B(X_s)`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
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
SPDEs with multiplicative Hilbert–Schmidt noise constructed via `hsItoIntegral`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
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

/-! ### 3. Unconditional Construction of `stochConvMult` & Da Prato–Zabczyk Thm. 7.2 -/

/-- `X ∈ C([0, T], L²(μ; H))` is **adapted** to the filtration `ℱ` if each slice `X t` is
`ℱ_t`-a.e.-strongly-measurable. -/
def IsAdaptedL2Cont (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
    AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] (X t : Ω → H) μ

/-- The closed subset of adapted processes in `C([0, T], L²(μ; H))`. -/
@[nolint unusedArguments]
def adaptedL2ContSet (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) : Set (C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) :=
  { X | IsAdaptedL2Cont ℱ T X }

omit [InnerProductSpace ℝ H] in
/-- `adaptedL2ContSet` is closed in `C([0, T], L²(μ; H))` (hence complete!). -/
theorem isClosed_adaptedL2ContSet (T : ℝ≥0) :
    IsClosed (adaptedL2ContSet (H := H) μ ℱ T) := by
  have heq : adaptedL2ContSet (H := H) μ ℱ T =
      ⋂ t : Set.Icc (0 : ℝ) (T : ℝ),
        (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) ↦ X t) ⁻¹'
          {f : Lp H 2 μ | AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] (f : Ω → H) μ} := by
    ext X; simp [adaptedL2ContSet, IsAdaptedL2Cont]
  rw [heq]
  refine isClosed_iInter fun t ↦ ?_
  exact (isClosed_aestronglyMeasurable (ℱ.le (Real.toNNReal t.1))).preimage
    (continuous_eval_const t)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] [CompleteSpace H] in
/-- Joint continuity of `(τ, v) ↦ S.op (max τ 0) v` on `ℝ × H` for any `C₀`-semigroup `S`
with growth bound `(M, a)`. -/
theorem continuous_semigroup_max_uncurry {M a : ℝ} (S : C0Semigroup ℝ H)
    (hG : S.HasGrowthBound M a) :
    Continuous (fun p : ℝ × H ↦ S.op (max p.1 0) p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨τ₀, v₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set B : ℝ := M * Real.exp (max a 0 * (max τ₀ 0 + 1)) + 1
  have hB_pos : 0 < B := by have := hG.1; positivity
  have hsc : ContinuousAt (fun τ : ℝ ↦ S.op (max τ 0) v₀) τ₀ := by
    have hmax : Tendsto (fun τ : ℝ ↦ max τ 0) (𝓝 τ₀) (𝓝[Set.Ici 0] (max τ₀ 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id.max continuous_const).continuousAt.tendsto
        (Filter.Eventually.of_forall fun τ ↦ le_max_right τ 0)
    exact (S.strong_continuous v₀ (max τ₀ 0) (le_max_right τ₀ 0)).tendsto.comp hmax
  obtain ⟨δ₁, hδ₁, hτ_bd⟩ := Metric.continuousAt_iff.mp hsc (ε / 2) (by positivity)
  set δ := min (min δ₁ 1) (ε / (2 * B))
  refine ⟨δ, by positivity, fun ⟨τ, v⟩ hdist ↦ ?_⟩
  have hτ_d : dist τ τ₀ < δ := (le_max_left _ _).trans_lt hdist
  have hv_d : ‖v - v₀‖ < δ := by
    rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt hdist
  have hτ_le : max τ 0 ≤ max τ₀ 0 + 1 := by
    have h1 : |τ - τ₀| < 1 := by
      simpa [Real.dist_eq] using hτ_d.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact max_le (by linarith [(abs_lt.mp h1).2, le_max_left τ₀ 0])
      (by linarith [le_max_right τ₀ 0])
  have hnorm_op : ‖S.op (max τ 0)‖ ≤ B := by
    have h1 := hG.2 (max τ 0) (le_max_right τ 0)
    have h2 : Real.exp (a * max τ 0) ≤ Real.exp (max a 0 * (max τ₀ 0 + 1)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) (le_max_right τ 0)).trans
        (mul_le_mul_of_nonneg_left hτ_le (le_max_right a 0)))
    have := mul_le_mul_of_nonneg_left h2 hG.1.le
    dsimp [B]; linarith
  have h1 : ‖S.op (max τ 0) (v - v₀)‖ < ε / 2 := by
    calc ‖S.op (max τ 0) (v - v₀)‖ ≤ ‖S.op (max τ 0)‖ * ‖v - v₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖v - v₀‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left (hv_d.trans_le (min_le_right _ _)) hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  have h2 : ‖S.op (max τ 0) v₀ - S.op (max τ₀ 0) v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hτ_bd (hτ_d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  rw [dist_eq_norm]
  calc ‖S.op (max τ 0) v - S.op (max τ₀ 0) v₀‖
      = ‖S.op (max τ 0) (v - v₀) + (S.op (max τ 0) v₀ - S.op (max τ₀ 0) v₀)‖ := by
          rw [map_sub]; abel_nf
    _ ≤ ‖S.op (max τ 0) (v - v₀)‖ + ‖S.op (max τ 0) v₀ - S.op (max τ₀ 0) v₀‖ := norm_add_le _ _
    _ < ε := by linarith

omit μ [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Elementary predictability: if `g : Ω → H` is `ℱ_a`-strongly-measurable, then
`(s, ω) ↦ if s ∈ (a, b] then g ω else 0` is `ℱ.predictable`-strongly-measurable! -/
private lemma stronglyMeasurable_predictable_Ioc_ind {a b : ℝ≥0} {g : Ω → H}
    (hg : StronglyMeasurable[ℱ a] g) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Set.Ioc a b then g p.2 else 0) := by
  refine stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (f := fun k (p : ℝ≥0 × Ω) ↦ if p.1 ∈ Set.Ioc a b then hg.approx k p.2 else 0)
    (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
  · let φ := hg.approx k
    let R : Finset H := @SimpleFunc.range Ω H (ℱ a) φ
    have heq : (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Set.Ioc a b then φ p.2 else 0) =
        fun p ↦ ∑ v ∈ R, (Set.Ioc a b ×ˢ (φ ⁻¹' {v})).indicator (fun _ ↦ v) p := by
      ext ⟨s, ω⟩
      by_cases hs : s ∈ Set.Ioc a b
      · rw [ite_eq_left hs, Finset.sum_eq_single (φ ω)]
        · rw [Set.indicator_of_mem (show (s, ω) ∈ Set.Ioc a b ×ˢ (φ ⁻¹' {φ ω}) from ⟨hs, rfl⟩)]
        · intro v _ hv
          exact Set.indicator_of_notMem (fun h : (s, ω) ∈ Set.Ioc a b ×ˢ (φ ⁻¹' {v}) ↦
            hv (Set.mem_singleton_iff.mp h.2).symm) _
        · intro hn; exact absurd (@SimpleFunc.mem_range_self Ω H (ℱ a) φ ω) hn
      · simp [Set.indicator, hs]
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum R fun v _ ↦
      stronglyMeasurable_const.indicator
        (measurableSet_predictable_Ioc_prod a b (@SimpleFunc.measurableSet_fiber Ω H (ℱ a) φ v))
  · by_cases hs : s ∈ Set.Ioc a b
    · simpa [hs] using hg.tendsto_approx ω
    · simp [hs]

/-- **Canonical Predictable Version of an Adapted `L²`-Continuous Process:**
constructs `X_pred : Lp H 2 (trimMeasureT T ℱ)` via dyadic left-endpoint approximation such that
for `timeMeasureT T`-a.e. `s`, `(fun ω ↦ X_pred (s, ω)) =ᵐ[μ] X ⟨s, _⟩`! -/
theorem exists_predictable_version_of_adaptedCont (T : ℝ≥0)
    {X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)} (hX : IsAdaptedL2Cont ℱ T X) :
    ∃ X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ),
      (∀ᵐ (s : ℝ≥0) ∂(timeMeasureT T),
        ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
          (fun ω ↦ X_pred (s, ω)) =ᵐ[μ] (X ⟨(s : ℝ), hs⟩ : Ω → H)) ∧
      (∫ z, ‖X_pred z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) =
        ∫ s in (0 : ℝ)..(T : ℝ),
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0 := by
  by_cases hT0 : T = 0
  · subst hT0
    have hzero : timeMeasureT (0 : ℝ≥0) = 0 := by
      simp [timeMeasureT]
    refine ⟨0, ?_, ?_⟩
    · rw [hzero]; simp
    · rw [integral_congr_ae ((Lp.coeFn_zero H 2 (trimMeasureT (μ := μ) 0 ℱ)).mono fun _ hz ↦
        by rw [hz, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]),
        integral_zero]; exact intervalIntegral.integral_same.symm
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  -- For each `t ∈ [0, T]`, pick an `ℱ_t`-strongly-measurable representative of `X t`.
  let rep : Set.Icc (0 : ℝ) (T : ℝ) → Ω → H := fun t ↦ (hX t).mk (X t : Ω → H)
  have hrep_sm : ∀ t, StronglyMeasurable[ℱ (Real.toNNReal t.1)] (rep t) :=
    fun t ↦ (hX t).stronglyMeasurable_mk
  have hrep_ae : ∀ t, rep t =ᵐ[μ] (X t : Ω → H) :=
    fun t ↦ (hX t).ae_eq_mk.symm
  -- Dyadic left-endpoint grid points `a_m(r) = r * T / 2^m`.
  let leftPt (m r : ℕ) : ℝ≥0 := ((r : ℝ≥0) / (2 ^ m : ℝ≥0)) * T
  let rightPt (m r : ℕ) : ℝ≥0 := (((r + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)) * T
  have ha_mem : ∀ m r, r < 2 ^ m → ((leftPt m r : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ)) :=
    fun m r hr ↦ by
      refine ⟨(leftPt m r).coe_nonneg, ?_⟩
      change ((r : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) ≤ (T : ℝ)
      have h1 : (r : ℝ) / (2 ^ m : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hr.le)
      nlinarith [hT_pos]
  let Xstep (m : ℕ) (p : ℝ≥0 × Ω) : H :=
    ∑ r : Fin (2 ^ m),
      if p.1 ∈ Set.Ioc (leftPt m r.1) (rightPt m r.1) then
        rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ p.2
      else 0
  have hXstep_sm : ∀ m : ℕ, StronglyMeasurable[ℱ.predictable] (Xstep m) := fun m ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
      stronglyMeasurable_predictable_Ioc_ind (by
        have h := hrep_sm ⟨leftPt m r.1, ha_mem m r.1 r.2⟩
        rwa [Real.toNNReal_coe] at h)
  -- Helper: unique dyadic index for `s ∈ (0, T]`.
  have hband_unique : ∀ (m : ℕ) {s : ℝ≥0}, s ∈ Set.Ioc (0 : ℝ≥0) T →
      ∃! r : Fin (2 ^ m), s ∈ Set.Ioc (leftPt m r.1) (rightPt m r.1) := fun m {s} hs ↦ by
    set u := ((s : ℝ) / (T : ℝ)) * (2 ^ m : ℝ)
    have hu_pos : 0 < u := by have := NNReal.coe_pos.mpr hs.1; positivity
    have hu_le : u ≤ (2 ^ m : ℝ) := by
      dsimp [u]
      have h1 : (s : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr hs.2)
      nlinarith [show (0 : ℝ) < (2 ^ m : ℝ) by positivity]
    set k := Nat.ceil u - 1
    have hceil_pos : 0 < Nat.ceil u := Nat.ceil_pos.mpr hu_pos
    have hceil_le : Nat.ceil u ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hu_le)
    have hk_lt : k < 2 ^ m := by omega
    have hmem : s ∈ Set.Ioc (leftPt m k) (rightPt m k) := by
      constructor
      · change ((k : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) < (s : ℝ)
        have h1 : (k : ℝ) < u := by
          have : k < Nat.ceil u := by omega
          exact Nat.lt_ceil.mp this
        calc ((k : ℝ) / (2 ^ m : ℝ)) * (T : ℝ)
            < (u / (2 ^ m : ℝ)) * (T : ℝ) := by gcongr
          _ = (s : ℝ) := by dsimp [u]; field_simp [hT_pos.ne']
      · change (s : ℝ) ≤ (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) * (T : ℝ)
        have hk1 : k + 1 = Nat.ceil u := by omega
        rw [hk1]
        have h1 : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
        calc (s : ℝ) = (u / (2 ^ m : ℝ)) * (T : ℝ) := by dsimp [u]; field_simp [hT_pos.ne']
          _ ≤ ((Nat.ceil u : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) := by gcongr
    refine ⟨⟨k, hk_lt⟩, hmem, fun r hr ↦ Fin.ext ?_⟩
    by_contra hne
    have hlt_or : r.1 < k ∨ k < r.1 := lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hgt
    · have h1 : rightPt m r.1 ≤ leftPt m k := by
        change (((r.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) ≤ ((k : ℝ) / (2 ^ m : ℝ)) * (T : ℝ)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity))
          hT_pos.le
      exact not_lt_of_ge (hr.2.trans h1) hmem.1
    · have h1 : rightPt m k ≤ leftPt m r.1 := by
        change (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) ≤ ((r.1 : ℝ) / (2 ^ m : ℝ)) * (T : ℝ)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity))
          hT_pos.le
      exact not_lt_of_ge (hmem.2.trans h1) hr.1
  have hXstep_eval : ∀ (m : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc (0 : ℝ≥0) T),
      ∃ r : Fin (2 ^ m), s ∈ Set.Ioc (leftPt m r.1) (rightPt m r.1) ∧
        ∀ ω, Xstep m (s, ω) = rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ ω := fun m {s} hs ↦ by
    obtain ⟨r, hr, huniq⟩ := hband_unique m hs
    refine ⟨r, hr, fun ω ↦ ?_⟩
    dsimp [Xstep]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro r' _ hr'; exact ite_eq_right fun h ↦ hr' (huniq r' h)
    · intro hn; exact absurd (Finset.mem_univ r) hn
  -- `Xstep m ∈ Lp H 2 (trimMeasureT T ℱ)`!
  have hXstep_mem : ∀ m : ℕ, MemLp (Xstep m) 2 (trimMeasureT (μ := μ) T ℱ) := fun m ↦ by
    rw [memLp_iff]
    dsimp only [trimMeasureT]
    rw [eLpNorm_trim ℱ.predictable_le_prod (hXstep_sm m)]
    have hprod_mem : MemLp (Xstep m) 2 ((timeMeasureT T).prod μ) := by
      refine memLp_finsetSum Finset.univ fun r _ ↦ ?_
      have hterm : (fun p : ℝ≥0 × Ω ↦
          if p.1 ∈ Set.Ioc (leftPt m r.1) (rightPt m r.1) then
            rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ p.2
          else 0) =
          (Set.Ioc (leftPt m r.1) (rightPt m r.1) ×ˢ (Set.univ : Set Ω)).indicator
            (fun p ↦ rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ p.2) := by
        ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc (leftPt m r.1) (rightPt m r.1) <;>
          simp [Set.indicator, hs]
      rw [hterm]
      have hmp : MeasurePreserving (Prod.snd : ℝ≥0 × Ω → Ω)
          ((timeMeasureT T).prod μ) ((timeMeasureT T Set.univ) • μ) :=
        ⟨measurable_snd, by
          ext s hs
          rw [Measure.map_apply measurable_snd hs,
            show (Prod.snd : ℝ≥0 × Ω → Ω) ⁻¹' s = Set.univ ×ˢ s by ext ⟨a, b⟩; simp,
            Measure.prod_prod, Measure.smul_apply, smul_eq_mul]⟩
      have hbase : MemLp (rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩) 2 μ :=
        (Lp.memLp (X ⟨leftPt m r.1, ha_mem m r.1 r.2⟩)).ae_eq (hrep_ae _).symm
      have hsm_mem : MemLp (rep ⟨leftPt m r.1, ha_mem m r.1 r.2⟩) 2
          ((timeMeasureT T Set.univ) • μ) := by
        rw [memLp_iff, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
          smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by
          rw [timeMeasureT, Measure.restrict_apply_univ,
            MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
          hbase.eLpNorm_lt_top
      exact (hsm_mem.comp_measurePreserving hmp).indicator
        (measurableSet_Ioc.prod MeasurableSet.univ)
    exact hprod_mem.eLpNorm_lt_top
  let Xlp (m : ℕ) : Lp H 2 (trimMeasureT (μ := μ) T ℱ) := (hXstep_mem m).toLp (Xstep m)
  -- Uniform continuity of `X` implies `Xlp` is Cauchy in `Lp H 2 (trimMeasureT T ℱ)`!
  have hXuc := CompactSpace.uniformContinuous_of_continuous X.continuous
  have hX_diff_small : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
      ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
        ∫ ω, ‖Xstep m (s, ω) - X ⟨s, hs⟩ ω‖ ^ 2 ∂μ ≤ ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous X.continuous)
      (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun m hm s hs ↦ ?_⟩
    have hsT : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    refine ⟨hsT, ?_⟩
    obtain ⟨r, hr, hev⟩ := hXstep_eval m hs
    have hdist :
        dist (⟨leftPt m r.1, ha_mem m r.1 r.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) ⟨s, hsT⟩ < δ := by
      change |(leftPt m r.1 : ℝ) - (s : ℝ)| < δ
      have h1 : (leftPt m r.1 : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr hr.1
      have h2 : (s : ℝ) ≤ (rightPt m r.1 : ℝ) := NNReal.coe_le_coe.mpr hr.2
      have hgap : (rightPt m r.1 : ℝ) - (leftPt m r.1 : ℝ) = (T : ℝ) / (2 ^ m : ℝ) := by
        change (((r.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) -
          ((r.1 : ℝ) / (2 ^ m : ℝ)) * (T : ℝ) = (T : ℝ) / (2 ^ m : ℝ)
        push_cast; field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have hpow_ge : (T : ℝ) / δ < (2 ^ m : ℝ) := by
        have hlt1 : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        have hle2 : (2 ^ N : ℝ) ≤ (2 ^ m : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
        linarith
      rw [abs_of_neg (sub_neg.mpr h1)]
      have h3 : (T : ℝ) / (2 ^ m : ℝ) < δ :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp hpow_ge])
      linarith
    have hnorm_lt : ‖X ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ - X ⟨s, hsT⟩‖ < Real.sqrt ε := by
      simpa [dist_eq_norm] using hmod hdist
    have heq_int : ∫ ω, ‖Xstep m (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 ∂μ =
        ‖X ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ - X ⟨s, hsT⟩‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae ⟨leftPt m r.1, ha_mem m r.1 r.2⟩,
        Lp.coeFn_sub (X ⟨leftPt m r.1, ha_mem m r.1 r.2⟩) (X ⟨s, hsT⟩)] with ω h1 h2
      rw [hev ω, h1, h2, Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [heq_int]
    nlinarith [norm_nonneg (X ⟨leftPt m r.1, ha_mem m r.1 r.2⟩ - X ⟨s, hsT⟩),
      Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have hnorm_diff_eq : ∀ m₁ m₂ : ℕ, ‖Xlp m₁ - Xlp m₂‖ ^ 2 =
      ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2 ∂μ ∂btMeasure := by
    intro m₁ m₂
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun z ↦ ⟪(Xlp m₁ - Xlp m₂) z, (Xlp m₁ - Xlp m₂) z⟫)
        =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ‖Xstep m₁ z - Xstep m₂ z‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (Xlp m₁) (Xlp m₂),
        (hXstep_mem m₁).coeFn_toLp, (hXstep_mem m₂).coeFn_toLp] with z hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]
    have hsm_d : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ‖Xstep m₁ z - Xstep m₂ z‖ ^ 2) :=
      ((hXstep_sm m₁).sub (hXstep_sm m₂)).norm.pow 2
    rw [integral_congr_ae hae]
    have htr : ∫ z, ‖Xstep m₁ z - Xstep m₂ z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, ‖Xstep m₁ z - Xstep m₂ z‖ ^ 2 ∂((timeMeasureT T).prod μ) := by
      dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_d).symm
    rw [htr]
    have hint : Integrable (fun z ↦ ‖Xstep m₁ z - Xstep m₂ z‖ ^ 2) ((timeMeasureT T).prod μ) := by
      have hm1 : MemLp (Xstep m₁) 2 ((timeMeasureT T).prod μ) :=
        memLp_of_memLp_trim ℱ.predictable_le_prod (hXstep_mem m₁)
      have hm2 : MemLp (Xstep m₂) 2 ((timeMeasureT T).prod μ) :=
        memLp_of_memLp_trim ℱ.predictable_le_prod (hXstep_mem m₂)
      exact (hm1.sub hm2).integrable_norm_pow (by norm_num)
    exact integral_prod _ hint
  have hcauchy : CauchySeq Xlp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hX_diff_small (ε ^ 2 / (8 * (T : ℝ))) (by positivity)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq_le : ‖Xlp m₁ - Xlp m₂‖ ^ 2 ≤ ε ^ 2 / 2 := by
      rw [hnorm_diff_eq]
      have hpw : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
          ∫ ω, ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2 ∂μ ≤ ε ^ 2 / (2 * (T : ℝ)) := fun s hs ↦ by
        obtain ⟨hsT, h1⟩ := hN m₁ hm₁ s hs
        obtain ⟨_, h2⟩ := hN m₂ hm₂ s hs
        obtain ⟨r₁, _, hev₁⟩ := hXstep_eval m₁ hs
        obtain ⟨r₂, _, hev₂⟩ := hXstep_eval m₂ hs
        have hi1 : Integrable (fun ω ↦ ‖Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2) μ := by
          have hmem : MemLp (fun ω ↦ Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω) 2 μ :=
            ((Lp.memLp (X ⟨leftPt m₁ r₁.1, ha_mem m₁ r₁.1 r₁.2⟩)).ae_eq
              ((hrep_ae _).symm.mono fun ω hω ↦ hω.trans (hev₁ ω).symm)).sub (Lp.memLp _)
          exact hmem.integrable_norm_pow (by norm_num)
        have hi2 : Integrable (fun ω ↦ ‖Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2) μ := by
          have hmem : MemLp (fun ω ↦ Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω) 2 μ :=
            ((Lp.memLp (X ⟨leftPt m₂ r₂.1, ha_mem m₂ r₂.1 r₂.2⟩)).ae_eq
              ((hrep_ae _).symm.mono fun ω hω ↦ hω.trans (hev₂ ω).symm)).sub (Lp.memLp _)
          exact hmem.integrable_norm_pow (by norm_num)
        have hi12 : Integrable (fun ω ↦ ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2) μ := by
          have hmem : MemLp (fun ω ↦ Xstep m₁ (s, ω) - Xstep m₂ (s, ω)) 2 μ :=
            ((Lp.memLp (X ⟨leftPt m₁ r₁.1, ha_mem m₁ r₁.1 r₁.2⟩)).ae_eq
              ((hrep_ae _).symm.mono fun ω hω ↦ hω.trans (hev₁ ω).symm)).sub
            ((Lp.memLp (X ⟨leftPt m₂ r₂.1, ha_mem m₂ r₂.1 r₂.2⟩)).ae_eq
              ((hrep_ae _).symm.mono fun ω hω ↦ hω.trans (hev₂ ω).symm))
          exact hmem.integrable_norm_pow (by norm_num)
        have htri_int : ∫ ω, ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2 ∂μ ≤
            2 * ∫ ω, ‖Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 ∂μ +
            2 * ∫ ω, ‖Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 ∂μ := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
          refine integral_mono hi12 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ ?_
          have ht : ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ≤
              ‖Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω‖ + ‖Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω‖ := by
            calc ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖
                = ‖(Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω) - (Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω)‖ := by
                    abel_nf
              _ ≤ _ := norm_sub_le _ _
          nlinarith [sq_nonneg (‖Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω‖ -
              ‖Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω‖),
            norm_nonneg (Xstep m₁ (s, ω) - Xstep m₂ (s, ω)),
            norm_nonneg (Xstep m₁ (s, ω) - X ⟨s, hsT⟩ ω),
            norm_nonneg (Xstep m₂ (s, ω) - X ⟨s, hsT⟩ ω)]
        have : 2 * (ε ^ 2 / (8 * (T : ℝ))) + 2 * (ε ^ 2 / (8 * (T : ℝ))) =
            ε ^ 2 / (2 * (T : ℝ)) := by field_simp [hT_pos.ne']; ring
        linarith
      have hLHS_int : Integrable (fun s : ℝ≥0 ↦
          ∫ ω, ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2 ∂μ) (timeMeasureT T) := by
        have hm1 : MemLp (Xstep m₁) 2 ((timeMeasureT T).prod μ) :=
          memLp_of_memLp_trim ℱ.predictable_le_prod (hXstep_mem m₁)
        have hm2 : MemLp (Xstep m₂) 2 ((timeMeasureT T).prod μ) :=
          memLp_of_memLp_trim ℱ.predictable_le_prod (hXstep_mem m₂)
        exact ((hm1.sub hm2).integrable_norm_pow (by norm_num)).integral_prod_left
      calc ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ‖Xstep m₁ (s, ω) - Xstep m₂ (s, ω)‖ ^ 2 ∂μ ∂btMeasure
          ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) T, (ε ^ 2 / (2 * (T : ℝ))) ∂btMeasure :=
            setIntegral_mono_on hLHS_int (integrableOn_const (by
              rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc hpw
        _ = (T : ℝ) * (ε ^ 2 / (2 * (T : ℝ))) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
              ENNReal.toReal_ofReal hT_pos.le]
        _ = ε ^ 2 / 2 := by field_simp [hT_pos.ne']
    nlinarith [norm_nonneg (Xlp m₁ - Xlp m₂), sq_pos_of_pos hε]
  obtain ⟨X_pred, hXlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Show `X_pred (s, ·) =ᵐ[μ] X s` for `timeMeasureT T`-a.e. `s`.
  have hprod_diff : ∀ m : ℕ, ‖X_pred - Xlp m‖ ^ 2 =
      ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ‖X_pred (s, ω) - Xstep m (s, ω)‖ ^ 2 ∂μ ∂btMeasure := by
    intro m
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun z ↦ ⟪(X_pred - Xlp m) z, (X_pred - Xlp m) z⟫)
        =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ‖X_pred z - Xstep m z‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub X_pred (Xlp m), (hXstep_mem m).coeFn_toLp] with z hsub h1
      rw [hsub, Pi.sub_apply, h1, real_inner_self_eq_norm_sq]
    have hsm_d : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ‖X_pred z - Xstep m z‖ ^ 2) :=
      ((Lp.stronglyMeasurable X_pred).sub (hXstep_sm m)).norm.pow 2
    rw [integral_congr_ae hae]
    have htr : ∫ z, ‖X_pred z - Xstep m z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, ‖X_pred z - Xstep m z‖ ^ 2 ∂((timeMeasureT T).prod μ) := by
      dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_d).symm
    rw [htr]
    have hm_p : MemLp (X_pred : ℝ≥0 × Ω → H) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)
    have hm_m : MemLp (Xstep m) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (hXstep_mem m)
    exact integral_prod _ ((hm_p.sub hm_m).integrable_norm_pow (by norm_num))
  have hae_slice : ∀ᵐ (s : ℝ≥0) ∂(timeMeasureT T),
      ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
        (fun ω ↦ X_pred (s, ω)) =ᵐ[μ] (X ⟨(s : ℝ), hs⟩ : Ω → H) := by
    have hmem_p : MemLp (X_pred : ℝ≥0 × Ω → H) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)
    have hX_rate : ∀ j : ℕ, ∃ n_j : ℕ, ∀ m ≥ n_j, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
        ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
          ∫ ω, ‖Xstep m (s, ω) - X ⟨(s : ℝ), hs⟩ ω‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ j :=
      fun j ↦ hX_diff_small ((1 / 4 : ℝ) ^ j) (by positivity)
    have hboth : ∀ k : ℕ, ∃ m : ℕ,
        (∫⁻ s, ∫⁻ ω, ‖X_pred (s, ω) - Xstep m (s, ω)‖ₑ ^ (2 : ℝ) ∂μ ∂(timeMeasureT T) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
          ∫ ω, ‖Xstep m (s, ω) - X ⟨(s : ℝ), hs⟩ ω‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ k) := fun k ↦ by
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hXlim) ((1 / 2 : ℝ) ^ k) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hX_rate k
      refine ⟨max N₁ N₂, ?_, hN₂ _ (le_max_right _ _)⟩
      set m := max N₁ N₂
      have hsq : ‖X_pred - Xlp m‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
        have := hN₁ m (le_max_left _ _); rw [dist_comm, dist_eq_norm] at this
        have h1 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [norm_nonneg (X_pred - Xlp m)]
      have hLHS_m : Integrable (fun s : ℝ≥0 ↦
          ∫ ω, ‖X_pred (s, ω) - Xstep m (s, ω)‖ ^ 2 ∂μ) (timeMeasureT T) :=
        ((hmem_p.sub (memLp_of_memLp_trim ℱ.predictable_le_prod
          (hXstep_mem m))).integrable_norm_pow (by norm_num)).integral_prod_left
      rw [show (∫⁻ s, ∫⁻ ω, ‖X_pred (s, ω) - Xstep m (s, ω)‖ₑ ^ (2 : ℝ) ∂μ ∂(timeMeasureT T)) =
          ENNReal.ofReal (‖X_pred - Xlp m‖ ^ 2) by
        rw [hprod_diff m]
        change _ = ENNReal.ofReal (∫ s : ℝ≥0, ∫ ω, ‖X_pred (s, ω) - Xstep m (s, ω)‖ ^ 2
          ∂μ ∂(timeMeasureT T))
        rw [ofReal_integral_eq_lintegral_ofReal hLHS_m
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        have hi_sq : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X_pred z - Xstep m z‖ ^ 2)
            ((timeMeasureT T).prod μ) :=
          (hmem_p.sub (memLp_of_memLp_trim ℱ.predictable_le_prod
            (hXstep_mem m))).integrable_norm_pow (by norm_num)
        refine lintegral_congr_ae (hi_sq.prod_right_ae.mono fun s hs ↦ ?_)
        dsimp only
        rw [ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun ω ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]]
      exact ENNReal.ofReal_le_ofReal hsq
    choose mb hmb1 hmb2 using hboth
    have hsum_fin' : ∫⁻ s, ∑' k : ℕ,
        ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ ∂(timeMeasureT T) < ⊤ := by
      have hm_k : ∀ k, AEMeasurable (fun s ↦
          ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) (timeMeasureT T) :=
        fun k ↦ (Measurable.lintegral_prod_right' (ν := μ)
          (f := fun z : ℝ≥0 × Ω ↦ ‖X_pred z - Xstep (mb k) z‖ₑ ^ (2 : ℝ))
          ((((Lp.stronglyMeasurable X_pred).sub (hXstep_sm (mb k))).enorm.pow_const
            (2 : ℝ)).mono ℱ.predictable_le_prod le_rfl)).aemeasurable
      rw [lintegral_tsum hm_k]
      calc ∑' k : ℕ, ∫⁻ s, ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ
              ∂(timeMeasureT T)
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := ENNReal.tsum_le_tsum hmb1
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hmk' : ∀ k, AEMeasurable (fun s ↦
        ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) (timeMeasureT T) :=
      fun k ↦ (Measurable.lintegral_prod_right' (ν := μ)
        (f := fun z : ℝ≥0 × Ω ↦ ‖X_pred z - Xstep (mb k) z‖ₑ ^ (2 : ℝ))
        ((((Lp.stronglyMeasurable X_pred).sub (hXstep_sm (mb k))).enorm.pow_const
          (2 : ℝ)).mono ℱ.predictable_le_prod le_rfl)).aemeasurable
    have hmk_sum : AEMeasurable (fun s ↦ ∑' k : ℕ,
        ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) (timeMeasureT T) :=
      AEMeasurable.tsum (f := fun k s ↦
        ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) hmk'
    filter_upwards [ae_lt_top' hmk_sum hsum_fin'.ne,
      ae_restrict_mem measurableSet_Ioc] with s hs_fin hs_mem
    obtain ⟨hsT, _⟩ := hmb2 0 s hs_mem
    refine ⟨hsT, ?_⟩
    have hterm_zero : Tendsto (fun k : ℕ ↦
        ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs_fin.ne
    have heq_zero : ∫⁻ ω, ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ∂μ = 0 := by
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          2 * ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ +
          2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun k : ℕ ↦
            2 * ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul hterm_zero (Or.inr (by norm_num))
        have ht2_r : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
          have hp : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
          have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hp
          rwa [ENNReal.ofReal_zero] at hcomp
        have ht2 : Tendsto (fun k : ℕ ↦ 2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ k))
            atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul ht2_r (Or.inr (by norm_num))
        simpa only [mul_zero, add_zero] using ht1.add ht2
      refine nonpos_iff_eq_zero.mp (ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun k ↦ ?_))
      obtain ⟨_, hk_s⟩ := hmb2 k s hs_mem
      obtain ⟨r, _, hev⟩ := hXstep_eval (mb k) hs_mem
      have hstep_e : ∫⁻ ω, ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
        have hi : Integrable (fun ω ↦ ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2) μ :=
          (((Lp.memLp (X ⟨leftPt (mb k) r.1, ha_mem (mb k) r.1 r.2⟩)).ae_eq
            ((hrep_ae _).symm.mono fun ω hω ↦ by rw [hev ω, hω])).sub (Lp.memLp _))
            |>.integrable_norm_pow (by norm_num)
        rw [← show ENNReal.ofReal (∫ ω, ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 ∂μ) =
            ∫⁻ ω, ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ∂μ by
          rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun ω ↦ by
            rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]]
        exact ENNReal.ofReal_le_ofReal hk_s
      have hm1 : AEMeasurable (fun ω ↦ ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ)) μ :=
        ((((Lp.stronglyMeasurable X_pred).mono ℱ.predictable_le_prod).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          |>.sub ((((hXstep_sm (mb k)).mono ℱ.predictable_le_prod).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          ).enorm.pow_const 2
      calc ∫⁻ ω, ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ ω, (2 * ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) +
              2 * ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ)) ∂μ :=
              lintegral_mono fun ω ↦ by
                have ht : ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ ≤
                    ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ +
                    ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le
                    (X_pred (s, ω) - Xstep (mb k) (s, ω))
                    (Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω)
                have hsq : ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 ≤
                    2 * ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ ^ 2 +
                    2 * ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ ^ 2 := by
                  nlinarith [sq_nonneg (‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ -
              ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖),
            norm_nonneg (X_pred (s, ω) - X ⟨s, hsT⟩ ω),
                    norm_nonneg (X_pred (s, ω) - Xstep (mb k) (s, ω)),
                    norm_nonneg (Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω)]
                have hof := ENNReal.ofReal_le_ofReal hsq
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)] at hof
                simpa [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
                  using hof
        _ = 2 * ∫⁻ ω, ‖X_pred (s, ω) - Xstep (mb k) (s, ω)‖ₑ ^ (2 : ℝ) ∂μ +
            2 * ∫⁻ ω, ‖Xstep (mb k) (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ∂μ := by
              rw [lintegral_add_left' (hm1.const_mul 2), lintegral_const_mul' _ _ (by simp),
                lintegral_const_mul' _ _ (by simp)]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep_e bot_le)
    have hm_d : AEMeasurable (fun ω ↦ ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ)) μ :=
      ((((Lp.stronglyMeasurable X_pred).mono ℱ.predictable_le_prod).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        |>.sub (Lp.aestronglyMeasurable (X ⟨s, hsT⟩))).enorm.pow_const 2
    filter_upwards [(lintegral_eq_zero_iff' hm_d).mp heq_zero] with ω hω
    have h0 : ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ₑ = 0 := by
      by_contra hne
      have : ‖X_pred (s, ω) - X ⟨s, hsT⟩ ω‖ₑ ^ (2 : ℝ) ≠ 0 := by
        rw [ENNReal.rpow_two]; exact pow_ne_zero 2 hne
      exact this hω
    exact sub_eq_zero.mp (enorm_eq_zero.mp h0)
  -- Norm identity by Tonelli + `hae_slice`.
  have hnorm_id : (∫ z, ‖X_pred z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) =
      ∫ s in (0 : ℝ)..(T : ℝ),
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0 := by
    have hsm_p : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ‖X_pred z‖ ^ 2) :=
      (Lp.stronglyMeasurable X_pred).norm.pow 2
    have htr : ∫ z, ‖X_pred z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, ‖X_pred z‖ ^ 2 ∂((timeMeasureT T).prod μ) := by
      dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_p).symm
    rw [htr,
      integral_prod _ ((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)
        ).integrable_norm_pow (by norm_num))]
    have hcongr : (fun s : ℝ≥0 ↦ ∫ ω, ‖X_pred (s, ω)‖ ^ 2 ∂μ) =ᵐ[timeMeasureT T]
        fun s : ℝ≥0 ↦ if hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0 :=
      hae_slice.mono fun s ⟨hs, hae⟩ ↦ by
        dsimp only
        rw [dite_eq_left hs, ← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (hae.mono fun ω hω ↦ by
          change ‖X_pred (s, ω)‖ ^ 2 = ⟪X ⟨s, hs⟩ ω, X ⟨s, hs⟩ ω⟫
          rw [show X_pred (s, ω) = X ⟨s, hs⟩ ω from hω, real_inner_self_eq_norm_sq])
    rw [integral_congr_ae hcongr, timeMeasureT,
      setIntegral_btMeasure_eq_volume (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0) (by
          have h1 : Continuous (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦ ‖X s‖ ^ 2) :=
            (X.continuous.norm).pow 2
          have hcont : ContinuousOn (fun s : ℝ ↦
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0)
              (Set.Icc 0 (T : ℝ)) :=
            (h1.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
              fun r ↦ ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩)).continuousOn.congr
              fun r hr ↦ by
                have hcl : max 0 (min r (T : ℝ)) = r := by rw [min_eq_left hr.2, max_eq_right hr.1]
                simp only [dite_eq_left hr, Function.comp_def, id_eq, hcl]
          have hind : (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              ‖X ⟨s, hs⟩‖ ^ 2 else 0) =
              Set.indicator (Set.Icc 0 (T : ℝ))
                (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then ‖X ⟨s, hs⟩‖ ^ 2 else 0) :=
            funext fun s ↦ by by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [Set.indicator, hs]
          rw [hind]
          exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
            (hcont.aestronglyMeasurable measurableSet_Icc))]
    exact intervalIntegral.integral_of_le (NNReal.coe_nonneg T) |>.symm
  exact ⟨X_pred, hae_slice, hnorm_id⟩

/-- Chosen predictable version of an adapted `L²`-continuous process `X`. -/
def predVersion (T : ℝ≥0) {X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)}
    (hX : IsAdaptedL2Cont ℱ T X) : Lp H 2 (trimMeasureT (μ := μ) T ℱ) :=
  (exists_predictable_version_of_adaptedCont T hX).choose

lemma predVersion_ae_slice (T : ℝ≥0) {X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)}
    (hX : IsAdaptedL2Cont ℱ T X) :
    ∀ᵐ (s : ℝ≥0) ∂(timeMeasureT T),
      ∃ hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ),
        (fun ω ↦ predVersion T hX (s, ω)) =ᵐ[μ] (X ⟨(s : ℝ), hs⟩ : Ω → H) :=
  (exists_predictable_version_of_adaptedCont T hX).choose_spec.1

/-- Pointwise `(k, j)` convolution integrand on `[0, T] × Ω` constructed directly from
`(S, e, B, X_pred)`. -/
def convModeRaw (S : C0Semigroup ℝ H) (e : HilbertBasis ℕ ℝ H) (B : H → ℕ → H)
    (T t : ℝ≥0) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) (k j : ℕ)
    (z : ℝ≥0 × Ω) : ℝ :=
  if z.1 ≤ t then ⟪e j, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B (X_pred z) k)⟫ else 0

omit [CompleteSpace H] in
/-- Predictable `L²` integrability of `convModeRaw` under Hilbert–Schmidt Lipschitz + `B 0 ∈ HS`. -/
lemma convModeRaw_sm_and_memLp {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (_hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) (k j : ℕ) :
    StronglyMeasurable[ℱ.predictable] (convModeRaw S e B T t X_pred k j) ∧
    MemLp (convModeRaw S e B T t X_pred k j) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hBk_cont : Continuous (fun v : H ↦ B v k) := by
    refine LipschitzWith.continuous (K := L_B) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have hle : ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2 :=
      ((hB_sum x y).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hB_lip x y)
    nlinarith [norm_nonneg (B x k - B y k), mul_nonneg (L_B.coe_nonneg) (norm_nonneg (x - y))]
  have hcont_g : Continuous (fun p : ℝ × H ↦ ⟪e j, S.op (max p.1 0) (B p.2 k)⟫) :=
    continuous_const.inner ((continuous_semigroup_max_uncurry S hG).comp
      (continuous_fst.prodMk (hBk_cont.comp continuous_snd)))
  have hpair_sm : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ ((t : ℝ) - (z.1 : ℝ), X_pred z)) :=
    (stronglyMeasurable_const.sub
      (NNReal.continuous_coe.comp_stronglyMeasurable
        (measurable_fst_predictable ℱ).stronglyMeasurable)).prodMk
      (Lp.stronglyMeasurable X_pred)
  have hsm_all : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ ⟪e j, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B (X_pred z) k)⟫) :=
    hcont_g.comp_stronglyMeasurable hpair_sm
  have hsm_raw : StronglyMeasurable[ℱ.predictable] (convModeRaw S e B T t X_pred k j) := by
    have heq : convModeRaw S e B T t X_pred k j =
        (Set.Iic t ×ˢ (Set.univ : Set Ω)).indicator
          (fun z ↦ ⟪e j, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B (X_pred z) k)⟫) := by
      ext z; by_cases hzt : z.1 ≤ t <;> simp [convModeRaw, Set.indicator, hzt]
    rw [heq]
    refine hsm_all.indicator ?_
    have : Set.Iic t ×ˢ (Set.univ : Set Ω) =
        (Set.Ioi t ×ˢ (Set.univ : Set Ω))ᶜ := by ext ⟨a, b⟩; simp [not_lt]
    rw [this]; exact (measurableSet_predictable_Ioi_prod (i := t) MeasurableSet.univ).compl
  refine ⟨hsm_raw, ?_⟩
  set C_S := M * Real.exp (max a 0 * (T : ℝ))
  have hCS_nn : 0 ≤ C_S := mul_nonneg hG.1.le (Real.exp_pos _).le
  have hpw : ∀ z : ℝ≥0 × Ω,
      ‖convModeRaw S e B T t X_pred k j z‖ ≤
        C_S * ((L_B : ℝ) * ‖X_pred z‖ + ‖B 0 k‖) := fun z ↦ by
    dsimp [convModeRaw]
    split_ifs with hzt
    · have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hzt)
      have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
        (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
      rw [max_eq_left hτ0]
      have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
        (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
            (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
      have hBk_le : ‖B (X_pred z) k‖ ≤ (L_B : ℝ) * ‖X_pred z‖ + ‖B 0 k‖ := by
        have h1 : ‖B (X_pred z) k - B 0 k‖ ≤ (L_B : ℝ) * ‖X_pred z‖ := by
          have hs := ((hB_sum (X_pred z) 0).le_tsum k fun _ _ ↦ sq_nonneg _).trans
            (hB_lip (X_pred z) 0)
          simp only [sub_zero] at hs
          nlinarith [norm_nonneg (B (X_pred z) k - B 0 k),
            mul_nonneg L_B.coe_nonneg (norm_nonneg (X_pred z))]
        have := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k)
        rw [sub_add_cancel] at this; linarith
      calc ‖⟪e j, S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)⟫‖
          ≤ ‖e j‖ * ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)‖ := norm_inner_le_norm _ _
        _ = ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)‖ := by rw [e.orthonormal.1 j, one_mul]
        _ ≤ C_S * ‖B (X_pred z) k‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
        _ ≤ C_S * ((L_B : ℝ) * ‖X_pred z‖ + ‖B 0 k‖) := mul_le_mul_of_nonneg_left hBk_le hCS_nn
    · simp only [abs_zero]; positivity
  have : IsFiniteMeasure (timeMeasureT T) :=
    ⟨by rw [timeMeasureT, Measure.restrict_apply_univ,
          MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (trimMeasureT (μ := μ) T ℱ) :=
    ⟨by dsimp only [trimMeasureT]
        rw [trim_measurableSet_eq ℱ.predictable_le_prod MeasurableSet.univ,
          show (Set.univ : Set (ℝ≥0 × Ω)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
          Measure.prod_prod, show μ Set.univ = 1 from measure_univ, mul_one]
        exact measure_lt_top (timeMeasureT T) Set.univ⟩
  have hdom : MemLp (fun z : ℝ≥0 × Ω ↦ C_S * ((L_B : ℝ) * ‖X_pred z‖ + ‖B 0 k‖)) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    (((Lp.memLp X_pred).norm.const_mul (L_B : ℝ)).add (memLp_const ‖B 0 k‖)).const_mul C_S
  exact hdom.mono hsm_raw.aestronglyMeasurable (ae_of_all _ fun z ↦ by
    have hnn : 0 ≤ C_S * ((L_B : ℝ) * ‖X_pred z‖ + ‖B 0 k‖) := by positivity
    rw [Real.norm_of_nonneg hnn]; exact hpw z)

/-- Constructed predictable `(k, j)` mode integrand in `PredictableL2 μ ℱ T`. -/
def convModePred {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ))
    (k j : ℕ) : PredictableL2 μ ℱ T :=
  (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t htT X_pred k j).2.toLp
    (convModeRaw S e B T t X_pred k j)

omit [CompleteSpace H] in
private lemma convModePred_ae {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) (k j : ℕ) :
    ⇑(convModePred S hG e B hB0_sum hB_sum hB_lip T t htT X_pred k j)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] convModeRaw S e B T t X_pred k j := by
  unfold convModePred; exact MemLp.coeFn_toLp _

/-- **Constructed Multiplicative Stochastic Convolution `W_A(X)(t) = ∫₀ᵗ S(t-s) B(X_s) dW_s`**
directly in `Lp H 2 μ` — ZERO assumed `Φ`! -/
def stochConvMult {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) : Lp H 2 μ :=
  hsItoIntegral hW e T t (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT X_pred)

omit [CompleteSpace H] in
/-- **Exact Parseval + Tonelli energy identity** for ANY predictable `L²` integrand `Z` on
`(0, t] × Ω`! -/
private lemma convMode_tsum_norm_sq_eq {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ))
    (Y_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) :
    let Φ := convModePred S hG e B hB0_sum hB_sum hB_lip T t htT X_pred
    let Ψ := convModePred S hG e B hB0_sum hB_sum hB_lip T t htT Y_pred
    Summable (fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) ∧
    (∑' p : ℕ × ℕ,
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∫ ω, ∑' k : ℕ,
        ‖S.op ((t : ℝ) - (s : ℝ)) (B (X_pred (s, ω)) k - B (Y_pred (s, ω)) k)‖ ^ 2
        ∂μ ∂btMeasure := by
  intro Φ Ψ
  set C_S := M * Real.exp (max a 0 * (T : ℝ))
  have hCS_nn : 0 ≤ C_S := mul_nonneg hG.1.le (Real.exp_pos _).le
  let band : Set (ℝ≥0 × Ω) := Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)
  have hband_p : MeasurableSet[ℱ.predictable] band :=
    measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
  have hres_eq : (trimMeasureT (μ := μ) T ℱ).restrict band =
      (((btMeasure.restrict (Set.Ioc 0 t)).prod μ)).trim ℱ.predictable_le_prod := by
    rw [trimMeasureT, restrict_trim ℱ.predictable_le_prod _ hband_p]
    congr 1
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
  have hterm_eq : ∀ p : ℕ × ℕ,
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 =
        ∫ z in band, ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
          (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2 ∂((timeMeasureT T).prod μ) := fun p ↦ by
    rw [itoProcessCLM_norm_sq (hW.brownian p.1) htT (hW.measurable p.1)]
    have hae : (fun z ↦ (Φ p.1 p.2 - Ψ p.1 p.2) z ^ 2)
        =ᵐ[(trimMeasureT (μ := μ) T ℱ).restrict band]
        fun z ↦ ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (Φ p.1 p.2) (Ψ p.1 p.2)),
        ae_restrict_of_ae (convModePred_ae S hG e B hB0_sum hB_sum hB_lip T t htT X_pred p.1 p.2),
        ae_restrict_of_ae (convModePred_ae S hG e B hB0_sum hB_sum hB_lip T t htT Y_pred p.1 p.2),
        ae_restrict_mem hband_p] with z hsub h1 h2 hz
      have hzt : z.1 ≤ t := hz.1.2
      rw [hsub, Pi.sub_apply, h1, h2]
      dsimp [convModeRaw]
      rw [ite_eq_left hzt, ite_eq_left hzt,
        max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hzt)),
        ← inner_sub_right, ← map_sub]
    rw [integral_congr_ae hae]
    have hsm_band : StronglyMeasurable[ℱ.predictable]
        (band.indicator fun z : ℝ≥0 × Ω ↦
          (convModeRaw S e B T t X_pred p.1 p.2 z - convModeRaw S e B T t Y_pred p.1 p.2 z) ^ 2) :=
      (((convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t htT X_pred p.1 p.2).1.sub
        (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t htT Y_pred p.1 p.2).1).pow
        2).indicator hband_p
    have hswap : ∫ z in band, ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
          (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z in band, (convModeRaw S e B T t X_pred p.1 p.2 z -
          convModeRaw S e B T t Y_pred p.1 p.2 z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      integral_congr_ae ((ae_restrict_mem hband_p).mono fun z hz ↦ by
        dsimp only [convModeRaw]
        rw [ite_eq_left hz.1.2, ite_eq_left hz.1.2,
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)),
          ← inner_sub_right, ← map_sub])
    rw [hswap, ← integral_indicator hband_p]
    have htrim_eq : ∫ z, band.indicator (fun z ↦ (convModeRaw S e B T t X_pred p.1 p.2 z -
          convModeRaw S e B T t Y_pred p.1 p.2 z) ^ 2) z ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, band.indicator (fun z ↦ (convModeRaw S e B T t X_pred p.1 p.2 z -
          convModeRaw S e B T t Y_pred p.1 p.2 z) ^ 2) z ∂((timeMeasureT T).prod μ) :=
      by dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_band).symm
    rw [htrim_eq, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    exact integral_congr_ae ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun z hz ↦ by
        dsimp only [convModeRaw]
        rw [ite_eq_left hz.1.2, ite_eq_left hz.1.2,
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)),
          ← inner_sub_right, ← map_sub])
  -- Compute exact `ENNReal` tsum via Tonelli + Parseval!
  have hlint_term : ∀ p : ℕ × ℕ,
      ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1)
        (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) =
      ∫⁻ z in band, ENNReal.ofReal (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2) ∂((timeMeasureT T).prod μ) := fun p ↦ by
    rw [hterm_eq p]
    have hint : Integrable (fun z ↦ ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2) (((timeMeasureT T).prod μ).restrict band) := by
      have hm1 := memLp_of_memLp_trim ℱ.predictable_le_prod
        (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t htT X_pred p.1 p.2).2
      have hm2 := memLp_of_memLp_trim ℱ.predictable_le_prod
        (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t htT Y_pred p.1 p.2).2
      exact (((hm1.sub hm2).integrable_norm_pow (by norm_num)).mono_measure
        Measure.restrict_le_self).congr ((ae_restrict_mem
          (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
            have hzt : z.1 ≤ t := hz.1.2
            dsimp [convModeRaw]
            change ‖convModeRaw S e B T t X_pred p.1 p.2 z -
              convModeRaw S e B T t Y_pred p.1 p.2 z‖ ^ 2 = _
            dsimp only [convModeRaw]
            rw [ite_eq_left hzt, ite_eq_left hzt,
              max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hzt)),
              ← inner_sub_right, ← map_sub, Real.norm_eq_abs, sq_abs])
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hparseval_z : ∀ z ∈ band, ∀ k : ℕ,
      (∑' j : ℕ, ENNReal.ofReal (⟪e j, S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) k - B (Y_pred z) k)⟫ ^ 2)) =
      ENNReal.ofReal (‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2) := by
    intro z _ k
    set v := S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)
    have hs : Summable fun j : ℕ ↦ ⟪e j, v⟫ ^ 2 :=
      ((lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
        fun j ↦ by simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hts : ∑' j : ℕ, ⟪e j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr v)
      simpa [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, e.repr.norm_map v] using h1.symm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts]
  have hae_m_p : ∀ p : ℕ × ℕ, AEMeasurable (fun z : ℝ≥0 × Ω ↦
      ENNReal.ofReal (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) p.1 - B (Y_pred z) p.1)⟫ ^ 2)) (((timeMeasureT T).prod μ).restrict band) := by
    intro p
    have hm1 := (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
      T t htT X_pred p.1 p.2).1
    have hm2 := (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
      T t htT Y_pred p.1 p.2).1
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        (convModeRaw S e B T t X_pred p.1 p.2 z -
          convModeRaw S e B T t Y_pred p.1 p.2 z) ^ 2) :=
      ((hm1.sub hm2).pow 2).mono ℱ.predictable_le_prod
    exact (ENNReal.continuous_ofReal.measurable.comp hsm.measurable).aemeasurable.congr
      ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
        dsimp only [Function.comp_def, convModeRaw]
        rw [ite_eq_left hz.1.2, ite_eq_left hz.1.2,
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)),
          ← inner_sub_right, ← map_sub])
  have htsum_enn : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t
      (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2)) =
      ∫⁻ z in band, ENNReal.ofReal (∑' k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2) ∂((timeMeasureT T).prod μ) := by
    simp_rw [hlint_term]
    rw [← lintegral_tsum hae_m_p]
    refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun z hz ↦ ?_)
    dsimp only; rw [ENNReal.tsum_prod']
    simp_rw [hparseval_z z hz]
    have hs_k : Summable fun k : ℕ ↦ ‖S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2 := by
      have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
      have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
        (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
      have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
        (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
            (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((hB_sum (X_pred z) (Y_pred z)).mul_left (C_S ^ 2))
      have hn : ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ≤
          C_S * ‖B (X_pred z) k - B (Y_pred z) k‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
      nlinarith [norm_nonneg (S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)),
        norm_nonneg (B (X_pred z) k - B (Y_pred z) k)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs_k).symm
  have hRHS_fin : (∫⁻ z in band, ENNReal.ofReal (∑' k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ))
      (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2) ∂((timeMeasureT T).prod μ)) < ⊤ := by
    have hdom_le : ∀ z ∈ band, ∑' k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ))
        (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2 ≤
        C_S ^ 2 * (L_B : ℝ) ^ 2 * ‖X_pred z - Y_pred z‖ ^ 2 := fun z hz ↦ by
      have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
      have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
        (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
      have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
        (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
            (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
      have hpw_k : ∀ k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2 ≤
          C_S ^ 2 * ‖B (X_pred z) k - B (Y_pred z) k‖ ^ 2 := fun k ↦ by
        have hn := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg (B (X_pred z) k - B (Y_pred z) k)))
        nlinarith [norm_nonneg (S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)),
          norm_nonneg (B (X_pred z) k - B (Y_pred z) k)]
      have hsk := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
        ((hB_sum _ _).mul_left (C_S ^ 2))
      calc ∑' k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2
          ≤ ∑' k : ℕ, C_S ^ 2 * ‖B (X_pred z) k - B (Y_pred z) k‖ ^ 2 :=
            hsk.tsum_le_tsum hpw_k ((hB_sum _ _).mul_left (C_S ^ 2))
        _ = C_S ^ 2 * ∑' k : ℕ, ‖B (X_pred z) k - B (Y_pred z) k‖ ^ 2 := tsum_mul_left
        _ ≤ C_S ^ 2 * ((L_B : ℝ) ^ 2 * ‖X_pred z - Y_pred z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hB_lip _ _) (sq_nonneg _)
        _ = C_S ^ 2 * (L_B : ℝ) ^ 2 * ‖X_pred z - Y_pred z‖ ^ 2 := by ring
    have hint_dom : Integrable (fun z ↦ C_S ^ 2 * (L_B : ℝ) ^ 2 * ‖X_pred z - Y_pred z‖ ^ 2)
        ((timeMeasureT T).prod μ) :=
      ((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)).sub
        (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp Y_pred))
        ).integrable_norm_pow (by norm_num) |>.const_mul (C_S ^ 2 * (L_B : ℝ) ^ 2)
    refine (lintegral_mono_ae ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun z hz ↦ ENNReal.ofReal_le_ofReal (hdom_le z hz))).trans_lt ?_
    refine (lintegral_mono_set (Set.subset_univ _)).trans_lt ?_
    rw [Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_dom (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hsum : Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 :=
    summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) (htsum_enn ▸ hRHS_fin.ne)
  refine ⟨hsum, ?_⟩
  have hprod_eq : ((timeMeasureT T).prod μ).restrict band =
      (btMeasure.restrict (Set.Ioc 0 t)).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
  have hint_fn : Integrable (fun z : ℝ≥0 × Ω ↦ ∑' k : ℕ,
      ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2)
      ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) := by
    rw [← hprod_eq]
    have hae_m : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ∑' k : ℕ,
        ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2)
        (((timeMeasureT T).prod μ).restrict band) := by
      have hm_k : ∀ k : ℕ, AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2)
          (((timeMeasureT T).prod μ).restrict band) := fun k ↦ by
        have hBk : Continuous (fun v : H ↦ B v k) :=
          LipschitzWith.continuous (K := L_B) (LipschitzWith.of_dist_le_mul fun x y ↦ by
            rw [dist_eq_norm, dist_eq_norm]
            have hle := ((hB_sum x y).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hB_lip x y)
            nlinarith [norm_nonneg (B x k - B y k),
              mul_nonneg L_B.coe_nonneg (norm_nonneg (x - y))])
        have hS := continuous_semigroup_max_uncurry S hG
        have hcont_k : Continuous (fun q : ℝ × (H × H) ↦
            ‖S.op (max q.1 0) (B q.2.1 k - B q.2.2 k)‖ ^ 2) :=
          ((hS.comp (continuous_fst.prodMk
            ((hBk.comp (continuous_fst.comp continuous_snd)).sub
              (hBk.comp (continuous_snd.comp continuous_snd))))).norm).pow 2
        have hpair : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
            ((t : ℝ) - (z.1 : ℝ), (X_pred z, Y_pred z))) :=
          (stronglyMeasurable_const.sub
            (NNReal.continuous_coe.comp_stronglyMeasurable
              measurable_fst.stronglyMeasurable)).prodMk
            (((Lp.stronglyMeasurable X_pred).mono ℱ.predictable_le_prod).prodMk
              ((Lp.stronglyMeasurable Y_pred).mono ℱ.predictable_le_prod))
        exact (hcont_k.comp_stronglyMeasurable hpair).aestronglyMeasurable.congr
          ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
            dsimp only
            rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
      have hsum_k : ∀ᵐ z ∂(((timeMeasureT T).prod μ).restrict band),
          Summable fun k : ℕ ↦ ‖S.op ((t : ℝ) - (z.1 : ℝ))
            (B (X_pred z) k - B (Y_pred z) k)‖ ^ 2 :=
        (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
          have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
          have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
            (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
          have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
            (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
          exact ((hB_sum (X_pred z) (Y_pred z)).mul_left (C_S ^ 2)).of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) fun k ↦ by
              have hn := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hOp (norm_nonneg (B (X_pred z) k - B (Y_pred z) k)))
              nlinarith [norm_nonneg (S.op ((t : ℝ) - (z.1 : ℝ))
                (B (X_pred z) k - B (Y_pred z) k)),
                norm_nonneg (B (X_pred z) k - B (Y_pred z) k)]
      exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hm_k k)
        (hsum_k.mono fun z hz ↦ hz.hasSum.tendsto_sum_nat)
    refine ⟨hae_m, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [Real.enorm_eq_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] using hRHS_fin
  have hof : ENNReal.ofReal (∑' p : ℕ × ℕ, ‖itoProcessCLM (hW.brownian p.1) T t
      (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) =
      ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ≥0) t, ∫ ω, ∑' k : ℕ,
        ‖S.op ((t : ℝ) - (s : ℝ)) (B (X_pred (s, ω)) k - B (Y_pred (s, ω)) k)‖ ^ 2
        ∂μ ∂btMeasure) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum, htsum_enn, hprod_eq,
      ← integral_prod _ hint_fn]
    exact (ofReal_integral_eq_lintegral_ofReal hint_fn
      (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)).symm
  exact ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) |>.mp hof

/-- **Unconditional `L²` Lipschitz bound & exact Itô isometry for `stochConvMult`**
(discharges `hΦ_sum`, `hdiff_sum`, AND `hhs_lip` simultaneously with ZERO extra assumptions!).
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 3 (Unconditional multiplicative HS stochastic convolution Ito isometry & Lipschitz)"
  (relation := adapted)]
theorem stochConvMult_sub_lip {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T t : ℝ≥0) (htT : t ≤ T)
    {X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)}
    (hX : IsAdaptedL2Cont ℱ T X) (hY : IsAdaptedL2Cont ℱ T Y) :
    ‖stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T t htT (predVersion T hX) -
      stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T t htT (predVersion T hY)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0 := by
  have hzero_pred : ∀ k j : ℕ,
      convModePred S hG e B hB0_sum hB_sum hB_lip T t htT (0 : Lp H 2 (trimMeasureT (μ := μ) T ℱ))
        k j = convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 k j := fun _ _ ↦ rfl
  -- Summability of `hsItoTerm` for `X` and `Y` follows from `convMode_tsum_norm_sq_eq` with `0`!
  have hsumm_of : ∀ Z : Lp H 2 (trimMeasureT (μ := μ) T ℱ),
      Summable (hsItoTerm hW e T t
        (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT Z)) := fun Z ↦ by
    have hB0_lip : ∀ x : H, ∑' k : ℕ, ‖B x k‖ ^ 2 ≤
        2 * (L_B : ℝ) ^ 2 * ‖x‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := fun x ↦ by
      have hpw_k : ∀ k : ℕ, ‖B x k‖ ^ 2 ≤ 2 * ‖B x k - B 0 k‖ ^ 2 + 2 * ‖B 0 k‖ ^ 2 := fun k ↦ by
        have ht : ‖B x k‖ ≤ ‖B x k - B 0 k‖ + ‖B 0 k‖ := by
          have := norm_add_le (B x k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
        nlinarith [sq_nonneg (‖B x k - B 0 k‖ - ‖B 0 k‖), norm_nonneg (B x k),
            norm_nonneg (B x k - B 0 k), norm_nonneg (B 0 k)]
      have hsx := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
        (((hB_sum x 0).mul_left 2).add (hB0_sum.mul_left 2))
      calc ∑' k : ℕ, ‖B x k‖ ^ 2
          ≤ ∑' k : ℕ, (2 * ‖B x k - B 0 k‖ ^ 2 + 2 * ‖B 0 k‖ ^ 2) :=
            hsx.tsum_le_tsum hpw_k (((hB_sum x 0).mul_left 2).add (hB0_sum.mul_left 2))
        _ = 2 * ∑' k : ℕ, ‖B x k - B 0 k‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := by
            rw [((hB_sum x 0).mul_left 2).tsum_add (hB0_sum.mul_left 2),
              tsum_mul_left, tsum_mul_left]
        _ ≤ 2 * (L_B : ℝ) ^ 2 * ‖x‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := by
            have := hB_lip x 0; simp only [sub_zero] at this; linarith
    have hsum_Z0 := (convMode_tsum_norm_sq_eq S hG hW e B hB0_sum hB_sum hB_lip T t htT Z 0).1
    have hsum_0 : Summable (fun p : ℕ × ℕ ↦ ‖itoProcessCLM (hW.brownian p.1) T t
        (hW.measurable p.1)
        (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 p.1 p.2)‖ ^ 2) := by
      set C_S := M * Real.exp (max a 0 * (T : ℝ))
      let band : Set (ℝ≥0 × Ω) := Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)
      have hband_p : MeasurableSet[ℱ.predictable] band :=
        measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
      have hfin : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t
          (hW.measurable p.1)
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 p.1 p.2)‖ ^ 2)) ≠ ⊤ := by
        have hle_p : ∀ p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t
            (hW.measurable p.1)
            (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 p.1 p.2)‖ ^ 2) ≤
            ∫⁻ z in band, ENNReal.ofReal (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ))
              (B 0 p.1)⟫ ^ 2) ∂((timeMeasureT T).prod μ) := fun p ↦ by
          rw [itoProcessCLM_norm_sq (hW.brownian p.1) htT (hW.measurable p.1)]
          have hmem0 := convModeRaw_sm_and_memLp (μ := μ) (ℱ := ℱ) S hG e B hB0_sum hB_sum
            hB_lip T t htT 0 p.1 p.2
          have hae_z : (fun z ↦ (convModePred (μ := μ) (ℱ := ℱ) S hG e B hB0_sum hB_sum
              hB_lip T t htT 0 p.1 p.2)
                z ^ 2) =ᵐ[(trimMeasureT (μ := μ) T ℱ).restrict band]
              fun z ↦ ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2 := by
            filter_upwards [ae_restrict_of_ae (convModePred_ae S hG e B hB0_sum hB_sum
                hB_lip T t htT 0 p.1 p.2),
              ae_restrict_of_ae (Lp.coeFn_zero H 2 (trimMeasureT (μ := μ) T ℱ)),
              ae_restrict_mem hband_p] with z h1 h0 hz
            rw [h1]; dsimp [convModeRaw]
            rw [ite_eq_left hz.1.2,
              max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))]
            have h0' : (0 : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) z = (0 : H) := h0
            exact congrArg (fun v : H ↦ ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B v p.1)⟫ ^ 2) h0'
          have hsm_b : StronglyMeasurable[ℱ.predictable] (band.indicator fun z : ℝ≥0 × Ω ↦
              ⟪e p.2, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B 0 p.1)⟫ ^ 2) := by
            have hc : Continuous (fun r : ℝ ↦ ⟪e p.2, S.op (max ((t : ℝ) - r) 0) (B 0 p.1)⟫ ^ 2) :=
              (continuous_const.inner ((continuous_semigroup_max_uncurry S hG).comp
                ((continuous_const.sub continuous_id).prodMk continuous_const))).pow 2
            exact ((hc.measurable.comp (NNReal.continuous_coe.measurable.comp
              (measurable_fst_predictable ℱ))).stronglyMeasurable).indicator hband_p
          have hint_eq : ∫ z in band, (convModePred (μ := μ) (ℱ := ℱ) S hG e B hB0_sum hB_sum
              hB_lip T t htT 0 p.1 p.2) z ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
              ∫ z in band, ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2
                ∂((timeMeasureT T).prod μ) := by
            rw [integral_congr_ae hae_z]
            have hswap : ∫ z in band, ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2
                  ∂(trimMeasureT (μ := μ) T ℱ) =
                ∫ z in band, ⟪e p.2, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B 0 p.1)⟫ ^ 2
                  ∂(trimMeasureT (μ := μ) T ℱ) :=
              integral_congr_ae ((ae_restrict_mem hband_p).mono fun z hz ↦ by
                dsimp only
                rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
            rw [hswap, ← integral_indicator hband_p]
            have htr : ∫ z, band.indicator (fun z : ℝ≥0 × Ω ↦
                  ⟪e p.2, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B 0 p.1)⟫ ^ 2) z
                  ∂(trimMeasureT (μ := μ) T ℱ) =
                ∫ z, band.indicator (fun z : ℝ≥0 × Ω ↦
                  ⟪e p.2, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B 0 p.1)⟫ ^ 2) z
                  ∂((timeMeasureT T).prod μ) := by
              dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_b).symm
            rw [htr, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
            exact integral_congr_ae ((ae_restrict_mem
              (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                dsimp only
                rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
          rw [hint_eq]
          have hint0 : Integrable (fun z : ℝ≥0 × Ω ↦
              ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2)
              (((timeMeasureT T).prod μ).restrict band) := by
            refine (integrable_const (C_S ^ 2 * ‖B 0 p.1‖ ^ 2)).mono' ?_ ?_
            · have hc : Continuous (fun r : ℝ ↦
                  ⟪e p.2, S.op (max ((t : ℝ) - r) 0) (B 0 p.1)⟫ ^ 2) :=
                (continuous_const.inner ((continuous_semigroup_max_uncurry S hG).comp
                  ((continuous_const.sub continuous_id).prodMk continuous_const))).pow 2
              have hsm0 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                  ⟪e p.2, S.op (max ((t : ℝ) - (z.1 : ℝ)) 0) (B 0 p.1)⟫ ^ 2) :=
                (hc.measurable.comp (NNReal.continuous_coe.measurable.comp
                  measurable_fst)).stronglyMeasurable
              exact hsm0.aestronglyMeasurable.congr
                ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                  dsimp only
                  rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
            · exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
                have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
                  (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
                have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
                  (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                      (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
                have h1 : |⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫| ≤ C_S * ‖B 0 p.1‖ := by
                  calc _ ≤ ‖e p.2‖ * ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)‖ :=
                        abs_real_inner_le_norm _ _
                    _ = ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)‖ := by
                        rw [e.orthonormal.1 p.2, one_mul]
                    _ ≤ C_S * ‖B 0 p.1‖ := (ContinuousLinearMap.le_opNorm _ _).trans
                        (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
                nlinarith [abs_nonneg ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫, sq_abs
                  ⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫]
          exact (ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ fun _ ↦ sq_nonneg _)).le
        have hlt_top : (∑' p : ℕ × ℕ, ∫⁻ z in band, ENNReal.ofReal
            (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2)
            ∂((timeMeasureT T).prod μ)) < ⊤ := by
          have ham : ∀ p : ℕ × ℕ, AEMeasurable (fun z : ℝ≥0 × Ω ↦
              ENNReal.ofReal (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2))
              (((timeMeasureT T).prod μ).restrict band) := fun p ↦ by
            have hc : Continuous (fun r : ℝ ↦
                ⟪e p.2, S.op (max ((t : ℝ) - r) 0) (B 0 p.1)⟫ ^ 2) :=
              (continuous_const.inner ((continuous_semigroup_max_uncurry S hG).comp
                ((continuous_const.sub continuous_id).prodMk continuous_const))).pow 2
            exact ((ENNReal.continuous_ofReal.comp hc).measurable.comp
              (NNReal.continuous_coe.measurable.comp measurable_fst)).aemeasurable.congr
              ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                dsimp only [Function.comp_def]
                rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
          rw [← lintegral_tsum ham]
          have hbd_z : ∀ z ∈ band, ∑' p : ℕ × ℕ, ENNReal.ofReal
              (⟪e p.2, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 p.1)⟫ ^ 2) ≤
              ENNReal.ofReal (C_S ^ 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2) := fun z hz ↦ by
            rw [ENNReal.tsum_prod']
            have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
            have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
              (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
            have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
              (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                  (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
            have hk_le : ∀ k : ℕ, ∑' j : ℕ, ENNReal.ofReal
                (⟪e j, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 k)⟫ ^ 2) ≤
                ENNReal.ofReal (C_S ^ 2 * ‖B 0 k‖ ^ 2) := fun k ↦ by
              set v := S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 k)
              have hs : Summable fun j : ℕ ↦ ⟪e j, v⟫ ^ 2 :=
                ((lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
                  fun j ↦ by simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              have hts : ∑' j : ℕ, ⟪e j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
                have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
                  (e.repr v)
                simpa [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, e.repr.norm_map v]
                  using h1.symm
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts]
              refine ENNReal.ofReal_le_ofReal ?_
              have hn := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hOp (norm_nonneg (B 0 k)))
              nlinarith [norm_nonneg v, norm_nonneg (B 0 k)]
            calc ∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal
                    (⟪e j, S.op ((t : ℝ) - (z.1 : ℝ)) (B 0 k)⟫ ^ 2)
                ≤ ∑' k : ℕ, ENNReal.ofReal (C_S ^ 2 * ‖B 0 k‖ ^ 2) := ENNReal.tsum_le_tsum hk_le
              _ = ENNReal.ofReal (∑' k : ℕ, C_S ^ 2 * ‖B 0 k‖ ^ 2) :=
                  (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                    (hB0_sum.mul_left (C_S ^ 2))).symm
              _ = ENNReal.ofReal (C_S ^ 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2) := by rw [tsum_mul_left]
          refine (lintegral_mono_ae ((ae_restrict_mem
            (measurableSet_Ioc.prod MeasurableSet.univ)).mono hbd_z)).trans_lt ?_
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
        exact ((ENNReal.tsum_le_tsum hle_p).trans_lt hlt_top).ne
      exact summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) hfin
    have hsum_Z : Summable fun p : ℕ × ℕ ↦ ‖itoProcessCLM (hW.brownian p.1) T t
        (hW.measurable p.1)
        (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT Z p.1 p.2)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ by
        set u := itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1)
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT Z p.1 p.2 -
            convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 p.1 p.2)
        set v := itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1)
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT 0 p.1 p.2)
        have heq : itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1)
            (convModePred S hG e B hB0_sum hB_sum hB_lip T t htT Z p.1 p.2) = u + v := by
          dsimp [u, v]; rw [← map_add, sub_add_cancel]
        rw [heq]; nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v),
      norm_nonneg u, norm_nonneg v])
        ((hsum_Z0.mul_left 2).add (hsum_0.mul_left 2))
    exact (hsItoIntegral_isometry hW e T t _ hsum_Z).1
  obtain ⟨hdiff_sum, hdiff_eq⟩ :=
    convMode_tsum_norm_sq_eq S hG hW e B hB0_sum hB_sum hB_lip T t htT
      (predVersion T hX) (predVersion T hY)
  dsimp only [stochConvMult]
  rw [hsItoIntegral_sub_norm_sq hW e T t _ _ (hsumm_of _) (hsumm_of _) hdiff_sum, hdiff_eq]
  have hRHS_cont : ContinuousOn (fun s : ℝ ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s)) * (L_B : ℝ) ^ 2 *
          ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
      else 0) (Set.Icc (0 : ℝ) (T : ℝ)) := by
    have h1 : Continuous (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
        M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s.1)) * (L_B : ℝ) ^ 2 *
          ‖X s - Y s‖ ^ 2) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_subtype_val)))).mul
        continuous_const |>.mul (((X.continuous.sub Y.continuous).norm).pow 2)
    exact (h1.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
      fun r ↦ ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩)).continuousOn.congr
      fun r hr ↦ by
        have hcl : max 0 (min r (T : ℝ)) = r := by rw [min_eq_left hr.2, max_eq_right hr.1]
        simp only [dite_eq_left hr, Function.comp_def, id_eq, hcl]
  have hRHS_asm : AEStronglyMeasurable (fun s : ℝ ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s)) * (L_B : ℝ) ^ 2 *
          ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
      else 0) volume := by
    have hind : (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0) =
        Set.indicator (Set.Icc 0 (T : ℝ)) (fun s : ℝ ↦
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - s)) * (L_B : ℝ) ^ 2 *
              ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
          else 0) :=
      funext fun s ↦ by by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [Set.indicator, hs]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hRHS_cont.aestronglyMeasurable measurableSet_Icc)
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    ← setIntegral_btMeasure_eq_volume _ hRHS_asm]
  have hle_m : btMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasureT T := by
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]; exact Measure.restrict_le_self
  have hae_X := ae_mono hle_m (predVersion_ae_slice T hX)
  have hae_Y := ae_mono hle_m (predVersion_ae_slice T hY)
  have hRHS_int : Integrable (fun s : ℝ≥0 ↦
      if hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) * (L_B : ℝ) ^ 2 *
          ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
      else 0) (btMeasure.restrict (Set.Ioc 0 t)) := by
    have hcont_t : ContinuousOn (fun s : ℝ≥0 ↦
        if hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0) (Set.Icc 0 t) :=
      (hRHS_cont.comp NNReal.continuous_coe.continuousOn fun s hs ↦
        ⟨s.coe_nonneg, (NNReal.coe_le_coe.mpr hs.2).trans (NNReal.coe_le_coe.mpr htT)⟩)
    exact (hcont_t.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hLHS_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ∑' k : ℕ,
      ‖S.op ((t : ℝ) - (s : ℝ)) (B (predVersion T hX (s, ω)) k -
        B (predVersion T hY (s, ω)) k)‖ ^ 2 ∂μ) (btMeasure.restrict (Set.Ioc 0 t)) := by
    set C_S := M * Real.exp (max a 0 * (T : ℝ))
    have hdom := (((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (predVersion T hX))).sub
      (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (predVersion T hY)))
      ).integrable_norm_pow (by norm_num)).const_mul (C_S ^ 2 * (L_B : ℝ) ^ 2)
    have hdom_r : Integrable (fun z ↦ C_S ^ 2 * (L_B : ℝ) ^ 2 *
        ‖predVersion T hX z - predVersion T hY z‖ ^ 2)
        ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) := by
      have hprod_le : (btMeasure.restrict (Set.Ioc 0 t)).prod μ ≤ (timeMeasureT T).prod μ := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        exact Measure.prod_mono Measure.restrict_le_self le_rfl
      exact hdom.mono_measure hprod_le
    have hB_k : ∀ k : ℕ, Continuous (fun v : H ↦ B v k) := fun k ↦
      LipschitzWith.continuous (K := L_B) (LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        have hle := ((hB_sum x y).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hB_lip x y)
        nlinarith [norm_nonneg (B x k - B y k),
          mul_nonneg L_B.coe_nonneg (norm_nonneg (x - y))])
    have hprod_int : Integrable (fun z : ℝ≥0 × Ω ↦ ∑' k : ℕ,
        ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
          B (predVersion T hY z) k)‖ ^ 2) ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) := by
      refine hdom_r.mono' ?_ ?_
      · have hm_k : ∀ k : ℕ, AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
            ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
              B (predVersion T hY z) k)‖ ^ 2)
            ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) := fun k ↦ by
          have hc : Continuous (fun q : ℝ × (H × H) ↦
              ‖S.op (max q.1 0) (B q.2.1 k - B q.2.2 k)‖ ^ 2) :=
            (((continuous_semigroup_max_uncurry S hG).comp
              (continuous_fst.prodMk
                (((hB_k k).comp (continuous_fst.comp continuous_snd)).sub
                  ((hB_k k).comp (continuous_snd.comp continuous_snd))))).norm).pow 2
          have hp : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
              ((t : ℝ) - (z.1 : ℝ), (predVersion T hX z, predVersion T hY z))) :=
            (stronglyMeasurable_const.sub (NNReal.continuous_coe.comp_stronglyMeasurable
              measurable_fst.stronglyMeasurable)).prodMk
              (((Lp.stronglyMeasurable (predVersion T hX)).mono ℱ.predictable_le_prod).prodMk
                ((Lp.stronglyMeasurable (predVersion T hY)).mono ℱ.predictable_le_prod))
          exact (hc.comp_stronglyMeasurable hp).aestronglyMeasurable.congr
            ((show ∀ᵐ z : ℝ≥0 × Ω ∂((btMeasure.restrict (Set.Ioc 0 t)).prod μ),
                z ∈ Set.Ioc 0 t ×ˢ Set.univ from by
              rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
              exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
              fun z ⟨hz, _⟩ ↦ by
                dsimp only
                rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2))])
        have hsum_ae : ∀ᵐ z ∂((btMeasure.restrict (Set.Ioc 0 t)).prod μ),
            Summable fun k : ℕ ↦ ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
              B (predVersion T hY z) k)‖ ^ 2 := by
          have hz_ae : ∀ᵐ z : ℝ≥0 × Ω ∂((btMeasure.restrict (Set.Ioc 0 t)).prod μ),
              z ∈ Set.Ioc 0 t ×ˢ Set.univ := by
            rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
          filter_upwards [hz_ae] with z ⟨hz, _⟩
          have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2)
          have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
            (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
          have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
            (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
          exact ((hB_sum (predVersion T hX z) (predVersion T hY z)).mul_left
            (C_S ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
            have hn : ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
                B (predVersion T hY z) k)‖ ≤
                C_S * ‖B (predVersion T hX z) k - B (predVersion T hY z) k‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
            rwa [mul_pow] at hsq
        exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
          (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hm_k k)
          (hsum_ae.mono fun z hz ↦ hz.hasSum.tendsto_sum_nat)
      · have hz_ae : ∀ᵐ z : ℝ≥0 × Ω ∂((btMeasure.restrict (Set.Ioc 0 t)).prod μ),
            z ∈ Set.Ioc 0 t ×ˢ Set.univ := by
          rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
        filter_upwards [hz_ae] with z ⟨hz, _⟩
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
        have hτ0 : 0 ≤ (t : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2)
        have hτT : (t : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
          (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT)
        have hOp : ‖S.op ((t : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
          (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
              (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
        have hpw_k : ∀ k : ℕ, ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
            B (predVersion T hY z) k)‖ ^ 2 ≤
            C_S ^ 2 * ‖B (predVersion T hX z) k - B (predVersion T hY z) k‖ ^ 2 := fun k ↦ by
          have hn : ‖S.op ((t : ℝ) - (z.1 : ℝ)) (B (predVersion T hX z) k -
              B (predVersion T hY z) k)‖ ≤
              C_S * ‖B (predVersion T hX z) k - B (predVersion T hY z) k‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
          rwa [mul_pow] at hsq
        have hsk := ((hB_sum (predVersion T hX z) (predVersion T hY z)).mul_left
          (C_S ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
        calc _ ≤ ∑' k : ℕ, C_S ^ 2 * ‖B (predVersion T hX z) k -
                B (predVersion T hY z) k‖ ^ 2 :=
                hsk.tsum_le_tsum hpw_k ((hB_sum _ _).mul_left (C_S ^ 2))
          _ = C_S ^ 2 * ∑' k : ℕ, ‖B (predVersion T hX z) k -
                B (predVersion T hY z) k‖ ^ 2 := tsum_mul_left
          _ ≤ C_S ^ 2 * ((L_B : ℝ) ^ 2 * ‖predVersion T hX z - predVersion T hY z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hB_lip _ _) (sq_nonneg _)
          _ = _ := by ring
    exact hprod_int.integral_prod_left
  refine integral_mono_ae hLHS_int hRHS_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_X, hae_Y] with s hs ⟨hsT, hXs⟩ ⟨_, hYs⟩
  rw [dite_eq_left hsT]
  have hτ0 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2)
  have hOp : ‖S.op ((t : ℝ) - (s : ℝ))‖ ^ 2 ≤
      M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) :=
    by
      have h1 : ‖S.op ((t : ℝ) - (s : ℝ))‖ ≤ M * Real.exp (max a 0 * ((t : ℝ) - (s : ℝ))) :=
        (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0)) hG.1.le)
      calc _ ≤ (M * Real.exp (max a 0 * ((t : ℝ) - (s : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M ^ 2 * Real.exp (max a 0 * ((t : ℝ) - (s : ℝ))) ^ 2 := by ring
        _ = _ := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hnorm_eq : ∫ ω, ‖X ⟨s, hsT⟩ ω - Y ⟨s, hsT⟩ ω‖ ^ 2 ∂μ = ‖X ⟨s, hsT⟩ - Y ⟨s, hsT⟩‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (X ⟨s, hsT⟩) (Y ⟨s, hsT⟩)] with ω hsub
    rw [hsub, Pi.sub_apply, real_inner_self_eq_norm_sq]
  rw [← hnorm_eq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    ((((Lp.memLp (X ⟨s, hsT⟩)).sub (Lp.memLp (Y ⟨s, hsT⟩))).integrable_norm_pow
      (by norm_num)).const_mul _ |>.congr (by
        filter_upwards [Lp.coeFn_sub (X ⟨s, hsT⟩) (Y ⟨s, hsT⟩)] with ω hsub
        rfl)) ?_
  filter_upwards [hXs, hYs] with ω h1 h2
  rw [h1, h2]
  have hpw_k : ∀ k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k)‖ ^ 2 ≤
      M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) *
        ‖B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k‖ ^ 2 := fun k ↦ by
    have hn := ContinuousLinearMap.le_opNorm (S.op ((t : ℝ) - (s : ℝ)))
      (B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg ‖B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k‖]
  have hsk := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
    ((hB_sum _ _).mul_left _)
  calc _ ≤ ∑' k : ℕ, M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) *
          ‖B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k‖ ^ 2 :=
          hsk.tsum_le_tsum hpw_k ((hB_sum _ _).mul_left _)
    _ = M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) *
          ∑' k : ℕ, ‖B (X ⟨s, hsT⟩ ω) k - B (Y ⟨s, hsT⟩ ω) k‖ ^ 2 := tsum_mul_left
    _ ≤ M ^ 2 * Real.exp (2 * max a 0 * ((t : ℝ) - (s : ℝ))) *
          ((L_B : ℝ) ^ 2 * ‖X ⟨s, hsT⟩ ω - Y ⟨s, hsT⟩ ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hB_lip _ _) (by positivity)
    _ = _ := by ring

/-- **Mean-square continuity & adaptedness** of the constructed stochastic convolution
`t ↦ stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T t X_pred` on `[0, T]`! -/
theorem stochConvMult_continuous_and_adapted {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (T : ℝ≥0) (X_pred : Lp H 2 (trimMeasureT (μ := μ) T ℱ)) :
    let W_proc : Set.Icc (0 : ℝ) (T : ℝ) → Lp H 2 μ := fun t ↦
      stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T
        (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred
    Continuous W_proc ∧
    ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] (W_proc t : Ω → H) μ := by
  intro W_proc
  set C_S := M * Real.exp (max a 0 * (T : ℝ))
  have hCS_nn : 0 ≤ C_S := mul_nonneg hG.1.le (Real.exp_pos _).le
  have hB0_lip : ∀ x : H, ∑' k : ℕ, ‖B x k‖ ^ 2 ≤
      2 * (L_B : ℝ) ^ 2 * ‖x‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := fun x ↦ by
    have hpw_k : ∀ k : ℕ, ‖B x k‖ ^ 2 ≤ 2 * ‖B x k - B 0 k‖ ^ 2 + 2 * ‖B 0 k‖ ^ 2 := fun k ↦ by
      have ht : ‖B x k‖ ≤ ‖B x k - B 0 k‖ + ‖B 0 k‖ := by
        have := norm_add_le (B x k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
      nlinarith [sq_nonneg (‖B x k - B 0 k‖ - ‖B 0 k‖), norm_nonneg (B x k),
            norm_nonneg (B x k - B 0 k), norm_nonneg (B 0 k)]
    have hsx := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
      (((hB_sum x 0).mul_left 2).add (hB0_sum.mul_left 2))
    calc ∑' k : ℕ, ‖B x k‖ ^ 2
        ≤ ∑' k : ℕ, (2 * ‖B x k - B 0 k‖ ^ 2 + 2 * ‖B 0 k‖ ^ 2) :=
          hsx.tsum_le_tsum hpw_k (((hB_sum x 0).mul_left 2).add (hB0_sum.mul_left 2))
      _ = 2 * ∑' k : ℕ, ‖B x k - B 0 k‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := by
          rw [((hB_sum x 0).mul_left 2).tsum_add (hB0_sum.mul_left 2),
            tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * (L_B : ℝ) ^ 2 * ‖x‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2 := by
          have := hB_lip x 0; simp only [sub_zero] at this; linarith
  -- **Adaptedness:** every `hsItoTerm` is `ℱ_t`-a.e.-strongly-measurable and `lpMeas` is closed!
  have hadapt : ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] (W_proc t : Ω → H) μ := fun t ↦ by
    set t' := Real.toNNReal t.1
    have : Fact (ℱ t' ≤ mΩ) := ⟨ℱ.le t'⟩
    rw [← mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)]
    have hcl : IsClosed (lpMeas H ℝ (ℱ t') 2 μ : Set (Lp H 2 μ)) := by
      have heq : (lpMeas H ℝ (ℱ t') 2 μ : Set (Lp H 2 μ)) =
          {f : Lp H 2 μ | AEStronglyMeasurable[ℱ t'] (f : Ω → H) μ} :=
        Set.ext fun _ ↦ mem_lpMeas_iff_aestronglyMeasurable
      rw [heq]; exact isClosed_aestronglyMeasurable (ℱ.le t')
    have hterm_mem : ∀ p : ℕ × ℕ,
        hsItoTerm hW e T t' (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
          (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred) p ∈
          lpMeas H ℝ (ℱ t') 2 μ := fun p ↦ by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      have h1 := itoProcessCLM_aeStronglyMeasurable (hW.brownian p.1) T t' (hW.measurable p.1)
        (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
          (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2)
      have h2 := h1.smul_const (e p.2)
      exact h2.congr (smulRightLpCLM_coeFn (e p.2) _).symm
    have hsum_t : Summable (hsItoTerm hW e T t'
        (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
          (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred)) := by
      have hB_t := convMode_tsum_norm_sq_eq S hG hW e B hB0_sum hB_sum hB_lip T t'
        (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred 0
      -- Reuse `hsItoIntegral_isometry` by bounding `‖Φ‖² ≤ 2‖Φ - Φ₀‖² + 2‖Φ₀‖²`.
      have hsum_sq : Summable fun p : ℕ × ℕ ↦ ‖hsItoTerm hW e T t'
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
            (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred) p‖ ^ 2 := by
        have hdom_enn : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t'
            (hW.measurable p.1) (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
              (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2)‖ ^ 2)) < ⊤ := by
          let band : Set (ℝ≥0 × Ω) := Set.Ioc (0 : ℝ≥0) t' ×ˢ (Set.univ : Set Ω)
          have hband_p : MeasurableSet[ℱ.predictable] band :=
            measurableSet_predictable_Ioc_prod 0 t' MeasurableSet.univ
          have hle_p : ∀ p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T t'
              (hW.measurable p.1) (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
                (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2)‖ ^ 2) ≤
              ∫⁻ z in band, ENNReal.ofReal (⟪e p.2, S.op ((t' : ℝ) - (z.1 : ℝ))
                (B (X_pred z) p.1)⟫ ^ 2) ∂((timeMeasureT T).prod μ) := fun p ↦ by
            rw [itoProcessCLM_norm_sq (hW.brownian p.1)
              (Real.toNNReal_le_iff_le_coe.mpr t.2.2) (hW.measurable p.1)]
            have hm := convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t'
              (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2
            have hae : (fun z ↦ (convModePred S hG e B hB0_sum hB_sum hB_lip T t'
                  (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2) z ^ 2)
                =ᵐ[(trimMeasureT (μ := μ) T ℱ).restrict band]
                fun z ↦ convModeRaw S e B T t' X_pred p.1 p.2 z ^ 2 := by
              filter_upwards [ae_restrict_of_ae (convModePred_ae S hG e B hB0_sum hB_sum hB_lip
                T t' (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2)] with z h1
              rw [h1]
            have hsm_b : StronglyMeasurable[ℱ.predictable] (band.indicator fun z : ℝ≥0 × Ω ↦
                convModeRaw S e B T t' X_pred p.1 p.2 z ^ 2) :=
              (hm.1.pow 2).indicator hband_p
            have htrim_eq : ∫ z, band.indicator (fun z ↦
                  convModeRaw S e B T t' X_pred p.1 p.2 z ^ 2) z ∂(trimMeasureT (μ := μ) T ℱ) =
                ∫ z, band.indicator (fun z ↦
                  convModeRaw S e B T t' X_pred p.1 p.2 z ^ 2) z ∂((timeMeasureT T).prod μ) :=
              by dsimp only [trimMeasureT]; exact (integral_trim ℱ.predictable_le_prod hsm_b).symm
            have hband_eq : ∫ z in band, convModeRaw S e B T t' X_pred p.1 p.2 z ^ 2
                  ∂((timeMeasureT T).prod μ) =
                ∫ z in band, ⟪e p.2, S.op ((t' : ℝ) - (z.1 : ℝ)) (B (X_pred z) p.1)⟫ ^ 2
                  ∂((timeMeasureT T).prod μ) :=
              integral_congr_ae ((ae_restrict_mem
                (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                  dsimp only [convModeRaw]
                  rw [ite_eq_left hz.1.2,
                    max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
            rw [integral_congr_ae hae, ← integral_indicator hband_p, htrim_eq,
              integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hband_eq]
            exact (ofReal_integral_eq_lintegral_ofReal
              (((memLp_of_memLp_trim ℱ.predictable_le_prod hm.2).integrable_norm_pow
                (by norm_num)).mono_measure Measure.restrict_le_self |>.congr
                ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                  dsimp [convModeRaw]; rw [ite_eq_left hz.1.2,
                    max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)),
                    sq_abs]))
              (ae_of_all _ fun _ ↦ sq_nonneg _)).le
          have ham : ∀ p : ℕ × ℕ, AEMeasurable (fun z : ℝ≥0 × Ω ↦
              ENNReal.ofReal (⟪e p.2, S.op ((t' : ℝ) - (z.1 : ℝ)) (B (X_pred z) p.1)⟫ ^ 2))
              (((timeMeasureT T).prod μ).restrict band) := fun p ↦ by
            have hm := (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T t'
              (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X_pred p.1 p.2).1
            exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
              ((hm.pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable).aemeasurable.congr
              ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
                dsimp [convModeRaw]; rw [ite_eq_left hz.1.2,
                  max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2))])
          refine (ENNReal.tsum_le_tsum hle_p).trans_lt ?_
          rw [← lintegral_tsum ham]
          have hdom_z : ∀ z ∈ band, ∑' p : ℕ × ℕ, ENNReal.ofReal
              (⟪e p.2, S.op ((t' : ℝ) - (z.1 : ℝ)) (B (X_pred z) p.1)⟫ ^ 2) ≤
              ENNReal.ofReal (C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 +
                2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2)) := fun z hz ↦ by
            rw [ENNReal.tsum_prod']
            have hτ0 : 0 ≤ (t' : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.1.2)
            have hτT : (t' : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
              (sub_le_self _ z.1.coe_nonneg).trans (Real.toNNReal_le_iff_le_coe.mpr t.2.2 |>
                NNReal.coe_le_coe.mpr)
            have hOp : ‖S.op ((t' : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
              (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                  (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
            have hk_le : ∀ k : ℕ, ∑' j : ℕ, ENNReal.ofReal
                (⟪e j, S.op ((t' : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)⟫ ^ 2) ≤
                ENNReal.ofReal (C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2) := fun k ↦ by
              set v := S.op ((t' : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)
              have hs : Summable fun j : ℕ ↦ ⟪e j, v⟫ ^ 2 :=
                ((lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
                  fun j ↦ by simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              have hts : ∑' j : ℕ, ⟪e j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
                have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
                  (e.repr v)
                simpa [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, e.repr.norm_map v]
                  using h1.symm
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts]
              refine ENNReal.ofReal_le_ofReal ?_
              have hn : ‖v‖ ≤ C_S * ‖B (X_pred z) k‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
              nlinarith [norm_nonneg v, norm_nonneg (B (X_pred z) k)]
            have hsk : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
              Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
                have ht : ‖B (X_pred z) k‖ ≤ ‖B (X_pred z) k - B 0 k‖ + ‖B 0 k‖ := by
                  have := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
                nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                  norm_nonneg (B 0 k)])
                (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
            calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2) :=
                    ENNReal.tsum_le_tsum hk_le
              _ = ENNReal.ofReal (C_S ^ 2 * ∑' k : ℕ, ‖B (X_pred z) k‖ ^ 2) := by
                    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                      (hsk.mul_left (C_S ^ 2)), tsum_mul_left]
              _ ≤ _ := ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (hB0_lip (X_pred z)) (sq_nonneg _))
          have hint_d : Integrable (fun z : ℝ≥0 × Ω ↦
              C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))
              ((timeMeasureT T).prod μ) :=
            ((((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)).integrable_norm_pow
              (by norm_num)).const_mul (2 * (L_B : ℝ) ^ 2)).add
              (integrable_const (2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))).const_mul (C_S ^ 2)
          refine (lintegral_mono_ae ((ae_restrict_mem
            (measurableSet_Ioc.prod MeasurableSet.univ)).mono hdom_z)).trans_lt ?_
          refine (lintegral_mono_set (Set.subset_univ _)).trans_lt ?_
          rw [Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ ↦ by positivity)]
          exact ENNReal.ofReal_lt_top
        exact (summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) hdom_enn.ne).congr
          fun p ↦ (hsItoTerm_norm_sq hW e T t' _ p).symm
      exact (summable_orthogonal_norm_sq (hsItoTerm_pairwise_orthogonal hW e T t' _) hsum_sq).1
    exact hcl.mem_of_tendsto hsum_t.hasSum
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun p _ ↦ hterm_mem p)
  -- **Mean-square continuity:** dominated convergence on `(0, T] × Ω`!
  -- Helper: each `convModePred` vanishes strictly after `u`, so `itoProcessCLM ... u = ... T`!
  have hterm_to_T : ∀ (u : ℝ≥0) (huT : u ≤ T) (p : ℕ × ℕ),
      hsItoTerm hW e T u (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred) p =
      hsItoTerm hW e T T (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred) p := by
    intro u huT p
    dsimp [hsItoTerm]
    congr 1
    have hvan : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), u < z.1 →
        convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred p.1 p.2 z = 0 := by
      filter_upwards [convModePred_ae S hG e B hB0_sum hB_sum hB_lip
        T u huT X_pred p.1 p.2] with z hz hgt
      rw [hz]; dsimp [convModeRaw]; rw [ite_eq_right (not_le_of_gt hgt)]
    have h1 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_eq_itoProcessCLM_of_vanishes_after
      (hW.brownian p.1) T u huT (hW.measurable p.1) _ hvan
    have h2 := itoProcessCLM_terminal_eq (hW.brownian p.1) T (hW.measurable p.1)
      (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred p.1 p.2)
    rw [← h1, ← h2]
  have hsum_T : ∀ (u : ℝ≥0) (huT : u ≤ T),
      Summable (hsItoTerm hW e T T
        (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred)) := fun u huT ↦ by
    have hsum_sq : Summable fun p : ℕ × ℕ ↦ ‖hsItoTerm hW e T T
        (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred) p‖ ^ 2 := by
      have hfin : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T T
          (hW.measurable p.1) (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT
            X_pred p.1 p.2)‖ ^ 2)) < ⊤ := by
        have hle_p : ∀ p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T T
            (hW.measurable p.1) (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT
              X_pred p.1 p.2)‖ ^ 2) ≤
            ∫⁻ z, ENNReal.ofReal (convModeRaw S e B T u X_pred p.1 p.2 z ^ 2)
              ∂((timeMeasureT T).prod μ) := fun p ↦ by
          rw [itoProcessCLM_norm_sq (hW.brownian p.1) le_rfl (hW.measurable p.1)]
          have hm := convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
            T u huT X_pred p.1 p.2
          have hband_T := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
          have h1 : ∫ z in (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)),
              (convModePred S hG e B hB0_sum hB_sum hB_lip T u huT X_pred p.1 p.2) z ^ 2
                ∂(trimMeasureT (μ := μ) T ℱ) =
              ∫ z, convModeRaw S e B T u X_pred p.1 p.2 z ^ 2 ∂((timeMeasureT T).prod μ) := by
            rw [integral_congr_ae (ae_restrict_of_ae ((convModePred_ae S hG e B hB0_sum hB_sum
              hB_lip T u huT X_pred p.1 p.2).mono fun z hz ↦ by rw [hz])),
              setIntegral_eq_integral_of_ae_compl_eq_zero (by
                have hpos : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ∈ Set.Ioc (0 : ℝ≥0) T := by
                  have hset_eq : {z : ℝ≥0 × Ω | ¬z.1 ∈ Set.Ioc (0 : ℝ≥0) T} =
                      (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω))ᶜ := by ext ⟨a, b⟩; simp
                  rw [ae_iff, hset_eq]
                  dsimp only [trimMeasureT]
                  rw [trim_measurableSet_eq ℱ.predictable_le_prod hband_T.compl]
                  change ((timeMeasureT T).prod μ) (Set.Ioc (0 : ℝ≥0) T ×ˢ Set.univ)ᶜ = 0
                  rw [show (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω))ᶜ =
                      (Set.Ioc (0 : ℝ≥0) T)ᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
                    Measure.prod_prod, timeMeasureT,
                    Measure.restrict_apply measurableSet_Ioc.compl,
                    Set.compl_inter_self, measure_empty, zero_mul]
                filter_upwards [hpos] with z hz hn
                exact absurd ⟨hz, Set.mem_univ _⟩ hn),
]
            dsimp only [trimMeasureT]
            exact (integral_trim ℱ.predictable_le_prod (hm.1.pow 2)).symm
          rw [h1]
          exact (ofReal_integral_eq_lintegral_ofReal
            ((memLp_of_memLp_trim ℱ.predictable_le_prod hm.2).integrable_norm_pow (by norm_num)
              |>.congr (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]))
            (ae_of_all _ fun _ ↦ sq_nonneg _)).le
        have ham : ∀ p : ℕ × ℕ, AEMeasurable (fun z : ℝ≥0 × Ω ↦
            ENNReal.ofReal (convModeRaw S e B T u X_pred p.1 p.2 z ^ 2))
            ((timeMeasureT T).prod μ) := fun p ↦
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            (((convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip T u huT X_pred p.1 p.2).1
              |>.pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable).aemeasurable
        refine (ENNReal.tsum_le_tsum hle_p).trans_lt ?_
        rw [← lintegral_tsum ham]
        have hdom_z : ∀ z : ℝ≥0 × Ω, ∑' p : ℕ × ℕ,
            ENNReal.ofReal (convModeRaw S e B T u X_pred p.1 p.2 z ^ 2) ≤
            ENNReal.ofReal (C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 +
              2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2)) := fun z ↦ by
          rw [ENNReal.tsum_prod']
          by_cases hzu : z.1 ≤ u
          · have hτ0 : 0 ≤ (u : ℝ) - (z.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hzu)
            have hτT : (u : ℝ) - (z.1 : ℝ) ≤ (T : ℝ) :=
              (sub_le_self _ z.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr huT)
            have hOp : ‖S.op ((u : ℝ) - (z.1 : ℝ))‖ ≤ C_S :=
              (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                  (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
            have hk_le : ∀ k : ℕ, ∑' j : ℕ,
                ENNReal.ofReal (convModeRaw S e B T u X_pred k j z ^ 2) ≤
                ENNReal.ofReal (C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2) := fun k ↦ by
              set v := S.op ((u : ℝ) - (z.1 : ℝ)) (B (X_pred z) k)
              have hs : Summable fun j : ℕ ↦ ⟪e j, v⟫ ^ 2 :=
                ((lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
                  fun j ↦ by simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              have hts : ∑' j : ℕ, ⟪e j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
                have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
                  (e.repr v)
                simpa [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, e.repr.norm_map v]
                  using h1.symm
              have heq_j : ∀ j : ℕ, convModeRaw S e B T u X_pred k j z = ⟪e j, v⟫ := fun j ↦ by
                dsimp [convModeRaw, v]; rw [ite_eq_left hzu, max_eq_left hτ0]
              simp_rw [heq_j]
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts]
              refine ENNReal.ofReal_le_ofReal ?_
              have hn : ‖v‖ ≤ C_S * ‖B (X_pred z) k‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
              nlinarith [norm_nonneg v, norm_nonneg (B (X_pred z) k)]
            have hsk : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
              Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
                have ht : ‖B (X_pred z) k‖ ≤ ‖B (X_pred z) k - B 0 k‖ + ‖B 0 k‖ := by
                  have := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
                nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                  norm_nonneg (B 0 k)])
                (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
            calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2) :=
                    ENNReal.tsum_le_tsum hk_le
              _ = ENNReal.ofReal (C_S ^ 2 * ∑' k : ℕ, ‖B (X_pred z) k‖ ^ 2) := by
                    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                      (hsk.mul_left (C_S ^ 2)), tsum_mul_left]
              _ ≤ _ := ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (hB0_lip (X_pred z)) (sq_nonneg _))
          · simp [convModeRaw, hzu]
        have hint_d : Integrable (fun z : ℝ≥0 × Ω ↦
            C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))
            ((timeMeasureT T).prod μ) :=
          ((((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)).integrable_norm_pow
            (by norm_num)).const_mul (2 * (L_B : ℝ) ^ 2)).add
            (integrable_const (2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))).const_mul (C_S ^ 2)
        refine (lintegral_mono hdom_z).trans_lt ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ ↦ by positivity)]
        exact ENNReal.ofReal_lt_top
      exact (summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) hfin.ne).congr
        fun p ↦ (hsItoTerm_norm_sq hW e T T _ p).symm
    exact (summable_orthogonal_norm_sq (hsItoTerm_pairwise_orthogonal hW e T T _) hsum_sq).1
  -- **Mean-square continuity:** common horizon `T` + Parseval + dominated convergence!
  have hcont : Continuous W_proc := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    set t₀' := Real.toNNReal t₀.1
    have ht₀T : t₀' ≤ T := Real.toNNReal_le_iff_le_coe.mpr t₀.2.2
    let f_mode (t : Set.Icc (0 : ℝ) (T : ℝ)) (k : ℕ) (z : ℝ≥0 × Ω) : H :=
      if z.1 ≤ Real.toNNReal t.1 then S.op (max (t.1 - (z.1 : ℝ)) 0) (B (X_pred z) k) else 0
    have hdiff_eq : ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ‖W_proc t - W_proc t₀‖ ^ 2 =
          ∫ z, ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 ∂((timeMeasureT T).prod μ) := fun t ↦ by
      set t' := Real.toNNReal t.1
      have htT : t' ≤ T := Real.toNNReal_le_iff_le_coe.mpr t.2.2
      have hWt : W_proc t = hsItoIntegral hW e T T
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t' htT X_pred) :=
        tsum_congr (hterm_to_T t' htT)
      have hWt0 : W_proc t₀ = hsItoIntegral hW e T T
          (convModePred S hG e B hB0_sum hB_sum hB_lip T t₀' ht₀T X_pred) :=
        tsum_congr (hterm_to_T t₀' ht₀T)
      set Φ := convModePred S hG e B hB0_sum hB_sum hB_lip T t' htT X_pred
      set Ψ := convModePred S hG e B hB0_sum hB_sum hB_lip T t₀' ht₀T X_pred
      have hraw_eq : ∀ p : ℕ × ℕ, ∀ z : ℝ≥0 × Ω,
          convModeRaw S e B T t' X_pred p.1 p.2 z -
          convModeRaw S e B T t₀' X_pred p.1 p.2 z = ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ :=
        fun p z ↦ by
          dsimp [convModeRaw, f_mode]
          rw [Real.coe_toNNReal t.1 t.2.1, Real.coe_toNNReal t₀.1 t₀.2.1]
          split_ifs <;> simp [inner_sub_right]
      have hlint_p : ∀ p : ℕ × ℕ,
          ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T T (hW.measurable p.1)
            (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) =
          ∫⁻ z, ENNReal.ofReal (⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2)
            ∂((timeMeasureT T).prod μ) := fun p ↦ by
        rw [itoProcessCLM_norm_sq (hW.brownian p.1) le_rfl (hW.measurable p.1)]
        have hm1 := convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
          T t' htT X_pred p.1 p.2
        have hm2 := convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
          T t₀' ht₀T X_pred p.1 p.2
        have hband_T := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
        have h1 : ∫ z in (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)), (Φ p.1 p.2 - Ψ p.1 p.2) z ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) =
            ∫ z, ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2 ∂((timeMeasureT T).prod μ) := by
          rw [integral_congr_ae (ae_restrict_of_ae (by
              filter_upwards [Lp.coeFn_sub (Φ p.1 p.2) (Ψ p.1 p.2),
                convModePred_ae S hG e B hB0_sum hB_sum hB_lip T t' htT X_pred p.1 p.2,
                convModePred_ae S hG e B hB0_sum hB_sum hB_lip T t₀' ht₀T X_pred p.1 p.2]
                with z hsub ha hb
              rw [hsub, Pi.sub_apply, ha, hb, hraw_eq p z])),
            setIntegral_eq_integral_of_ae_compl_eq_zero (by
              have hpos : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ∈ Set.Ioc (0 : ℝ≥0) T := by
                have hset_eq : {z : ℝ≥0 × Ω | ¬z.1 ∈ Set.Ioc (0 : ℝ≥0) T} =
                    (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω))ᶜ := by ext ⟨a, b⟩; simp
                rw [ae_iff, hset_eq]
                dsimp only [trimMeasureT]
                rw [trim_measurableSet_eq ℱ.predictable_le_prod hband_T.compl]
                rw [show (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω))ᶜ =
                    (Set.Ioc (0 : ℝ≥0) T)ᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
                  Measure.prod_prod, timeMeasureT,
                  Measure.restrict_apply measurableSet_Ioc.compl,
                  Set.compl_inter_self, measure_empty, zero_mul]
              filter_upwards [hpos] with z hz hn
              exact absurd ⟨hz, Set.mem_univ _⟩ hn)]
          have hfun_eq : (fun z ↦ ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2) =
              fun z ↦ (convModeRaw S e B T t' X_pred p.1 p.2 z -
                convModeRaw S e B T t₀' X_pred p.1 p.2 z) ^ 2 :=
            funext fun z ↦ by rw [hraw_eq p z]
          have hsm : StronglyMeasurable[ℱ.predictable]
              (fun z ↦ ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2) :=
            hfun_eq ▸ ((hm1.1.sub hm2.1).pow 2)
          dsimp only [trimMeasureT]
          exact (integral_trim ℱ.predictable_le_prod hsm).symm
        rw [h1]
        have hint : Integrable (fun z ↦ ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2)
            ((timeMeasureT T).prod μ) :=
          ((memLp_of_memLp_trim ℱ.predictable_le_prod (hm1.2.sub hm2.2)).integrable_norm_pow
            (by norm_num)).congr (ae_of_all _ fun z ↦ by
              dsimp only; rw [Pi.sub_apply, hraw_eq p z, Real.norm_eq_abs, sq_abs])
        exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
      have ham_p : ∀ p : ℕ × ℕ, AEMeasurable (fun z : ℝ≥0 × Ω ↦
          ENNReal.ofReal (⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2))
          ((timeMeasureT T).prod μ) := fun p ↦ by
        have hm1 := (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
          T t' htT X_pred p.1 p.2).1
        have hm2 := (convModeRaw_sm_and_memLp S hG e B hB0_sum hB_sum hB_lip
          T t₀' ht₀T X_pred p.1 p.2).1
        have hfun_eq : (fun z ↦ ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2) =
            fun z ↦ (convModeRaw S e B T t' X_pred p.1 p.2 z -
              convModeRaw S e B T t₀' X_pred p.1 p.2 z) ^ 2 :=
          funext fun z ↦ by rw [hraw_eq p z]
        have hsm : StronglyMeasurable (fun z ↦ ⟪e p.2, f_mode t p.1 z - f_mode t₀ p.1 z⟫ ^ 2) :=
          hfun_eq ▸ (((hm1.sub hm2).pow 2).mono ℱ.predictable_le_prod)
        exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          hsm.aestronglyMeasurable).aemeasurable
      have htsum_enn : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖itoProcessCLM (hW.brownian p.1) T T
          (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2)) =
          ∫⁻ z, ENNReal.ofReal (∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
            ∂((timeMeasureT T).prod μ) := by
        simp_rw [hlint_p]; rw [← lintegral_tsum ham_p]
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.tsum_prod']
        have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)) (k : ℕ),
            ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u k ↦ by
          dsimp [f_mode]; split_ifs with hzu
          · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
              have := NNReal.coe_le_coe.mpr hzu; rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
            have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
            rw [max_eq_left hτ0]
            have hOp : ‖S.op (u.1 - (z.1 : ℝ))‖ ≤ C_S :=
              (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                  (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
          · rw [norm_zero]; positivity
        have hsk_B : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
            have ht : ‖B (X_pred z) k‖ ≤ ‖B (X_pred z) k - B 0 k‖ + ‖B 0 k‖ := by
              have := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
            nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
              norm_nonneg (B 0 k)])
            (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
        have hsk_d : Summable fun k : ℕ ↦ ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
            have := norm_sub_le (f_mode t k z) (f_mode t₀ k z)
            nlinarith [hbd_k t k, hbd_k t₀ k, norm_nonneg (f_mode t k z - f_mode t₀ k z),
              norm_nonneg (f_mode t k z), norm_nonneg (f_mode t₀ k z)])
            (hsk_B.mul_left (4 * C_S ^ 2))
        have hp_k : ∀ k : ℕ, ∑' j : ℕ,
            ENNReal.ofReal (⟪e j, f_mode t k z - f_mode t₀ k z⟫ ^ 2) =
            ENNReal.ofReal (‖f_mode t k z - f_mode t₀ k z‖ ^ 2) := fun k ↦ by
          set v := f_mode t k z - f_mode t₀ k z
          have hs : Summable fun j : ℕ ↦ ⟪e j, v⟫ ^ 2 :=
            ((lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
              fun j ↦ by simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
          have hts : ∑' j : ℕ, ⟪e j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
            have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr v)
            simpa [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, e.repr.norm_map v] using h1.symm
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts]
        simp_rw [hp_k]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsk_d).symm
      have hdom_bd : ∀ z : ℝ≥0 × Ω, ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 ≤
          4 * C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2) :=
        fun z ↦ by
          have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)) (k : ℕ),
              ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u k ↦ by
            dsimp [f_mode]; split_ifs with hzu
            · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
                have := NNReal.coe_le_coe.mpr hzu;
                rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
              have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
              rw [max_eq_left hτ0]
              have hOp : ‖S.op (u.1 - (z.1 : ℝ))‖ ≤ C_S :=
                (hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                    (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
            · rw [norm_zero]; positivity
          have hsk_B : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
              have ht : ‖B (X_pred z) k‖ ≤ ‖B (X_pred z) k - B 0 k‖ + ‖B 0 k‖ := by
                have := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k); rwa [sub_add_cancel] at this
              nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                norm_nonneg (B 0 k)])
              (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
          have hpw_k : ∀ k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 ≤
              4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 := fun k ↦ by
            have := norm_sub_le (f_mode t k z) (f_mode t₀ k z)
            nlinarith [hbd_k t k, hbd_k t₀ k, norm_nonneg (f_mode t k z - f_mode t₀ k z),
              norm_nonneg (f_mode t k z), norm_nonneg (f_mode t₀ k z)]
          have hsk_d := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
            (hsk_B.mul_left (4 * C_S ^ 2))
          calc _ ≤ ∑' k : ℕ, 4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 :=
                  hsk_d.tsum_le_tsum hpw_k (hsk_B.mul_left (4 * C_S ^ 2))
            _ = 4 * C_S ^ 2 * ∑' k : ℕ, ‖B (X_pred z) k‖ ^ 2 := tsum_mul_left
            _ ≤ _ := mul_le_mul_of_nonneg_left (hB0_lip (X_pred z)) (by positivity)
      have hdom_int : Integrable (fun z : ℝ≥0 × Ω ↦
          4 * C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))
          ((timeMeasureT T).prod μ) :=
        ((((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)).integrable_norm_pow
          (by norm_num)).const_mul (2 * (L_B : ℝ) ^ 2)).add
          (integrable_const (2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))).const_mul (4 * C_S ^ 2)
      have hfin_d : (∫⁻ z, ENNReal.ofReal (∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
          ∂((timeMeasureT T).prod μ)) < ⊤ :=
        (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hdom_bd z)).trans_lt (by
          rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ ↦ by positivity)]
          exact ENNReal.ofReal_lt_top)
      have hsum_d : Summable fun p : ℕ × ℕ ↦
          ‖itoProcessCLM (hW.brownian p.1) T T (hW.measurable p.1)
            (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 :=
        summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) (htsum_enn ▸ hfin_d.ne)
      rw [hWt, hWt0,
        hsItoIntegral_sub_norm_sq hW e T T Φ Ψ (hsum_T t' htT) (hsum_T t₀' ht₀T) hsum_d]
      have hae_m : AEStronglyMeasurable
          (fun z : ℝ≥0 × Ω ↦ ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
          ((timeMeasureT T).prod μ) := by
        have hm_k : ∀ k : ℕ, AEStronglyMeasurable
            (fun z : ℝ≥0 × Ω ↦ ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
            ((timeMeasureT T).prod μ) := fun k ↦ by
          have hBk : Continuous (fun v : H ↦ B v k) :=
            LipschitzWith.continuous (K := L_B) (LipschitzWith.of_dist_le_mul fun x y ↦ by
              rw [dist_eq_norm, dist_eq_norm]
              have hle := ((hB_sum x y).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hB_lip x y)
              nlinarith [norm_nonneg (B x k - B y k),
                mul_nonneg L_B.coe_nonneg (norm_nonneg (x - y))])
          have hm_u : ∀ u : Set.Icc (0 : ℝ) (T : ℝ),
              StronglyMeasurable (f_mode u k) := fun u ↦ by
            have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                S.op (max (u.1 - (z.1 : ℝ)) 0) (B (X_pred z) k)) :=
              (continuous_semigroup_max_uncurry S hG).comp_stronglyMeasurable
                ((stronglyMeasurable_const.sub
                  (NNReal.continuous_coe.comp_stronglyMeasurable
                    measurable_fst.stronglyMeasurable)).prodMk
                  (hBk.comp_stronglyMeasurable
                    ((Lp.stronglyMeasurable X_pred).mono ℱ.predictable_le_prod)))
            have heq : f_mode u k = (Set.Iic (Real.toNNReal u.1) ×ˢ (Set.univ : Set Ω)).indicator
                (fun z ↦ S.op (max (u.1 - (z.1 : ℝ)) 0) (B (X_pred z) k)) := by
              ext z; by_cases hz : z.1 ≤ Real.toNNReal u.1 <;> simp [f_mode, Set.indicator, hz]
            rw [heq]; exact h1.indicator (measurableSet_Iic.prod MeasurableSet.univ)
          exact ((hm_u t).sub (hm_u t₀)).norm.pow 2 |>.aestronglyMeasurable
        exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hm_k k)
          (ae_of_all _ fun z ↦ (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
            have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)),
                ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u ↦ by
              dsimp [f_mode]; split_ifs with hzu
              · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
                  have := NNReal.coe_le_coe.mpr hzu;
                  rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
                have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
                rw [max_eq_left hτ0]
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                      (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le))
                      (norm_nonneg _))
              · rw [norm_zero]; positivity
            have hsub : ‖f_mode t k z - f_mode t₀ k z‖ ≤ 2 * (C_S * ‖B (X_pred z) k‖) :=
              (norm_sub_le _ _).trans (by linarith [hbd_k t, hbd_k t₀])
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hsub 2
            linarith [show (2 * (C_S * ‖B (X_pred z) k‖)) ^ 2 =
              4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 by ring])
            ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
              have ht := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k)
              rw [sub_add_cancel] at ht
              nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                norm_nonneg (B 0 k)])
              (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))).mul_left (4 * C_S ^ 2))
            ).hasSum.tendsto_sum_nat)
      have hint_d : Integrable (fun z : ℝ≥0 × Ω ↦ ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
          ((timeMeasureT T).prod μ) :=
        ⟨hae_m, by
          rw [HasFiniteIntegral]
          simpa only [Real.enorm_eq_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] using hfin_d⟩
      have hof : ENNReal.ofReal (∑' p : ℕ × ℕ, ‖itoProcessCLM (hW.brownian p.1) T T
          (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2) =
          ENNReal.ofReal (∫ z, ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2
            ∂((timeMeasureT T).prod μ)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_d, htsum_enn]
        exact (ofReal_integral_eq_lintegral_ofReal hint_d
          (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)).symm
      exact ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) |>.mp hof
    -- Dominated convergence on `(0, T] × Ω` as `t → t₀`!
    have hdom_int : Integrable (fun z : ℝ≥0 × Ω ↦
        4 * C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))
        ((timeMeasureT T).prod μ) :=
      ((((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp X_pred)).integrable_norm_pow
        (by norm_num)).const_mul (2 * (L_B : ℝ) ^ 2)).add
        (integrable_const (2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))).const_mul (4 * C_S ^ 2)
    have hlim_zero : Tendsto (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
        ∫ z, ∑' k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 ∂((timeMeasureT T).prod μ))
        (𝓝 t₀) (𝓝 0) := by
      have hae_ne : ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), z.1 ≠ t₀' := by
        rw [ae_iff]
        have heq : { z : ℝ≥0 × Ω | ¬ z.1 ≠ t₀' } = {t₀'} ×ˢ (Set.univ : Set Ω) := by
          ext ⟨a, b⟩; simp
        rw [heq, Measure.prod_prod]
        have hsing : timeMeasureT T {t₀'} = 0 := by
          refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
          have hemb := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
          change Measure.comap ((↑) : ℝ≥0 → ℝ) volume {t₀'} = 0
          rw [Measure.comap_apply _ hemb.injective (fun s hs ↦ hemb.measurableSet_image.mpr hs)
            volume (measurableSet_singleton t₀'), Set.image_singleton, Real.volume_singleton]
        rw [hsing, zero_mul]
      have hB_k : ∀ k : ℕ, Continuous (fun v : H ↦ B v k) := fun k ↦
        LipschitzWith.continuous (K := L_B) (LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm]
          have hle := ((hB_sum x y).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hB_lip x y)
          nlinarith [norm_nonneg (B x k - B y k),
            mul_nonneg L_B.coe_nonneg (norm_nonneg (x - y))])
      have hdct := tendsto_integral_filter_of_dominated_convergence
        (fun z : ℝ≥0 × Ω ↦
          4 * C_S ^ 2 * (2 * (L_B : ℝ) ^ 2 * ‖X_pred z‖ ^ 2 + 2 * ∑' k : ℕ, ‖B 0 k‖ ^ 2))
        (Filter.Eventually.of_forall fun t ↦ by
          have hm_k : ∀ k : ℕ, AEStronglyMeasurable
              (fun z : ℝ≥0 × Ω ↦ ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
              ((timeMeasureT T).prod μ) := fun k ↦ by
            have hm_u : ∀ u : Set.Icc (0 : ℝ) (T : ℝ), StronglyMeasurable (f_mode u k) := fun u ↦ by
              have h1 : StronglyMeasurable
                  (fun z : ℝ≥0 × Ω ↦ S.op (max (u.1 - (z.1 : ℝ)) 0) (B (X_pred z) k)) :=
                (continuous_semigroup_max_uncurry S hG).comp_stronglyMeasurable
                  ((stronglyMeasurable_const.sub
                    (NNReal.continuous_coe.comp_stronglyMeasurable
                      measurable_fst.stronglyMeasurable)).prodMk
                    ((hB_k k).comp_stronglyMeasurable
                      ((Lp.stronglyMeasurable X_pred).mono ℱ.predictable_le_prod)))
              have heq : f_mode u k = (Set.Iic (Real.toNNReal u.1) ×ˢ (Set.univ : Set Ω)).indicator
                  (fun z ↦ S.op (max (u.1 - (z.1 : ℝ)) 0) (B (X_pred z) k)) := by
                ext z; by_cases hz : z.1 ≤ Real.toNNReal u.1 <;> simp [f_mode, Set.indicator, hz]
              rw [heq]; exact h1.indicator (measurableSet_Iic.prod MeasurableSet.univ)
            exact ((hm_u t).sub (hm_u t₀)).norm.pow 2 |>.aestronglyMeasurable
          exact aestronglyMeasurable_of_tendsto_ae atTop
            (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hm_k k)
            (ae_of_all _ fun z ↦ (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
              have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)),
                  ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u ↦ by
                dsimp [f_mode]; split_ifs with hzu
                · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
                    have := NNReal.coe_le_coe.mpr hzu;
                    rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
                  have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
                  rw [max_eq_left hτ0]
                  exact (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                        (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le))
                      (norm_nonneg _))
                · rw [norm_zero]; positivity
              have hsub : ‖f_mode t k z - f_mode t₀ k z‖ ≤ 2 * (C_S * ‖B (X_pred z) k‖) :=
                (norm_sub_le _ _).trans (by linarith [hbd_k t, hbd_k t₀])
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hsub 2
              linarith [show (2 * (C_S * ‖B (X_pred z) k‖)) ^ 2 =
                4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 by ring])
              ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
                have ht := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k)
                rw [sub_add_cancel] at ht
                nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                  norm_nonneg (B 0 k)])
                (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))).mul_left (4 * C_S ^ 2))
              ).hasSum.tendsto_sum_nat))
        (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
          have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)) (k : ℕ),
              ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u k ↦ by
            dsimp [f_mode]; split_ifs with hzu
            · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
                have := NNReal.coe_le_coe.mpr hzu;
                rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
              have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
              rw [max_eq_left hτ0]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                    (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)) (norm_nonneg _))
            · rw [norm_zero]; positivity
          have hsk_B : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
              have ht := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k)
              rw [sub_add_cancel] at ht
              nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                norm_nonneg (B 0 k)])
              (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
          have hpw_k : ∀ k : ℕ, ‖f_mode t k z - f_mode t₀ k z‖ ^ 2 ≤
              4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 := fun k ↦ by
            have := norm_sub_le (f_mode t k z) (f_mode t₀ k z)
            nlinarith [hbd_k t k, hbd_k t₀ k, norm_nonneg (f_mode t k z - f_mode t₀ k z),
              norm_nonneg (f_mode t k z), norm_nonneg (f_mode t₀ k z)]
          have hsk_d := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw_k
            (hsk_B.mul_left (4 * C_S ^ 2))
          calc _ ≤ ∑' k : ℕ, 4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 :=
                  hsk_d.tsum_le_tsum hpw_k (hsk_B.mul_left (4 * C_S ^ 2))
            _ = 4 * C_S ^ 2 * ∑' k : ℕ, ‖B (X_pred z) k‖ ^ 2 := tsum_mul_left
            _ ≤ _ := mul_le_mul_of_nonneg_left (hB0_lip (X_pred z)) (by positivity))
        hdom_int
        (hae_ne.mono fun z hz_ne ↦ by
          have hsk_B : Summable fun k : ℕ ↦ ‖B (X_pred z) k‖ ^ 2 :=
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
              have ht := norm_add_le (B (X_pred z) k - B 0 k) (B 0 k)
              rw [sub_add_cancel] at ht
              nlinarith [sq_nonneg (‖B (X_pred z) k - B 0 k‖ - ‖B 0 k‖),
                norm_nonneg (B (X_pred z) k), norm_nonneg (B (X_pred z) k - B 0 k),
                norm_nonneg (B 0 k)])
              (((hB_sum _ 0).mul_left 2).add (hB0_sum.mul_left 2))
          have hlim_k : ∀ k : ℕ, Tendsto
              (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦ ‖f_mode t k z - f_mode t₀ k z‖ ^ 2)
              (𝓝 t₀) (𝓝 0) := fun k ↦ by
            have hlt_or : z.1 < t₀' ∨ t₀' < z.1 := lt_or_gt_of_ne hz_ne
            rcases hlt_or with hlt | hgt
            · have hev : ∀ᶠ t : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 t₀, z.1 ≤ Real.toNNReal t.1 :=
                (((continuous_real_toNNReal.comp continuous_subtype_val).tendsto t₀).eventually
                  (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
              have ht_lim : Tendsto (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
                  S.op (max (t.1 - (z.1 : ℝ)) 0) (B (X_pred z) k)) (𝓝 t₀)
                  (𝓝 (S.op (max (t₀.1 - (z.1 : ℝ)) 0) (B (X_pred z) k))) :=
                ((continuous_semigroup_max_uncurry S hG).comp
                  ((continuous_subtype_val.sub continuous_const).prodMk continuous_const)
                  ).continuousAt.tendsto
              have hsub := ((ht_lim.sub_const
                (S.op (max (t₀.1 - (z.1 : ℝ)) 0) (B (X_pred z) k))).norm.pow 2)
              simp only [sub_self, norm_zero, zero_pow two_ne_zero] at hsub
              exact hsub.congr' (hev.mono fun t ht ↦ by
                dsimp only [f_mode]; rw [ite_eq_left ht, ite_eq_left hlt.le])
            · have hev : ∀ᶠ t : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 t₀, ¬ z.1 ≤ Real.toNNReal t.1 :=
                (((continuous_real_toNNReal.comp continuous_subtype_val).tendsto t₀).eventually
                  (Iio_mem_nhds hgt)).mono fun _ h ↦ not_le_of_gt h
              exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by
                dsimp only [f_mode]; rw [ite_eq_right ht, ite_eq_right (not_le_of_gt hgt),
                  sub_self, norm_zero, zero_pow two_ne_zero])
          refine tendsto_tsum_of_dominated_convergence (hsk_B.mul_left (4 * C_S ^ 2)) hlim_k
            (Filter.Eventually.of_forall fun t k ↦ ?_) |> fun h ↦ by simpa using h
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hbd_k : ∀ (u : Set.Icc (0 : ℝ) (T : ℝ)),
              ‖f_mode u k z‖ ≤ C_S * ‖B (X_pred z) k‖ := fun u ↦ by
            dsimp [f_mode]; split_ifs with hzu
            · have hτ0 : 0 ≤ u.1 - (z.1 : ℝ) := by
                have := NNReal.coe_le_coe.mpr hzu;
                rw [Real.coe_toNNReal u.1 u.2.1] at this; linarith
              have hτT : u.1 - (z.1 : ℝ) ≤ (T : ℝ) := (sub_le_self _ z.1.coe_nonneg).trans u.2.2
              rw [max_eq_left hτ0]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                    (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le)) (norm_nonneg _))
            · rw [norm_zero]; positivity
          have hsub : ‖f_mode t k z - f_mode t₀ k z‖ ≤ 2 * (C_S * ‖B (X_pred z) k‖) :=
            (norm_sub_le _ _).trans (by linarith [hbd_k t, hbd_k t₀])
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hsub 2
          linarith [show (2 * (C_S * ‖B (X_pred z) k‖)) ^ 2 =
            4 * C_S ^ 2 * ‖B (X_pred z) k‖ ^ 2 by ring])
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, tsum_zero, integral_zero] using hdct
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hlim_zero)
      (fun _ ↦ norm_nonneg _)
      (fun t ↦ (Real.le_sqrt (norm_nonneg _) (integral_nonneg fun _ ↦
        tsum_nonneg fun _ ↦ sq_nonneg _)).mpr (hdiff_eq t).le)
  exact ⟨hcont, hadapt⟩

omit ℱ [IsProbabilityMeasure μ] [CompleteSpace H] in
private lemma continuous_semigroup_compLpL_single {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (v : Lp H 2 μ) :
    Continuous (fun τ : ℝ ↦ (S.op (max τ 0)).compLpL 2 μ v) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set B := M * Real.exp (max a 0 * (max τ₀ 0 + 1))
  have hsq : Tendsto (fun τ : ℝ ↦
      ∫ ω, ‖S.op (max τ 0) (v ω) - S.op (max τ₀ 0) (v ω)‖ ^ 2 ∂μ) (𝓝 τ₀) (𝓝 0) := by
    have hdom : Integrable (fun ω ↦ 4 * B ^ 2 * ‖v ω‖ ^ 2) μ :=
      (Lp.memLp v).integrable_norm_pow (by norm_num) |>.const_mul (4 * B ^ 2)
    have hev : ∀ᶠ τ : ℝ in 𝓝 τ₀, max τ 0 ≤ max τ₀ 0 + 1 :=
      ((continuous_id.max continuous_const).tendsto τ₀).eventually
        (Iio_mem_nhds (lt_add_one (max τ₀ 0))) |>.mono fun _ h ↦ h.le
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ 4 * B ^ 2 * ‖v ω‖ ^ 2)
      (Filter.Eventually.of_forall fun τ ↦
        (((S.op (max τ 0)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).sub
          ((S.op (max τ₀ 0)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
          ).norm.pow 2)
      (hev.mono fun τ hτ ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hOp1 : ‖S.op (max τ 0)‖ ≤ B := (hG.2 _ (le_max_right τ 0)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right (le_max_left a 0) (le_max_right τ 0)).trans
              (mul_le_mul_of_nonneg_left hτ (le_max_right a 0)))) hG.1.le)
        have hOp0 : ‖S.op (max τ₀ 0)‖ ≤ B := (hG.2 _ (le_max_right τ₀ 0)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right (le_max_left a 0) (le_max_right τ₀ 0)).trans
              (mul_le_mul_of_nonneg_left (by linarith) (le_max_right a 0)))) hG.1.le)
        have h1 := (ContinuousLinearMap.le_opNorm _ (v ω)).trans
          (mul_le_mul_of_nonneg_right hOp1 (norm_nonneg _))
        have h0 := (ContinuousLinearMap.le_opNorm _ (v ω)).trans
          (mul_le_mul_of_nonneg_right hOp0 (norm_nonneg _))
        have ht := norm_sub_le (S.op (max τ 0) (v ω)) (S.op (max τ₀ 0) (v ω))
        nlinarith [norm_nonneg (S.op (max τ 0) (v ω) - S.op (max τ₀ 0) (v ω)),
          norm_nonneg (S.op (max τ 0) (v ω)), norm_nonneg (S.op (max τ₀ 0) (v ω))])
      hdom
      (ae_of_all _ fun ω ↦ by
        have hl : Tendsto (fun τ : ℝ ↦ S.op (max τ 0) (v ω)) (𝓝 τ₀)
            (𝓝 (S.op (max τ₀ 0) (v ω))) :=
          ((continuous_semigroup_max_uncurry S hG).comp
            (continuous_id.prodMk continuous_const)).continuousAt.tendsto
        simpa using ((hl.sub_const _).norm.pow 2))
    have h0 : ∫ ω, ‖S.op (max τ₀ 0) (v ω) - S.op (max τ₀ 0) (v ω)‖ ^ 2 ∂μ = 0 := by simp
    rwa [h0] at hdct
  have hnorm_eq : ∀ τ : ℝ, ‖(S.op (max τ 0)).compLpL 2 μ v -
      (S.op (max τ₀ 0)).compLpL 2 μ v‖ ^ 2 =
      ∫ ω, ‖S.op (max τ 0) (v ω) - S.op (max τ₀ 0) (v ω)‖ ^ 2 ∂μ := fun τ ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((S.op (max τ 0)).compLpL 2 μ v)
        ((S.op (max τ₀ 0)).compLpL 2 μ v),
      ContinuousLinearMap.coeFn_compLpL (S.op (max τ 0)) v,
      ContinuousLinearMap.coeFn_compLpL (S.op (max τ₀ 0)) v] with ω hsub h1 h0
    rw [hsub, Pi.sub_apply, h1, h0, real_inner_self_eq_norm_sq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    (fun _ ↦ norm_nonneg _)
    (fun τ ↦ (Real.le_sqrt (norm_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mpr
      (hnorm_eq τ).le)

omit ℱ [IsProbabilityMeasure μ] [CompleteSpace H] in
private lemma continuous_semigroup_compLpL_uncurry {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) :
    Continuous (fun p : ℝ × Lp H 2 μ ↦ (S.op (max p.1 0)).compLpL 2 μ p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨τ₀, v₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  set B := M * Real.exp (max a 0 * (max τ₀ 0 + 1)) + 1
  have hB_pos : 0 < B := by have := hG.1; positivity
  obtain ⟨δ₁, hδ₁, hτ_bd⟩ := Metric.continuousAt_iff.mp
    (continuous_semigroup_compLpL_single S hG v₀).continuousAt
    (ε / 2) (by positivity)
  set δ := min (min δ₁ 1) (ε / (2 * B))
  refine ⟨δ, by positivity, fun ⟨τ, v⟩ hd ↦ ?_⟩
  have hτd : dist τ τ₀ < δ := (le_max_left _ _).trans_lt hd
  have hvd : ‖v - v₀‖ < δ := by rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt hd
  have hτle : max τ 0 ≤ max τ₀ 0 + 1 := by
    have h1 : |τ - τ₀| < 1 := by
      simpa [Real.dist_eq] using hτd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact max_le (by linarith [(abs_lt.mp h1).2, le_max_left τ₀ 0])
      (by linarith [le_max_right τ₀ 0])
  have hOp : ‖S.op (max τ 0)‖ ≤ B := by
    have := (hG.2 _ (le_max_right τ 0)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_max_left a 0) (le_max_right τ 0)).trans
        (mul_le_mul_of_nonneg_left hτle (le_max_right a 0)))) hG.1.le)
    dsimp [B]; linarith
  have h1 : ‖(S.op (max τ 0)).compLpL 2 μ (v - v₀)‖ < ε / 2 := by
    calc _ ≤ ‖(S.op (max τ 0)).compLpL 2 μ‖ * ‖v - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S.op (max τ 0)‖ * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
      _ ≤ B * ‖v - v₀‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left (hvd.trans_le (min_le_right _ _)) hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  have h2 : ‖(S.op (max τ 0)).compLpL 2 μ v₀ - (S.op (max τ₀ 0)).compLpL 2 μ v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hτ_bd (hτd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  rw [dist_eq_norm]
  calc _ = ‖(S.op (max τ 0)).compLpL 2 μ (v - v₀) +
          ((S.op (max τ 0)).compLpL 2 μ v₀ - (S.op (max τ₀ 0)).compLpL 2 μ v₀)‖ := by
          rw [map_sub]; abel_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

omit ℱ [IsProbabilityMeasure μ] [CompleteSpace H] in
private lemma continuousOn_semigroup_compLpL_comp {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    {g : ℝ → Lp H 2 μ} {s : Set ℝ} (hg : ContinuousOn g s) (u : ℝ) :
    ContinuousOn (fun r : ℝ ↦ (S.op (max (u - r) 0)).compLpL 2 μ (g r)) s :=
  fun r hr ↦ by
    have h1 : ContinuousWithinAt (fun x : ℝ ↦ (u - x, g x)) s r :=
      (continuous_const.sub continuous_id).continuousWithinAt.prodMk (hg r hr)
    have h2 : ContinuousAt (fun p : ℝ × Lp H 2 μ ↦ (S.op (max p.1 0)).compLpL 2 μ p.2)
        (u - r, g r) :=
      (continuous_semigroup_compLpL_uncurry (μ := μ) S hG).continuousAt
    exact h2.comp_continuousWithinAt (f := fun x : ℝ ↦ (u - x, g x)) h1

omit ℱ [IsProbabilityMeasure μ] [CompleteSpace H] in
/-- Continuity of the deterministic semigroup convolution on `C([0, T], L²(μ; H))`. -/
private lemma detConv_continuous_aux {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (x₀ : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) :
    Continuous (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
      (S.op t.1).compLpL 2 μ x₀ +
        ∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
          else 0) := by
  let dConv : Set.Icc (0 : ℝ) (T : ℝ) → Lp H 2 μ := fun t ↦
    (S.op t.1).compLpL 2 μ x₀ +
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0
  set C_S := M * Real.exp (max a 0 * (T : ℝ))
  have hCS_nn : 0 ≤ C_S := mul_nonneg hG.1.le (Real.exp_pos _).le
  have hS_sc_lp := continuous_semigroup_compLpL_single (μ := μ) S hG
  have hS_joint := continuous_semigroup_compLpL_uncurry (μ := μ) S hG
  let gF : ℝ → Lp H 2 μ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0
  have hgF_cont : ContinuousOn gF (Set.Icc 0 (T : ℝ)) := hF_cont X
  have hcont_d : Continuous dConv := by
    refine Continuous.add ?_ ?_
    · exact ((hS_sc_lp x₀).comp continuous_subtype_val).congr fun t ↦ by
        change (S.op (max t.1 0)).compLpL 2 μ x₀ = (S.op t.1).compLpL 2 μ x₀
        rw [max_eq_left t.2.1]
    · obtain ⟨M_F, hMF_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hgF_cont
      refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have heq_I : ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          (∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
            else 0) =
          ∫ s in Set.Icc (0 : ℝ) (T : ℝ),
            if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0 := fun t ↦ by
        rw [intervalIntegral.integral_of_le t.2.1, ← integral_Icc_eq_integral_Ioc,
          show Set.Icc (0 : ℝ) t.1 = Set.Icc 0 (T : ℝ) ∩ Set.Iic t.1 by
            ext x; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
            exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.trans t.2.2⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩,
          ← setIntegral_indicator measurableSet_Iic]
        refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
        by_cases hst : s ≤ t.1
        · rw [Set.indicator_of_mem (s := Set.Iic t.1) hst]
          change (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) =
            if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0
          rw [ite_eq_left hst, dite_eq_left hs, max_eq_left (sub_nonneg.mpr hst)]
          dsimp only [gF]; rw [dite_eq_left hs]
        · simp [Set.indicator, hst]
      have hm_u : ∀ u : Set.Icc (0 : ℝ) (T : ℝ), AEStronglyMeasurable
          (fun s : ℝ ↦ if s ≤ u.1 then (S.op (max (u.1 - s) 0)).compLpL 2 μ (gF s) else 0)
          (volume.restrict (Set.Icc 0 (T : ℝ))) := fun u ↦ by
        have hc : ContinuousOn
            (fun s : ℝ ↦ (S.op (max (u.1 - s) 0)).compLpL 2 μ (gF s)) (Set.Icc 0 (T : ℝ)) :=
          continuousOn_semigroup_compLpL_comp S hG hgF_cont u.1
        exact ((hc.aestronglyMeasurable measurableSet_Icc).indicator
          measurableSet_Iic).congr (ae_of_all _ fun s ↦ by
            by_cases hs : s ≤ u.1
            · dsimp only; rw [Set.indicator_of_mem (s := Set.Iic u.1) hs, ite_eq_left hs]
            · dsimp only; rw [Set.indicator_of_notMem (s := Set.Iic u.1) hs, ite_eq_right hs])
      have hlim : Tendsto (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
          ∫ s in Set.Icc (0 : ℝ) (T : ℝ),
            (if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0) -
            (if s ≤ t₀.1 then (S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s) else 0))
          (𝓝 t₀) (𝓝 0) := by
        have hdct := tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ 2 * C_S * max M_F 0)
          (Filter.Eventually.of_forall fun t ↦ (hm_u t).sub (hm_u t₀))
          (Filter.Eventually.of_forall fun t ↦
            (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            have hbd_u : ∀ u : Set.Icc (0 : ℝ) (T : ℝ),
                ‖if s ≤ u.1 then (S.op (max (u.1 - s) 0)).compLpL 2 μ (gF s) else 0‖ ≤
                  C_S * max M_F 0 := fun u ↦ by
              split_ifs with hsu
              · have hτ0 : 0 ≤ u.1 - s := sub_nonneg.mpr hsu
                have hτT : u.1 - s ≤ (T : ℝ) := (sub_le_self _ hs.1).trans u.2.2
                rw [max_eq_left hτ0]
                have hOp : ‖(S.op (u.1 - s)).compLpL 2 μ‖ ≤ C_S :=
                  (ContinuousLinearMap.norm_compLpL_le _).trans
                    ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                        (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le))
                have hg_bd : ‖gF s‖ ≤ max M_F 0 := (hMF_bd s hs).trans (le_max_left _ _)
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul hOp hg_bd (norm_nonneg _) hCS_nn)
              · rw [norm_zero]; positivity
            have := norm_sub_le
              (if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0)
              (if s ≤ t₀.1 then (S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s) else 0)
            calc ‖(if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0) -
                  (if s ≤ t₀.1 then (S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s) else 0)‖
                ≤ ‖if s ≤ t.1 then (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s) else 0‖ +
                  ‖if s ≤ t₀.1 then (S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s) else 0‖ := this
              _ ≤ C_S * max M_F 0 + C_S * max M_F 0 := add_le_add (hbd_u t) (hbd_u t₀)
              _ = 2 * C_S * max M_F 0 := by ring)
          (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * C_S * max M_F 0))
          (by
            have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))), s ≠ t₀.1 := by
              rw [ae_iff]
              have heq : {s : ℝ | ¬s ≠ t₀.1} = {t₀.1} := by ext x; simp
              rw [heq]
              exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq
                Real.volume_singleton)
            filter_upwards [hae] with s hs_ne
            rcases lt_or_gt_of_ne hs_ne with hlt | hgt
            · have hev : ∀ᶠ t : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 t₀, s ≤ t.1 :=
                (continuous_subtype_val.tendsto t₀ |>.eventually (Ioi_mem_nhds hlt)).mono
                  fun _ h ↦ h.le
              have ht_l : Tendsto (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
                  (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s)) (𝓝 t₀)
                  (𝓝 ((S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s))) :=
                (hS_joint.comp ((continuous_subtype_val.sub continuous_const).prodMk
                  continuous_const)).continuousAt.tendsto
              have hsub := ht_l.sub_const ((S.op (max (t₀.1 - s) 0)).compLpL 2 μ (gF s))
              rw [sub_self] at hsub
              exact hsub.congr' (hev.mono fun t ht ↦ by simp [ht, hlt.le])
            · have hev : ∀ᶠ t : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 t₀, ¬ s ≤ t.1 :=
                (continuous_subtype_val.tendsto t₀ |>.eventually (Iio_mem_nhds hgt)).mono
                  fun _ h ↦ not_le_of_gt h
              exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by
                simp [ht, not_le_of_gt hgt]))
        simpa only [integral_zero, Pi.sub_apply] using hdct
      have hlim_n := hlim.norm
      rw [norm_zero] at hlim_n
      refine hlim_n.congr fun t ↦ ?_
      have hi_u : ∀ u : Set.Icc (0 : ℝ) (T : ℝ), IntegrableOn
          (fun s : ℝ ↦ if s ≤ u.1 then (S.op (max (u.1 - s) 0)).compLpL 2 μ (gF s) else 0)
          (Set.Icc 0 (T : ℝ)) volume := fun u ↦
        (integrableOn_const (hs := measure_Icc_lt_top.ne)
          (C := C_S * max M_F 0)).mono' (hm_u u)
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            split_ifs with hsu
            · have hτ0 : 0 ≤ u.1 - s := sub_nonneg.mpr hsu
              have hτT : u.1 - s ≤ (T : ℝ) := (sub_le_self _ hs.1).trans u.2.2
              rw [max_eq_left hτ0]
              have hOp : ‖(S.op (u.1 - s)).compLpL 2 μ‖ ≤ C_S :=
                (ContinuousLinearMap.norm_compLpL_le _).trans
                  ((hG.2 _ hτ0).trans (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) hτ0).trans
                      (mul_le_mul_of_nonneg_left hτT (le_max_right a 0)))) hG.1.le))
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hOp ((hMF_bd s hs).trans (le_max_left _ _)) (norm_nonneg _) hCS_nn)
            · rw [norm_zero]; exact mul_nonneg hCS_nn (le_max_right M_F 0))
      rw [heq_I t, heq_I t₀, ← integral_sub (hi_u t) (hi_u t₀)]
  exact hcont_d

omit [IsProbabilityMeasure μ] in
private lemma detConv_adapted_aux {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_adapt : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : Lp H 2 μ,
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (x : Ω → H) μ →
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (F s x : Ω → H) μ)
    {x₀ : Lp H 2 μ} (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ)
    {X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)} (hX : IsAdaptedL2Cont ℱ T X) :
    ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable[ℱ (Real.toNNReal t.1)]
        (((S.op t.1).compLpL 2 μ x₀ +
          ∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
            else 0) : Ω → H) μ := by
  let dConv : Set.Icc (0 : ℝ) (T : ℝ) → Lp H 2 μ := fun t ↦
    (S.op t.1).compLpL 2 μ x₀ +
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0
  let gF : ℝ → Lp H 2 μ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0
  have hgF_cont : ContinuousOn gF (Set.Icc 0 (T : ℝ)) := hF_cont X
  intro t
  set t' := Real.toNNReal t.1
  have : Fact (ℱ t' ≤ mΩ) := ⟨ℱ.le t'⟩
  have hcl : IsClosed (lpMeas H ℝ (ℱ t') 2 μ : Set (Lp H 2 μ)) := by
    have heq : (lpMeas H ℝ (ℱ t') 2 μ : Set (Lp H 2 μ)) =
        {f : Lp H 2 μ | AEStronglyMeasurable[ℱ t'] (f : Ω → H) μ} :=
      Set.ext fun _ ↦ mem_lpMeas_iff_aestronglyMeasurable
    rw [heq]; exact isClosed_aestronglyMeasurable (ℱ.le t')
  have hmem : ((S.op t.1).compLpL 2 μ x₀ +
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) ∈ lpMeas H ℝ (ℱ t') 2 μ := by
    refine Submodule.add_mem _ ?_ ?_
    · rw [mem_lpMeas_iff_aestronglyMeasurable]
      exact ((S.op t.1).continuous.comp_aestronglyMeasurable
        (hx₀.mono (ℱ.mono bot_le))).congr
        (ContinuousLinearMap.coeFn_compLpL (S.op t.1) x₀).symm
    · -- Integral of a continuous curve in the closed subspace `lpMeas` stays in `lpMeas`!
      by_cases ht0 : t.1 = 0
      · rw [ht0, intervalIntegral.integral_same]; exact Submodule.zero_mem _
      have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      let f : ℝ → Lp H 2 μ := fun s ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0
      have hf_cont : ContinuousOn f (Set.Icc 0 t.1) :=
        (continuousOn_semigroup_compLpL_comp S hG
          (hgF_cont.mono (Set.Icc_subset_Icc_right t.2.2)) t.1).congr fun s hs ↦ by
          have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
          dsimp only [f, gF]
          rw [dite_eq_left hsT, dite_eq_left hsT, max_eq_left (sub_nonneg.mpr hs.2)]
      have hf_mem : ∀ s ∈ Set.Icc 0 t.1, f s ∈ lpMeas H ℝ (ℱ t') 2 μ := fun s hs ↦ by
        have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [mem_lpMeas_iff_aestronglyMeasurable]
        dsimp [f]; rw [dite_eq_left hsT]
        have hF_m := (hF_adapt s hsT (X ⟨s, hsT⟩) (hX ⟨s, hsT⟩)).mono
          (ℱ.mono (Real.toNNReal_mono hs.2))
        exact ((S.op (t.1 - s)).continuous.comp_aestronglyMeasurable hF_m).congr
          (ContinuousLinearMap.coeFn_compLpL _ _).symm
      -- Left-endpoint Riemann sums converge to `∫ s in 0..t.1, f s` and lie in `lpMeas`.
      let rsum (k : ℕ) : Lp H 2 μ :=
        ∑ r ∈ Finset.range (k + 1), (t.1 / ((k : ℝ) + 1)) • f ((r : ℝ) / ((k : ℝ) + 1) * t.1)
      have hrsum_mem : ∀ k : ℕ, rsum k ∈ lpMeas H ℝ (ℱ t') 2 μ := fun k ↦
        Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ (hf_mem _ ⟨by positivity, by
          have h1 : (r : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast (Finset.mem_range.mp hr).le)
          nlinarith [ht_pos]⟩)
      have hrsum_lim : Tendsto rsum atTop (𝓝 (∫ s in (0 : ℝ)..t.1, f s)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (ε / (t.1 + 1)) (by positivity)
        obtain ⟨N, hN⟩ := exists_nat_gt (t.1 / δ)
        refine ⟨N, fun k hk ↦ ?_⟩
        set m := k + 1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hstep : t.1 / (m : ℝ) < δ := by
          rw [div_lt_iff₀ hm_pos]
          have h1 : t.1 / δ < (N : ℝ) := hN
          have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
          have := (div_lt_iff₀ hδ).mp (h1.trans_le h2); linarith
        let a_r (r : ℕ) : ℝ := (r : ℝ) / (m : ℝ) * t.1
        have ha_mem : ∀ r ≤ m, a_r r ∈ Set.Icc (0 : ℝ) t.1 := fun r hr ↦
          ⟨by dsimp [a_r]; positivity, by
            dsimp [a_r]; have h1 : (r : ℝ) / (m : ℝ) ≤ 1 :=
              (div_le_one hm_pos).mpr (by exact_mod_cast hr)
            nlinarith [ht_pos]⟩
        have hsplit : (∫ s in (0 : ℝ)..t.1, f s) =
            ∑ r ∈ Finset.range m, ∫ s in a_r r..a_r (r + 1), f s := by
          have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (f := f) (a := a_r) (n := m) fun r hr ↦
            (hf_cont.mono (by
              rw [Set.uIcc_of_le (by
                dsimp [a_r]; exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le)
                  ht_pos.le)]
              exact fun s hs ↦ ⟨(ha_mem r hr.le).1.trans hs.1,
                hs.2.trans (ha_mem (r + 1) hr).2⟩)).intervalIntegrable
          have h0 : a_r 0 = 0 := by simp [a_r]
          have hm : a_r m = t.1 := by simp [a_r, hm_pos.ne']
          rw [h0, hm] at h; exact h.symm
        rw [dist_eq_norm, hsplit]
        have hrsum_eq : rsum k = ∑ r ∈ Finset.range m, ∫ _s in a_r r..a_r (r + 1), f (a_r r) := by
          dsimp [rsum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [intervalIntegral.integral_const]
          exact congrArg₂ (· • ·)
            (show t.1 / ((k : ℝ) + 1) = a_r (r + 1) - a_r r by
              dsimp [a_r, m]; push_cast; ring)
            (congrArg f (by dsimp [a_r, m]; push_cast; ring))
        rw [hrsum_eq, ← Finset.sum_sub_distrib]
        calc ‖∑ r ∈ Finset.range m,
                ((∫ _s in a_r r..a_r (r + 1), f (a_r r)) - ∫ s in a_r r..a_r (r + 1), f s)‖
            ≤ ∑ r ∈ Finset.range m,
                ‖∫ s in a_r r..a_r (r + 1), (f (a_r r) - f s)‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
                rw [intervalIntegral.integral_sub intervalIntegrable_const
                  ((hf_cont.mono (by
                    rw [Set.uIcc_of_le (by
                      dsimp [a_r]; exact mul_le_mul_of_nonneg_right
                        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le)
                        ht_pos.le)]
                    exact fun s hs ↦ ⟨(ha_mem r (Finset.mem_range.mp hr).le).1.trans hs.1,
                      hs.2.trans (ha_mem (r + 1) (Finset.mem_range.mp hr)).2⟩)).intervalIntegrable)]
          _ ≤ ∑ r ∈ Finset.range m, (ε / (t.1 + 1)) * (a_r (r + 1) - a_r r) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hr_lt : r < m := Finset.mem_range.mp hr
                have hle_ab : a_r r ≤ a_r (r + 1) := by
                  dsimp [a_r]; exact mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le)
                    ht_pos.le
                have hbd : ∀ s ∈ Set.Ioc (a_r r) (a_r (r + 1)),
                    ‖f (a_r r) - f s‖ ≤ ε / (t.1 + 1) := fun s hs ↦ by
                  have hdist : dist (a_r r) s < δ := by
                    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.1)]
                    have hgap : a_r (r + 1) - a_r r = t.1 / (m : ℝ) := by
                      dsimp [a_r]; push_cast; field_simp [hm_pos.ne']; ring
                    linarith [hs.2]
                  have := hmod _ (ha_mem r hr_lt.le) _
                    ⟨(ha_mem r hr_lt.le).1.trans hs.1.le, hs.2.trans (ha_mem (r + 1) hr_lt).2⟩ hdist
                  rw [dist_eq_norm] at this; exact this.le
                have hle := intervalIntegral.norm_integral_le_of_norm_le_const
                  (C := ε / (t.1 + 1))
                  fun s hs ↦ by rw [Set.uIoc_of_le hle_ab] at hs; exact hbd s hs
                rwa [abs_of_nonneg (sub_nonneg.mpr hle_ab)] at hle
          _ = (ε / (t.1 + 1)) * t.1 := by
                rw [← Finset.mul_sum]
                congr 1
                have := Finset.sum_range_sub a_r m
                simpa [a_r, div_self hm_pos.ne'] using this
          _ < ε := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hε]
      exact hcl.mem_of_tendsto hrsum_lim (Filter.Eventually.of_forall hrsum_mem)
  exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ).mp hmem).congr (Lp.coeFn_add _ _)

omit [IsProbabilityMeasure μ] in
/-- **Deterministic semigroup convolution regularity & adaptedness** on
`C([0, T], L²(μ; H))`: discharges `hconv_int`, `hpic_cont`, and drift adaptedness! -/
theorem detConv_integrable_continuous_adapted {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_adapt : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : Lp H 2 μ,
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (x : Ω → H) μ →
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (F s x : Ω → H) μ)
    {x₀ : Lp H 2 μ} (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ)
    {X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)} (hX : IsAdaptedL2Cont ℱ T X) :
    let dConv : Set.Icc (0 : ℝ) (T : ℝ) → Lp H 2 μ := fun t ↦
      (S.op t.1).compLpL 2 μ x₀ +
        ∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
          else 0
    (∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      IntervalIntegrable (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) volume 0 t.1) ∧
    Continuous dConv ∧
    ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] (dConv t : Ω → H) μ := by
  intro dConv
  let gF : ℝ → Lp H 2 μ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0
  have hgF_cont : ContinuousOn gF (Set.Icc 0 (T : ℝ)) := hF_cont X
  have hint_t : ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      IntervalIntegrable (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) volume 0 t.1 := fun t ↦ by
    have hc : ContinuousOn (fun s : ℝ ↦ (S.op (max (t.1 - s) 0)).compLpL 2 μ (gF s))
        (Set.Icc 0 t.1) :=
      continuousOn_semigroup_compLpL_comp S hG
        (hgF_cont.mono (Set.Icc_subset_Icc_right t.2.2)) t.1
    refine (hc.congr fun s hs ↦ ?_).intervalIntegrable_of_Icc t.2.1
    have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
    dsimp [gF]; rw [dite_eq_left hsT, dite_eq_left hsT, max_eq_left (sub_nonneg.mpr hs.2)]
  exact ⟨hint_t, detConv_continuous_aux S hG T F hF_cont x₀ X,
    fun t ↦ (detConv_adapted_aux S hG T F hF_cont hF_adapt hx₀ hX t).congr
      (Lp.coeFn_add _ _).symm⟩

/-- **Unconditional Da Prato–Zabczyk (2014) Theorem 7.2:**
Global existence, uniqueness, adaptedness, and explicit Bielecki initial-data stability for
semilinear SPDEs with state-dependent `L_F`-Lipschitz drift `F` and state-dependent
`L_B`-Lipschitz Hilbert–Schmidt multiplicative noise `B` on ANY separable real Hilbert space `H`
— with the stochastic convolution `stochConvMult` **CONSTRUCTED** directly from `(S, hW, e, B, X)`!
**ZERO** assumed `Φ`, `hΦ_sum`, `hdiff_sum`, `hhs_lip`, `hst_cont`, `hmode_le`, `hpic_cont`, or
`hconv_int`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 3 (Unconditional Da Prato-Zabczyk Thm. 7.2 mild SPDE existence & stability)"
  (relation := adapted)]
theorem dpz_mult_spde_existsUnique {M a : ℝ} {L_F L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ) (B : H → ℕ → H)
    (hB0_sum : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_lip : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y : Lp H 2 μ,
      ‖F s x - F s y‖ ≤ (L_F : ℝ) * ‖x - y‖)
    (hF_adapt : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : Lp H 2 μ,
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (x : Ω → H) μ →
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (F s x : Ω → H) μ)
    {x₀ : Lp H 2 μ} (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ) :
    let β : ℝ := max a 0 + 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) + 1
    let isSol (x : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) : Prop :=
      ∃ hX : IsAdaptedL2Cont ℱ T X,
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          X t = (S.op t.1).compLpL 2 μ x +
            (∫ s in (0 : ℝ)..t.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
              else 0) +
            stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T
              (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2) (predVersion T hX)
    (∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ), isSol x₀ X) ∧
    (∀ (x₁ x₂ : Lp H 2 μ),
      AEStronglyMeasurable[ℱ 0] (x₁ : Ω → H) μ →
      AEStronglyMeasurable[ℱ 0] (x₂ : Ω → H) μ →
      ∀ (X₁ X₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
        isSol x₁ X₁ → isSol x₂ X₂ →
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          ‖X₁ t - X₂ t‖ ≤ 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖) := by
  intro β isSol
  let a' : ℝ := max a 0
  have hβ_gt : a' < β := by
    dsimp only [β, a']
    linarith [show 0 ≤ 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) by positivity]
  have hβ_fac : M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) / (β - a') ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ (sub_pos.mpr hβ_gt)]; dsimp only [β]; linarith
  -- Work directly on the closed (hence complete!) subtype `A := adaptedL2ContSet μ ℱ T`.
  let A := adaptedL2ContSet (H := H) μ ℱ T
  have : CompleteSpace A := (isClosed_adaptedL2ContSet T).completeSpace_coe
  let stochOf (X : A) : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) :=
    ⟨fun t ↦ stochConvMult S hG hW e B hB0_sum hB_sum hB_lip T
        (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2) (predVersion T X.2),
      (stochConvMult_continuous_and_adapted S hG hW e B hB0_sum hB_sum hB_lip T
        (predVersion T X.2)).1⟩
  let Φ (x : Lp H 2 μ) (hx : AEStronglyMeasurable[ℱ 0] (x : Ω → H) μ) (X : A) : A :=
    ⟨⟨fun t ↦ (S.op t.1).compLpL 2 μ x +
        (∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X.1 ⟨s, hs⟩))
          else 0) + stochOf X t,
      (detConv_integrable_continuous_adapted S hG T F hF_cont hF_adapt hx X.2).2.1.add
        (stochOf X).continuous⟩,
    fun t ↦ (((detConv_integrable_continuous_adapted S hG T F hF_cont hF_adapt hx X.2).2.2 t).add
      ((stochConvMult_continuous_and_adapted S hG hW e B hB0_sum hB_sum hB_lip T
        (predVersion T X.2)).2 t)).congr (Lp.coeFn_add _ _).symm⟩
  -- Bielecki difference bound for any two initial states `x₁, x₂` and adapted curves `X, Y`.
  have hstep : ∀ (x₁ x₂ : Lp H 2 μ)
      (hx₁ : AEStronglyMeasurable[ℱ 0] (x₁ : Ω → H) μ)
      (hx₂ : AEStronglyMeasurable[ℱ 0] (x₂ : Ω → H) μ)
      (X Y : A) (t : Set.Icc (0 : ℝ) (T : ℝ)),
      Real.exp (-β * t.1) * ‖(Φ x₁ hx₁ X).1 t - (Φ x₂ hx₂ Y).1 t‖ ≤
        M * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖bieleckiEquiv T β (X.1 - Y.1)‖ := by
    intro x₁ x₂ hx₁ hx₂ X Y t
    set B_n := ‖bieleckiEquiv T β (X.1 - Y.1)‖
    have hB_nn : 0 ≤ B_n := norm_nonneg _
    have hxy_s : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        ‖X.1 ⟨s, hs⟩ - Y.1 ⟨s, hs⟩‖ ≤ Real.exp (β * s) * B_n := fun s hs ↦ by
      simpa [B_n] using norm_le_exp_mul_bielecki T β (X.1 - Y.1) ⟨s, hs⟩
    have hinit : Real.exp (-β * t.1) * ‖(S.op t.1).compLpL 2 μ x₁ - (S.op t.1).compLpL 2 μ x₂‖ ≤
        M * ‖x₁ - x₂‖ := by
      rw [← map_sub]
      have hOp : ‖(S.op t.1).compLpL 2 μ‖ ≤ M * Real.exp (a' * t.1) :=
        (ContinuousLinearMap.norm_compLpL_le _).trans
          ((hG.2 t.1 t.2.1).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0) t.2.1)) hG.1.le))
      calc Real.exp (-β * t.1) * ‖(S.op t.1).compLpL 2 μ (x₁ - x₂)‖
          ≤ Real.exp (-β * t.1) * (M * Real.exp (a' * t.1) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (Real.exp_pos _).le
        _ = M * Real.exp ((a' - β) * t.1) * ‖x₁ - x₂‖ := by
              rw [show Real.exp (-β * t.1) * (M * Real.exp (a' * t.1) * ‖x₁ - x₂‖) =
                M * (Real.exp (-β * t.1) * Real.exp (a' * t.1)) * ‖x₁ - x₂‖ by ring,
                ← Real.exp_add]; congr 3; ring
        _ ≤ M * 1 * ‖x₁ - x₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                  (by linarith [hβ_gt]) t.2.1)) hG.1.le) (norm_nonneg _)
        _ = M * ‖x₁ - x₂‖ := by ring
    let fX : ℝ → Lp H 2 μ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
      (S.op (t.1 - s)).compLpL 2 μ (F s (X.1 ⟨s, hs⟩)) else 0
    let fY : ℝ → Lp H 2 μ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
      (S.op (t.1 - s)).compLpL 2 μ (F s (Y.1 ⟨s, hs⟩)) else 0
    have hIX := (detConv_integrable_continuous_adapted S hG T F hF_cont hF_adapt hx₁ X.2).1 t
    have hIY := (detConv_integrable_continuous_adapted S hG T F hF_cont hF_adapt hx₂ Y.2).1 t
    have hdrift_sq : ‖(∫ s in (0 : ℝ)..t.1, fX s) - (∫ s in (0 : ℝ)..t.1, fY s)‖ ^ 2 ≤
        t.1 * ∫ s in (0 : ℝ)..t.1,
          M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_F : ℝ) ^ 2 *
            (Real.exp (2 * β * s) * B_n ^ 2) := by
      rw [← intervalIntegral.integral_sub hIX hIY]
      have hpw : ∀ s ∈ Set.Icc (0 : ℝ) t.1, ‖fX s - fY s‖ ≤
          M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n) := fun s hs ↦ by
        have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
        dsimp [fX, fY]; rw [dite_eq_left hsT, dite_eq_left hsT, ← map_sub]
        have hOp : ‖(S.op (t.1 - s)).compLpL 2 μ‖ ≤ M * Real.exp (a' * (t.1 - s)) :=
          (ContinuousLinearMap.norm_compLpL_le _).trans
            ((hG.2 _ (sub_nonneg.mpr hs.2)).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0)
                (sub_nonneg.mpr hs.2))) hG.1.le))
        calc _ ≤ M * Real.exp (a' * (t.1 - s)) * ‖F s (X.1 ⟨s, hsT⟩) - F s (Y.1 ⟨s, hsT⟩)‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
          _ ≤ M * Real.exp (a' * (t.1 - s)) * ((L_F : ℝ) * ‖X.1 ⟨s, hsT⟩ - Y.1 ⟨s, hsT⟩‖) :=
                mul_le_mul_of_nonneg_left (hF_lip s hsT _ _) (by have := hG.1; positivity)
          _ ≤ _ := by
                have := mul_le_mul_of_nonneg_left (hxy_s s hsT) (by have := hG.1; positivity :
                  0 ≤ M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ))
                linarith
      have h1 : ‖∫ s in (0 : ℝ)..t.1, (fX s - fY s)‖ ≤
          ∫ s in (0 : ℝ)..t.1,
            M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n) :=
        intervalIntegral.norm_integral_le_of_norm_le t.2.1
          (ae_of_all _ fun s hs ↦ hpw s (Set.Ioc_subset_Icc_self hs))
          ((by fun_prop : Continuous _).intervalIntegrable 0 t.1)
      have hcs : (∫ s in (0 : ℝ)..t.1,
            M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n)) ^ 2 ≤
          t.1 * ∫ s in (0 : ℝ)..t.1,
            (M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n)) ^ 2 := by
        let g : ℝ → ℝ := fun s ↦
          M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n)
        rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
        -- Direct variance proof of Cauchy–Schwarz on `(0, t.1]`:
        by_cases ht0 : t.1 = 0
        · simp [ht0]
        have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        set avg := (∫ s in Set.Ioc (0 : ℝ) t.1, g s) / t.1
        have hnn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) t.1, (g s - avg) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hg_cont : Continuous g := by dsimp [g]; fun_prop
        have hg_i : IntegrableOn g (Set.Ioc (0 : ℝ) t.1) volume :=
          (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hg2_i : IntegrableOn (fun s ↦ g s ^ 2) (Set.Ioc (0 : ℝ) t.1) volume :=
          ((hg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hexp : ∫ s in Set.Ioc (0 : ℝ) t.1, (g s - avg) ^ 2 =
            (∫ s in Set.Ioc (0 : ℝ) t.1, g s ^ 2) -
              (∫ s in Set.Ioc (0 : ℝ) t.1, g s) ^ 2 / t.1 := by
          have : (fun s ↦ (g s - avg) ^ 2) = fun s ↦ (g s ^ 2 - 2 * avg * g s) + avg ^ 2 :=
            funext fun s ↦ by ring
          have hsub_g : IntegrableOn (fun s ↦ g s ^ 2 - 2 * avg * g s) (Set.Ioc 0 t.1) volume :=
            hg2_i.sub (hg_i.const_mul (2 * avg))
          rw [this, integral_add hsub_g
              (integrableOn_const (by simp [Real.volume_Ioc])),
            integral_sub hg2_i (hg_i.const_mul _), integral_const_mul, setIntegral_const,
            smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.2.1]
          dsimp [avg]; field_simp [ht_pos.ne']; ring
        have := (div_le_iff₀ ht_pos).mp (by linarith :
          (∫ s in Set.Ioc (0 : ℝ) t.1, g s) ^ 2 / t.1 ≤ ∫ s in Set.Ioc (0 : ℝ) t.1, g s ^ 2)
        linarith
      calc ‖∫ s in (0 : ℝ)..t.1, (fX s - fY s)‖ ^ 2
          ≤ (∫ s in (0 : ℝ)..t.1,
              M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B_n)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := hcs
        _ = t.1 * ∫ s in (0 : ℝ)..t.1,
              M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_F : ℝ) ^ 2 *
                (Real.exp (2 * β * s) * B_n ^ 2) := by
              congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
              have h1' : Real.exp (a' * (t.1 - s)) ^ 2 = Real.exp (2 * a' * (t.1 - s)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              have h2' : Real.exp (β * s) ^ 2 = Real.exp (2 * β * s) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              calc _ = M ^ 2 * Real.exp (a' * (t.1 - s)) ^ 2 * (L_F : ℝ) ^ 2 *
                      (Real.exp (β * s) ^ 2 * B_n ^ 2) := by ring
                _ = _ := by rw [h1', h2']
    have hstoch_sq : ‖stochOf X t - stochOf Y t‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t.1,
          M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            (Real.exp (2 * β * s) * B_n ^ 2) := by
      refine (stochConvMult_sub_lip S hG hW e B hB0_sum hB_sum hB_lip T (Real.toNNReal t.1)
        (Real.toNNReal_le_iff_le_coe.mpr t.2.2) X.2 Y.2).trans ?_
      rw [Real.coe_toNNReal t.1 t.2.1]
      refine intervalIntegral.integral_mono_on t.2.1 ?_
        ((by fun_prop : Continuous _).intervalIntegrable 0 t.1) fun s hs ↦ ?_
      · have hcont : ContinuousOn (fun s : ℝ ↦
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 *
                ‖X.1 ⟨s, hs⟩ - Y.1 ⟨s, hs⟩‖ ^ 2
            else 0) (Set.Icc 0 t.1) := by
          have h1 : Continuous (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
              M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s.1)) * (L_B : ℝ) ^ 2 *
                ‖X.1 s - Y.1 s‖ ^ 2) :=
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_subtype_val)))).mul
              continuous_const).mul (((X.1.continuous.sub Y.1.continuous).norm).pow 2)
          exact (h1.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
            fun r ↦ ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩)
            ).continuousOn.congr fun r hr ↦ by
              have hrT : r ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hr.1, hr.2.trans t.2.2⟩
              have hcl : max 0 (min r (T : ℝ)) = r := by
                rw [min_eq_left hrT.2, max_eq_right hrT.1]
              simp only [dite_eq_left hrT, Function.comp_def, id_eq, hcl]
        exact hcont.intervalIntegrable_of_Icc t.2.1
      · have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [dite_eq_left hsT]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hxy_s s hsT) 2
        have he2 : (Real.exp (β * s) * B_n) ^ 2 = Real.exp (2 * β * s) * B_n ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [he2] at hsq
        exact mul_le_mul_of_nonneg_left hsq (by have := hG.1; positivity)
    set dN := ‖(∫ s in (0 : ℝ)..t.1, fX s) - (∫ s in (0 : ℝ)..t.1, fY s)‖
    set sN := ‖stochOf X t - stochOf Y t‖
    have hrem_sq : Real.exp (-2 * β * t.1) * (dN + sN) ^ 2 ≤ (1 / 4 : ℝ) * B_n ^ 2 := by
      have hdpz := dpz_bielecki_step_bound hG.1.le hβ_gt t.2.1 t.2.2 hB_nn hdrift_sq hstoch_sq
        (by nlinarith [sq_nonneg (dN - sN)] : (dN + sN) ^ 2 ≤ 2 * dN ^ 2 + 2 * sN ^ 2)
      exact hdpz.trans (mul_le_mul_of_nonneg_right hβ_fac (sq_nonneg B_n))
    have hrem : Real.exp (-β * t.1) * (dN + sN) ≤ (1 / 2 : ℝ) * B_n := by
      have he : (Real.exp (-β * t.1) * (dN + sN)) ^ 2 =
          Real.exp (-2 * β * t.1) * (dN + sN) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hd_nn : 0 ≤ dN := norm_nonneg _
      have hs_nn : 0 ≤ sN := norm_nonneg _
      nlinarith [mul_nonneg (Real.exp_pos (-β * t.1)).le (add_nonneg hd_nn hs_nn), hB_nn]
    have htri : ‖(Φ x₁ hx₁ X).1 t - (Φ x₂ hx₂ Y).1 t‖ ≤
        ‖(S.op t.1).compLpL 2 μ x₁ - (S.op t.1).compLpL 2 μ x₂‖ + (dN + sN) := by
      have heq : (Φ x₁ hx₁ X).1 t - (Φ x₂ hx₂ Y).1 t =
          ((S.op t.1).compLpL 2 μ x₁ - (S.op t.1).compLpL 2 μ x₂) +
          (((∫ s in (0 : ℝ)..t.1, fX s) - (∫ s in (0 : ℝ)..t.1, fY s)) +
            (stochOf X t - stochOf Y t)) := by
        dsimp [Φ]; abel
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    calc Real.exp (-β * t.1) * ‖(Φ x₁ hx₁ X).1 t - (Φ x₂ hx₂ Y).1 t‖
        ≤ Real.exp (-β * t.1) *
            (‖(S.op t.1).compLpL 2 μ x₁ - (S.op t.1).compLpL 2 μ x₂‖ + (dN + sN)) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp (-β * t.1) * ‖(S.op t.1).compLpL 2 μ x₁ - (S.op t.1).compLpL 2 μ x₂‖ +
            Real.exp (-β * t.1) * (dN + sN) := by ring
      _ ≤ M * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * B_n := add_le_add hinit hrem
  -- Existence & uniqueness on `A` via `ContractingWith (1 / 2)` in the Bielecki metric!
  let d_b : A → A → ℝ := fun X Y ↦ ‖bieleckiEquiv T β (X.1 - Y.1)‖
  have hcontract : ∀ X Y : A, d_b (Φ x₀ hx₀ X) (Φ x₀ hx₀ Y) ≤ (1 / 2 : ℝ) * d_b X Y := fun X Y ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change ‖Real.exp (-β * t.1) • ((Φ x₀ hx₀ X).1 t - (Φ x₀ hx₀ Y).1 t)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := hstep x₀ x₀ hx₀ hx₀ X Y t
    rw [sub_self, norm_zero, mul_zero, zero_add] at h; exact h
  -- Run Banach fixed point by equipping `A` with the equivalent Bielecki metric!
  have hbij : ∃! X : A, Φ x₀ hx₀ X = X := by
    let B_set : Set (C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) := bieleckiEquiv T β '' A
    have hB_closed : IsClosed B_set := (bieleckiEquiv T β).toHomeomorph.isClosed_image.mpr
      (isClosed_adaptedL2ContSet T)
    have : CompleteSpace B_set := hB_closed.completeSpace_coe
    let F_B : B_set → B_set := fun Z ↦
      ⟨bieleckiEquiv T β (Φ x₀ hx₀ ⟨(bieleckiEquiv T β).symm Z.1, by
          obtain ⟨X, hX, heq⟩ := Z.2; simpa [← heq] using hX⟩).1,
        ⟨_, (Φ x₀ hx₀ _).2, rfl⟩⟩
    have hFB_lip : ContractingWith (1 / 2 : ℝ≥0) F_B := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Z₁ Z₂ ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hcoe]
      dsimp only [F_B]
      rw [← map_sub]
      let X₁ : A := ⟨(bieleckiEquiv T β).symm Z₁.1, by
        obtain ⟨X, hX, heq⟩ := Z₁.2; simpa [← heq] using hX⟩
      let X₂ : A := ⟨(bieleckiEquiv T β).symm Z₂.1, by
        obtain ⟨X, hX, heq⟩ := Z₂.2; simpa [← heq] using hX⟩
      have h := hcontract X₁ X₂
      have heq : bieleckiEquiv T β (X₁.1 - X₂.1) = Z₁.1 - Z₂.1 := by
        dsimp only [X₁, X₂]
        rw [map_sub, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      dsimp only [d_b] at h; rw [heq] at h; exact h
    have : Nonempty B_set := ⟨⟨0, ⟨0, fun t ↦ by
      change AEStronglyMeasurable[ℱ (Real.toNNReal t.1)] ((0 : Lp H 2 μ) : Ω → H) μ
      exact aestronglyMeasurable_zero.congr (Lp.coeFn_zero H 2 μ).symm, by simp⟩⟩⟩
    let Z₀ : B_set := Classical.arbitrary B_set
    have hZ_ex := hFB_lip.exists_fixedPoint Z₀ (edist_ne_top Z₀ (F_B Z₀))
    let Z : B_set := hZ_ex.choose
    have hZ_fix : F_B Z = Z := hZ_ex.choose_spec.1
    have hZ_uniq : ∀ W : B_set, F_B W = W → W = Z := fun W hW ↦
      (hFB_lip.fixedPoint_unique hW).trans (hFB_lip.fixedPoint_unique hZ_fix).symm
    refine ⟨⟨(bieleckiEquiv T β).symm Z.1, by
        obtain ⟨X, hX, heq⟩ := Z.2; simpa [← heq] using hX⟩, ?_, ?_⟩
    · apply Subtype.ext
      have h := congrArg (bieleckiEquiv T β).symm (congrArg Subtype.val hZ_fix)
      simpa [F_B, ContinuousLinearEquiv.symm_apply_apply] using h
    · intro X hX_fix
      have hmem : bieleckiEquiv T β X.1 ∈ B_set := ⟨X.1, X.2, rfl⟩
      have hf : F_B ⟨bieleckiEquiv T β X.1, hmem⟩ = ⟨bieleckiEquiv T β X.1, hmem⟩ := by
        apply Subtype.ext; dsimp [F_B]
        have hsym : (bieleckiEquiv T β).symm (bieleckiEquiv T β X.1) = X.1 :=
          ContinuousLinearEquiv.symm_apply_apply _ _
        have : (⟨(bieleckiEquiv T β).symm (bieleckiEquiv T β X.1),
            by rw [hsym]; exact X.2⟩ : A) = X := by
          apply Subtype.ext; exact hsym
        rw [this, hX_fix]
      have heq := congrArg Subtype.val (hZ_uniq ⟨bieleckiEquiv T β X.1, hmem⟩ hf)
      apply Subtype.ext
      have := congrArg (bieleckiEquiv T β).symm heq
      simpa [ContinuousLinearEquiv.symm_apply_apply] using this
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX_fix, hX_uniq⟩ := hbij
    refine ⟨X.1, ⟨X.2, fun t ↦ by simpa [Φ, stochOf] using congrFun (congrArg DFunLike.coe
      (congrArg Subtype.val hX_fix.symm)) t⟩, ?_⟩
    rintro Y ⟨hY_ad, hY_eq⟩
    have hY_fix : Φ x₀ hx₀ ⟨Y, hY_ad⟩ = ⟨Y, hY_ad⟩ := by
      apply Subtype.ext; exact ContinuousMap.ext fun t ↦ (hY_eq t).symm
    exact congrArg Subtype.val (hX_uniq ⟨Y, hY_ad⟩ hY_fix)
  · intro x₁ x₂ hx₁ hx₂ X₁ X₂ ⟨hX₁, h1⟩ ⟨hX₂, h2⟩ t
    have hB_le : ‖bieleckiEquiv T β (X₁ - X₂)‖ ≤ 2 * M * ‖x₁ - x₂‖ := by
      have hsup : ‖bieleckiEquiv T β (X₁ - X₂)‖ ≤
          M * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖bieleckiEquiv T β (X₁ - X₂)‖ := by
        refine (ContinuousMap.norm_le _ (by have := hG.1; positivity)).mpr fun s ↦ ?_
        change ‖Real.exp (-β * s.1) • (X₁ s - X₂ s)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have heq1 : (Φ x₁ hx₁ ⟨X₁, hX₁⟩).1 s = X₁ s := (h1 s).symm
        have heq2 : (Φ x₂ hx₂ ⟨X₂, hX₂⟩).1 s = X₂ s := (h2 s).symm
        rw [← heq1, ← heq2]
        exact hstep x₁ x₂ hx₁ hx₂ ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ s
      linarith
    calc ‖X₁ t - X₂ t‖ ≤ Real.exp (β * t.1) * ‖bieleckiEquiv T β (X₁ - X₂)‖ :=
            norm_le_exp_mul_bielecki T β (X₁ - X₂) t
      _ ≤ Real.exp (β * t.1) * (2 * M * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hB_le (Real.exp_pos _).le
      _ = 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖ := by ring

end OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete
