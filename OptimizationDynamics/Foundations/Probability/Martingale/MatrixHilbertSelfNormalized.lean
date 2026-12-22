/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Martingale.VectorSelfNormalized
import Mathlib.MeasureTheory.Integral.Pi
import OptimizationDynamics.Foundations.Probability.Martingale.ENNRealVille
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-! # Matrix and Hilbert-space Abbasi-Yadkori self-normalized concentration

Building on `VectorSelfNormalized.lean`, we prove two major extensions of Abbasi-Yadkori (2011)
Theorem 1:

1. **Sharp matrix self-normalized Frobenius-norm concentration**
   (`abbasi_yadkori_matrix_frobenius_bound`):
   for predictable covariates `X_k : Ω → Fin d → ℝ` and matrix-valued martingale sums
   `S_n = ∑_{k<n} X_k Y_kᵀ ∈ ℝ^{d × m}` where `Y_k : Ω → Fin m → ℝ` is conditionally
   `R`-sub-Gaussian as a vector (`∀ u : Ω → Fin m → ℝ`, `ℱ_k`-measurable,
   `μ[exp(⟨u, Y_k⟩) | ℱ_k] ≤ exp(R² ‖u‖₂² / 2)` a.s.), the **exact matrix Laplace mixture**
   over `Θ = (θ_1, …, θ_m) ∈ ℝ^{d × m}` yields, with **NO union-bound `log m` loss**:

   `P(∃ N, ∑_{j < m} (S_N · j)ᵀ V_N⁻¹ (S_N · j) ≥ 2 R² log(((det V_N / λ₀^d)^(m/2)) / δ)) ≤ δ`.

   Since `∑_j (S_N · j)ᵀ V_N⁻¹ (S_N · j) = tr(S_Nᵀ V_N⁻¹ S_N) = ‖V_N^{-1/2} S_N‖_F²`, this
   simultaneously controls the squared self-normalized Frobenius norm and (since
   `‖A‖_op ≤ ‖A‖_F`) the squared self-normalized operator norm!

2. **Arbitrary Hilbert-space subspace Abbasi-Yadkori concentration**
   (`abbasi_yadkori_hilbert_subspace_bound`):
   for predictable features `X_k : Ω → H` in an arbitrary (possibly infinite-dimensional) real
   inner product space `H` and any `d`-dimensional orthonormal family `e : Orthonormal ℝ e`
   indexed by `Fin d`, the coordinate projection `x ↦ (i ↦ ⟪e i, x⟫_ℝ)` obeys the exact
   time-uniform Abbasi-Yadkori self-normalized bound simultaneously for all horizons `N`.

## References

* Abbasi-Yadkori, Pál & Szepesvári, *Improved Algorithms for Linear Stochastic Bandits*,
  NeurIPS 2011.
* Chowdhury & Gopalan, *On Kernelized Multi-armed Bandits*, ICML 2017.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Matrix
open scoped NNReal ENNReal BigOperators Matrix ComplexOrder RealInnerProductSpace

namespace OptimizationDynamics

private theorem lintegral_pi_gaussian_laplace_factor {d m : ℕ}
    {γ1 : Measure (Fin d → ℝ)} [IsFiniteMeasure γ1]
    {f : Fin m → (Fin d → ℝ) → ℝ}
    (hf_cont : ∀ j, Continuous (f j)) (hf_pos : ∀ j θ, 0 < f j θ)
    (hf_fin : ∀ j, ∫⁻ θ, ENNReal.ofReal (f j θ) ∂γ1 < ⊤) :
    ∫⁻ Θ : Fin m → Fin d → ℝ,
        ∏ j : Fin m, ENNReal.ofReal (f j (Θ j))
        ∂(Measure.pi fun _ : Fin m ↦ γ1) =
      ∏ j : Fin m, ∫⁻ θ : Fin d → ℝ, ENNReal.ofReal (f j θ) ∂γ1 := by
  have hf_int (j : Fin m) : Integrable (f j) γ1 := by
    refine ⟨(hf_cont j).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun θ ↦ ‖f j θ‖ₑ) = fun θ ↦ ENNReal.ofReal (f j θ) :=
      funext fun θ ↦ Real.enorm_eq_ofReal (hf_pos j θ).le
    rw [heq]
    exact hf_fin j
  have hprod_int : Integrable (fun Θ : Fin m → Fin d → ℝ ↦ ∏ j, f j (Θ j))
      (Measure.pi fun _ : Fin m ↦ γ1) := Integrable.fintype_prod hf_int
  have h1 : (fun Θ : Fin m → Fin d → ℝ ↦ ∏ j : Fin m, ENNReal.ofReal (f j (Θ j))) =
      fun Θ ↦ ENNReal.ofReal (∏ j, f j (Θ j)) := funext fun Θ ↦
    (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hf_pos j (Θ j)).le).symm
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hprod_int
        (.of_forall fun Θ ↦ Finset.prod_nonneg fun j _ ↦ (hf_pos j (Θ j)).le),
      MeasureTheory.integral_fintype_prod_eq_prod f,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ integral_nonneg fun θ ↦ (hf_pos j θ).le]
  exact Finset.prod_congr rfl fun j _ ↦
    ofReal_integral_eq_lintegral_ofReal (hf_int j) (.of_forall fun θ ↦ (hf_pos j θ).le)

/-- **Sharp matrix Abbasi-Yadkori self-normalized Frobenius-norm concentration (no `log m` loss).**
For predictable features `X_k : Ω → Fin d → ℝ` and conditionally `R`-sub-Gaussian vector noise
`Y_k : Ω → Fin m → ℝ`, with column sums `S_n j = ∑_{k<n} Y_k j • X_k` and ridge Gram matrix
`V_n = λ₀ I_d + ∑_{k<n} X_k X_kᵀ`, for every `λ₀ > 0`, `R > 0`, and `δ > 0`:
`P(∃ N, ∑_{j < m} (S_N j)ᵀ V_N⁻¹ (S_N j) ≥ 2 R² log(√(det V_N / λ₀^d)^m / δ)) ≤ δ`. -/
@[main_result, folklore]
theorem abbasi_yadkori_matrix_frobenius_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℝ} {Y : ℕ → Ω → Fin m → ℝ}
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hY : ∀ k, Measurable[ℱ (k + 1)] (Y k))
    {R : ℝ} (hR : 0 < R)
    (hsubG : ∀ k (u : Ω → Fin m → ℝ), Measurable[ℱ k] u →
      Integrable (fun ω ↦ Real.exp (u ω ⬝ᵥ Y k ω)) μ ∧
      μ[fun ω ↦ Real.exp (u ω ⬝ᵥ Y k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (R ^ 2 * (u ω ⬝ᵥ u ω) / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let S : Fin m → ℕ → Ω → Fin d → ℝ := fun j n ω ↦ ∑ k ∈ range n, Y k ω j • X k ω
    let V := ridgeGram lam0 X
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ) ≤
        ∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)} ≤ δ := by
  intro S V
  by_cases hδ1 : δ ≤ 1
  swap
  · exact (measureReal_le_one (μ := μ)).trans (le_of_not_ge hδ1)
  -- Define the isotropic Gaussian measure on `Fin m → Fin d → ℝ`.
  let γ1 : Measure (Fin d → ℝ) :=
    (volume : Measure (Fin d → ℝ)).withDensity fun θ ↦
      ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2))
  have hγ1_fin : IsFiniteMeasure γ1 := by
    refine ⟨?_⟩
    dsimp only [γ1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlam_pd : (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hlam0
    have hvol : ∫⁻ θ : Fin d → ℝ,
          ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2)) ∂volume =
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2)) *
          ∫⁻ θ : Fin d → ℝ,
            ENNReal.ofReal (Real.exp (θ ⬝ᵥ 0 -
              (θ ⬝ᵥ (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec θ) / 2)) ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun θ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, neg_div]
    rw [hvol, lintegral_multivariate_gaussian_laplace hlam_pd 0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Actually compute the exact total mass = 1 so `γ1` is a probability measure!
  have hγ1_eval (s : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
      (hPD : (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + W).PosDef) :
      ∫⁻ θ : Fin d → ℝ,
          ENNReal.ofReal (Real.exp (θ ⬝ᵥ (R⁻¹ • s) - (θ ⬝ᵥ W.mulVec θ) / 2)) ∂γ1 =
        ENNReal.ofReal
          (Real.sqrt (lam0 ^ d / (lam0 • 1 + W).det) *
            Real.exp ((s ⬝ᵥ (lam0 • 1 + W)⁻¹.mulVec s) / (2 * R ^ 2))) := by
    dsimp only [γ1]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hc_pos : 0 < (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) := by positivity
    have hcomb' : ((fun θ : Fin d → ℝ ↦
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2))) *
        fun θ : Fin d → ℝ ↦
          ENNReal.ofReal (Real.exp (θ ⬝ᵥ (R⁻¹ • s) - (θ ⬝ᵥ W.mulVec θ) / 2))) =
      fun θ : Fin d → ℝ ↦
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (θ ⬝ᵥ (R⁻¹ • s) -
            (θ ⬝ᵥ (lam0 • 1 + W).mulVec θ) / 2)) := funext fun θ ↦ by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_pos.le,
          mul_assoc, ← Real.exp_add]
      congr 2
      have hV_eq : θ ⬝ᵥ (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + W).mulVec θ =
          lam0 * (θ ⬝ᵥ θ) + θ ⬝ᵥ W.mulVec θ := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul]
      rw [hV_eq]; ring
    rw [hcomb', lintegral_const_mul _ (by fun_prop),
        lintegral_multivariate_gaussian_laplace hPD (R⁻¹ • s),
        ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    have hquad_scale : ((R⁻¹ • s) ⬝ᵥ (lam0 • 1 + W)⁻¹.mulVec (R⁻¹ • s)) / 2 =
        (s ⬝ᵥ (lam0 • 1 + W)⁻¹.mulVec s) / (2 * R ^ 2) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [hR.ne']
    have hdet_pos : 0 < (lam0 • 1 + W).det := hPD.det_pos
    have hpref : (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.sqrt ((2 * Real.pi) ^ d / (lam0 • 1 + W).det) =
        Real.sqrt (lam0 ^ d / (lam0 • 1 + W).det) := by
      have h1 : (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) =
          Real.sqrt ((lam0 / (2 * Real.pi)) ^ d) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1; rw [div_pow]; field_simp [show (2 * Real.pi) ^ d ≠ 0 by positivity]
    rw [hquad_scale, ← mul_assoc, hpref]
  -- Define the product Laplace supermartingale `M_n = ∏_{j < m} ∫_{θ_j} Z_j(θ_j, n) dγ1(θ_j)`.
  -- Prove the supermartingale inequality by factoring `Z_mat(Θ, n) = ∏_j Z_j(Θ j, n)` and
  -- integrating against the product measure `γ = Measure.pi (fun _ : Fin m ↦ γ1)`!
  have hfact_gen (s : Fin m → Fin d → ℝ) (W0 : Matrix (Fin d) (Fin d) ℝ)
      (hPD : (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + W0).PosDef) :
      ∫⁻ Θ : Fin m → Fin d → ℝ,
          ∏ j : Fin m, ENNReal.ofReal
            (Real.exp ((Θ j ⬝ᵥ (R⁻¹ • s j)) - (Θ j ⬝ᵥ W0.mulVec (Θ j)) / 2))
          ∂(Measure.pi fun _ : Fin m ↦ γ1) =
        ∏ j : Fin m, ∫⁻ θ : Fin d → ℝ, ENNReal.ofReal
          (Real.exp ((θ ⬝ᵥ (R⁻¹ • s j)) - (θ ⬝ᵥ W0.mulVec θ) / 2)) ∂γ1 := by
    have : IsFiniteMeasure γ1 := hγ1_fin
    refine lintegral_pi_gaussian_laplace_factor
      (f := fun j θ ↦ Real.exp ((θ ⬝ᵥ (R⁻¹ • s j)) - (θ ⬝ᵥ W0.mulVec θ) / 2))
      (fun j ↦ by fun_prop)
      (fun j θ ↦ Real.exp_pos _)
      (fun j ↦ by rw [hγ1_eval (s j) W0 hPD]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure γ1 := hγ1_fin
  let γ : Measure (Fin m → Fin d → ℝ) := Measure.pi fun _ : Fin m ↦ γ1
  have hγ_sfin : SFinite γ := by dsimp [γ]; infer_instance
  let W : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω ↦ ∑ k ∈ range n, outerProd (X k ω)
  let Z : (Fin m → Fin d → ℝ) → ℕ → Ω → ℝ≥0∞ := fun Θ n ω ↦
    ENNReal.ofReal (Real.exp (∑ j : Fin m,
      ((Θ j ⬝ᵥ (R⁻¹ • S j n ω)) - (Θ j ⬝ᵥ (W n ω).mulVec (Θ j)) / 2)))
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ Θ, Z Θ n ω ∂γ
  have hS_m (j : Fin m) (n : ℕ) : Measurable[ℱ n] (S j n) :=
    Finset.measurable_sum (range n) fun k hk ↦
      ((measurable_pi_apply j).comp ((hY k).mono (ℱ.mono (mem_range.mp hk)) le_rfl)).smul
        ((hX k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl)
  have hW_entry_m (n : ℕ) (i j : Fin d) : Measurable[ℱ n] (fun ω ↦ W n ω i j) := by
    have heq : (fun ω ↦ W n ω i j) = fun ω ↦ ∑ k ∈ range n, X k ω i * X k ω j := by
      ext ω; simp [W, outerProd, Matrix.sum_apply]
    rw [heq]
    exact Finset.measurable_sum (range n) fun k hk ↦ by
      have hkm : Measurable[ℱ n] (X k) :=
        (hX k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl
      exact ((measurable_pi_apply i).comp hkm).mul ((measurable_pi_apply j).comp hkm)
  have hM_eq (n : ℕ) (ω : Ω) :
      M n ω = ENNReal.ofReal
        ((Real.sqrt (lam0 ^ d / (V n ω).det)) ^ m *
          Real.exp ((∑ j : Fin m, S j n ω ⬝ᵥ (V n ω)⁻¹.mulVec (S j n ω)) / (2 * R ^ 2))) := by
    have hprod_Z : ∀ Θ : Fin m → Fin d → ℝ,
        Z Θ n ω = ∏ j : Fin m, ENNReal.ofReal
          (Real.exp ((Θ j ⬝ᵥ (R⁻¹ • S j n ω)) - (Θ j ⬝ᵥ (W n ω).mulVec (Θ j)) / 2)) := by
      intro Θ
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    dsimp only [M, γ]
    simp_rw [hprod_Z]
    rw [hfact_gen (fun j ↦ S j n ω) (W n ω) (ridgeGram_posDef hlam0 X n ω)]
    have hVeq : lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + W n ω = V n ω := rfl
    simp_rw [hγ1_eval _ (W n ω) (ridgeGram_posDef hlam0 X n ω), hVeq]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
        Finset.sum_div]
  have hZ_joint_m (n : ℕ) :
      Measurable[Prod.instMeasurableSpace (m₁ := ℱ n) (m₂ := inferInstance)]
        (fun p : Ω × (Fin m → Fin d → ℝ) ↦ Z p.2 n p.1) := by
    let _ : MeasurableSpace Ω := ℱ n
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    have h1 : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j ⬝ᵥ (R⁻¹ • S j n p.1)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)).mul
          (measurable_const.mul ((measurable_pi_apply i).comp ((hS_m j n).comp measurable_fst)))
    have h2 :
        Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j ⬝ᵥ (W n p.1).mulVec (p.2 j)) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have ha : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
      have hb : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦
          ∑ l : Fin d, W n p.1 i l * p.2 j l) :=
        Finset.measurable_sum Finset.univ fun l _ ↦
          ((hW_entry_m n i l).comp measurable_fst).mul
            ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))
      exact ha.mul hb
    exact h1.sub (h2.div_const 2)
  have hZ_joint_mΩ (n : ℕ) : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ Z p.2 n p.1) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    have h1 : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j ⬝ᵥ (R⁻¹ • S j n p.1)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)).mul
          (measurable_const.mul
            ((measurable_pi_apply i).comp
              (((hS_m j n).mono (ℱ.le n) le_rfl).comp measurable_fst)))
    have h2 :
        Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j ⬝ᵥ (W n p.1).mulVec (p.2 j)) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have ha : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦ p.2 j i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
      have hb : Measurable (fun p : Ω × (Fin m → Fin d → ℝ) ↦
          ∑ l : Fin d, W n p.1 i l * p.2 j l) :=
        Finset.measurable_sum Finset.univ fun l _ ↦
          (((hW_entry_m n i l).mono (ℱ.le n) le_rfl).comp measurable_fst).mul
            ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))
      exact ha.mul hb
    exact h1.sub (h2.div_const 2)
  have hM_m (n : ℕ) : Measurable[ℱ n] (M n) := by
    let _ : MeasurableSpace Ω := ℱ n
    have : SFinite γ := hγ_sfin
    exact (hZ_joint_m n).lintegral_prod_right'
  have hZ_super (Θ : Fin m → Fin d → ℝ) (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, Z Θ (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z Θ n ω ∂μ := by
    let u : Ω → Fin m → ℝ := fun ω j ↦ R⁻¹ * (Θ j ⬝ᵥ X n ω)
    have hu_m : Measurable[ℱ n] u := by
      let _ : MeasurableSpace Ω := ℱ n
      exact Measurable.of_eval fun j ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (hX n)))
    obtain ⟨hint, hce⟩ := hsubG n u hu_m
    have hZn_m : Measurable[ℱ n] (Z Θ n) := by
      let _ : MeasurableSpace Ω := ℱ n
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
      have h1 : Measurable (fun ω ↦ Θ j ⬝ᵥ (R⁻¹ • S j n ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (measurable_const.mul ((measurable_pi_apply i).comp (hS_m j n)))
      have h2 : Measurable (fun ω ↦ Θ j ⬝ᵥ (W n ω).mulVec (Θ j)) := by
        simp_rw [dotProduct, Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
            (hW_entry_m n i l).mul measurable_const)
      exact h1.sub (h2.div_const 2)
    have hw_m : Measurable[ℱ n] (fun ω ↦ (∑ j : Fin m, (Θ j ⬝ᵥ X n ω) ^ 2) / 2) := by
      let _ : MeasurableSpace Ω := ℱ n
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (hX n))).pow_const 2).div_const 2
    refine lintegral_set_exp_step_le (θ := 1)
      (d := fun k ω ↦ (fun j ↦ R⁻¹ * (Θ j ⬝ᵥ X k ω)) ⬝ᵥ Y k ω)
      (w := fun k ω ↦ (∑ j : Fin m, (Θ j ⬝ᵥ X k ω) ^ 2) / 2)
      hZn_m
      (fun ω ↦ by
        dsimp only [Z, S, W]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hstep : ∀ j : Fin m,
            Θ j ⬝ᵥ (R⁻¹ • ∑ k ∈ range (n + 1), Y k ω j • X k ω) -
              (Θ j ⬝ᵥ (∑ k ∈ range (n + 1), outerProd (X k ω)).mulVec (Θ j)) / 2 =
            (Θ j ⬝ᵥ (R⁻¹ • ∑ k ∈ range n, Y k ω j • X k ω) -
              (Θ j ⬝ᵥ (∑ k ∈ range n, outerProd (X k ω)).mulVec (Θ j)) / 2) +
            ((R⁻¹ * (Θ j ⬝ᵥ X n ω)) * Y n ω j - (Θ j ⬝ᵥ X n ω) ^ 2 / 2) := fun j ↦ by
          rw [sum_range_succ, sum_range_succ, smul_add, dotProduct_add,
              Matrix.add_mulVec, dotProduct_add, dotProduct_outerProd_mulVec,
              dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
              smul_eq_mul, smul_eq_mul]
          ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
        simp only [dotProduct, one_mul])
      hw_m
      (by simpa only [one_mul] using hint)
      (by
        filter_upwards [hce] with ω hω
        have hnorm : R ^ 2 * (u ω ⬝ᵥ u ω) = ∑ j : Fin m, (Θ j ⬝ᵥ X n ω) ^ 2 := by
          change R ^ 2 * ∑ j : Fin m, u ω j * u ω j = ∑ j : Fin m, (Θ j ⬝ᵥ X n ω) ^ 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [u]
          field_simp [hR.ne']
        rw [hnorm] at hω
        simpa only [one_mul] using hω)
      hA
  have hM_super (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ := by
    have : SFinite γ := hγ_sfin
    rw [show ∫⁻ ω in A, M (n + 1) ω ∂μ = ∫⁻ Θ, ∫⁻ ω in A, Z Θ (n + 1) ω ∂μ ∂γ from
          lintegral_lintegral_swap (hZ_joint_mΩ (n + 1)).aemeasurable,
        show ∫⁻ ω in A, M n ω ∂μ = ∫⁻ Θ, ∫⁻ ω in A, Z Θ n ω ∂μ ∂γ from
          lintegral_lintegral_swap (hZ_joint_mΩ n).aemeasurable]
    exact lintegral_mono fun Θ ↦ hZ_super Θ n A hA
  have hinit : ∫⁻ ω, M 0 ω ∂μ ≤ 1 := by
    have h0 : ∀ ω, M 0 ω = 1 := fun ω ↦ by
      rw [hM_eq 0 ω]
      have hV0 : V 0 ω = lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [V, ridgeGram]
      have hdet0 : (V 0 ω).det = lam0 ^ d := by
        rw [hV0, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      simp [S, hdet0, div_self (pow_ne_zero d hlam0.ne')]
    simp [h0]
  have hville := ennreal_supermartingale_ville_real hM_m hM_super hinit (inv_pos.mpr hδ)
  rw [inv_inv] at hville
  have hsub : {ω | ∃ N,
      2 * R ^ 2 * Real.log ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ) ≤
        ∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)} ⊆
      {ω | ∃ N, ENNReal.ofReal δ⁻¹ ≤ M N ω} := by
    intro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [hM_eq N ω]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdet_pos : 0 < (V N ω).det := (ridgeGram_posDef hlam0 X N ω).det_pos
    have hsq_pos : 0 < (Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m :=
      pow_pos (Real.sqrt_pos.mpr (by positivity)) m
    have hlog : Real.log ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ) ≤
        (∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)) / (2 * R ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : (Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ ≤
        Real.exp ((∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)) / (2 * R ^ 2)) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    have hinv_sqrt : (Real.sqrt (lam0 ^ d / (V N ω).det)) ^ m =
        ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m)⁻¹ := by
      rw [← inv_pow, ← Real.sqrt_inv, inv_div]
    rw [hinv_sqrt]
    calc δ⁻¹ = ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m)⁻¹ *
            ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ) := by
            field_simp [hsq_pos.ne', hδ.ne']
      _ ≤ ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m)⁻¹ *
            Real.exp ((∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)) / (2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hsq_pos.le)
  exact (measureReal_mono hsub).trans hville

/-- **Hilbert-space subspace Abbasi-Yadkori self-normalized concentration.**
For predictable features `X_k : Ω → H` in an arbitrary (possibly infinite-dimensional) real
inner product space `H`, any finite orthonormal system `e : Fin d → H`, and unbounded
conditionally `R`-sub-Gaussian scalar noise `ξ_k`, the projected features `x_k i = ⟪e i, X_k⟫_ℝ`
satisfy the exact time-uniform Abbasi-Yadkori self-normalized inequality for all horizons `N`. -/
@[main_result, folklore]
theorem abbasi_yadkori_hilbert_subspace_bound
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    (e : Fin d → H)
    {X : ℕ → Ω → H} {ξ : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    {R : ℝ} (hR : 0 < R)
    (hsubG : ∀ k (η : Ω → ℝ), Measurable[ℱ k] η →
      Integrable (fun ω ↦ Real.exp (η ω * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (η ω * ξ k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp ((R * η ω) ^ 2 / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let x : ℕ → Ω → Fin d → ℝ := fun k ω i ↦ ⟪e i, X k ω⟫
    let S := fun n ω ↦ ∑ k ∈ range n, ξ k ω • x k ω
    let V := ridgeGram lam0 x
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ≤ δ := by
  intro x S V
  have hx : ∀ k, Measurable[ℱ k] (x k) := fun k ↦ by
    let _ : MeasurableSpace Ω := ℱ k
    exact Measurable.of_eval fun i ↦
      ((continuous_const.inner continuous_id).measurable).comp (hX k)
  exact abbasi_yadkori_vector_self_normalized hx hξ hR hsubG hlam0 hδ

end OptimizationDynamics
