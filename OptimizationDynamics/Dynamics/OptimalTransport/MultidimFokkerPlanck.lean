/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional Nonzero-Diffusion Fokker–Planck PDEs (`23.17`)

Establishes nonzero-diffusion (`ν > 0`) Fokker–Planck PDEs on `EuclideanSpace ℝ (Fin d)` in
arbitrary finite dimension `d` (extending `MultidimContinuity`), proved rigorously via
multidimensional Gaussian Stein integration by parts and `charFun` identification:

Main results (`23.17`, nonzero diffusion `ν > 0`):
- `multidim_gaussian_stein_identity`: multidimensional Gaussian integration by parts / Stein's
  identity `∫ ⟪∇ g(x₀ + σ z), z⟫ dγ_d(z) = σ ∫ Δ g(x₀ + σ z) dγ_d(z)`.
- `multidim_heat_fokker_planck`: nonzero-diffusion multidimensional heat PDE (`v = 0`, `ν > 0`)
  for arbitrary initial probability measures `μ₀`.
- `multidim_langevin_fokker_planck`: nonzero-diffusion multidimensional overdamped Langevin /
  Ornstein–Uhlenbeck Fokker–Planck PDE (`v(x) = -θ • (x - m)`, `ν > 0`) for arbitrary first-moment
  initial probability measures `μ₀`.
- `multidim_langevin_gibbs_convergence`: stationarity of the Gibbs equilibrium
  `γ_∞ = multivariateGaussian m ((ν / θ) • 1)`, flow invariance, and exact `exp(-2 θ t)`
  synchronous-coupling `W₂²` contraction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Gradient Laplacian

namespace OptimizationDynamics

section SteinIdentity

/-- 1D standard Gaussian integration by parts / Stein's identity for bounded `C¹` functions. -/
lemma gaussianReal_stein_identity {g g' : ℝ → ℝ}
    (hg_diff : ∀ x, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g')
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hg'_bdd : ∃ C', ∀ x, |g' x| ≤ C') :
    ∫ x : ℝ, g x * x ∂gaussianReal 0 1 = ∫ x : ℝ, g' x ∂gaussianReal 0 1 := by
  obtain ⟨C, hC⟩ := hg_bdd
  obtain ⟨C', hC'⟩ := hg'_bdd
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul]
  let w : ℝ → ℝ := gaussianPDFReal 0 1
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg_diff x).continuousAt
  have hw_int : Integrable w volume := integrable_gaussianPDFReal 0 1
  have hwx_int : Integrable (fun x ↦ w x * x) volume := by
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hid
    simpa [w, toReal_gaussianPDF, smul_eq_mul, mul_comm] using hid
  have hw_deriv : ∀ x, HasDerivAt w (-x * w x) x := fun x ↦ by
    have hdef : w = fun y ↦ (√(2 * Real.pi * (1 : NNReal)))⁻¹ *
        Real.exp (-(y - 0) ^ 2 / (2 * (1 : NNReal))) := by
      funext y
      dsimp only [w]
      rw [gaussianPDFReal_def]
    have h_exp : HasDerivAt (fun y ↦ Real.exp (-(y - 0) ^ 2 / (2 * (1 : NNReal))))
        (Real.exp (-(x - 0) ^ 2 / (2 * (1 : NNReal))) * (-x)) x := by
      have h_inner : HasDerivAt (fun y : ℝ ↦ -(y - 0) ^ 2 / (2 * (1 : NNReal))) (-x) x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ (y - 0) ^ 2) (2 * x) x := by
          have hs : HasDerivAt (fun y : ℝ ↦ y - 0) 1 x := (hasDerivAt_id x).sub_const 0
          convert hs.pow 2 using 1
          ring
        convert (hsq.neg.div_const (2 * ((1 : NNReal) : ℝ))) using 1
        simp; ring
      exact h_inner.exp
    rw [hdef]
    have h_mul := h_exp.const_mul (√(2 * Real.pi * (1 : NNReal)))⁻¹
    convert h_mul using 1
    dsimp only
    ring
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun x ↦ (hw_deriv x).continuousAt
  have h_ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hg_diff x) (fun x _ ↦ hw_deriv x)
    (by
      refine (hwx_int.norm.const_mul C).mono' ?_ ?_
      · exact (hg_cont.mul (continuous_id.neg.mul hw_cont)).aestronglyMeasurable
      · filter_upwards with x
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, Real.norm_eq_abs]
        calc |g x| * (|x| * |w x|) ≤ C * (|x| * |w x|) :=
              mul_le_mul_of_nonneg_right (hC x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * |w x * x| := by rw [abs_mul]; ring)
    (by
      refine (hw_int.norm.const_mul C').mono' ?_ ?_
      · exact (hg'_cont.mul hw_cont).aestronglyMeasurable
      · filter_upwards with x
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC' x) (abs_nonneg _))
    (by
      refine (hw_int.norm.const_mul C).mono' ?_ ?_
      · exact (hg_cont.mul hw_cont).aestronglyMeasurable
      · filter_upwards with x
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  have hlhs : ∫ x, w x * (g x * x) = - ∫ x, (g * fun x ↦ -x * w x) x := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [Pi.mul_apply]; ring)
  have hrhs : ∫ x, w x * g' x = ∫ x, (g' * w) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, mul_comm])
  change ∫ x, (g * fun x ↦ -x * w x) x = - ∫ x, (g' * w) x at h_ibp
  rw [hlhs, hrhs, h_ibp, neg_neg]

/-- **Multidimensional Gaussian Stein identity (`23.17`).**
For any dimension `d`, any bounded `C²` test function `g : BoundedC2Test E`, any shift `x₀ : E`,
and any noise scale `σ : ℝ`, integration against the multidimensional standard Gaussian `γ_d`
satisfies Stein's identity `∫ ⟪∇ g(x₀ + σ z), z⟫ dγ_d(z) = σ ∫ Δ g(x₀ + σ z) dγ_d(z)`.
This is the multidimensional standard `[folklore]` Stein/IBP identity proved componentwise via
Fubini reduction on `Measure.pi`. -/
@[main_result, folklore]
theorem multidim_gaussian_stein_identity {d : ℕ}
    (g : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin d), inner ℝ (gradient g (x₀ + σ • z)) z
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      σ * ∫ z : EuclideanSpace ℝ (Fin d), Δ (g : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ + σ • z)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  cases d with
  | zero =>
    have heq_l : (fun z : EuclideanSpace ℝ (Fin 0) ↦ inner ℝ (gradient g (x₀ + σ • z)) z) = 0 := by
      funext z
      rw [Subsingleton.eq_zero z, inner_zero_right]
      rfl
    have heq_r : (fun z : EuclideanSpace ℝ (Fin 0) ↦
        Δ (g : EuclideanSpace ℝ (Fin 0) → ℝ) (x₀ + σ • z)) = 0 := by
      funext z
      simp [laplacian_eq_sum_fderiv_two]
    rw [heq_l, heq_r]
    simp
  | succ n =>
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    let μpi : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have h_map : μpi.map (WithLp.toLp 2) = stdGaussian E := map_pi_eq_stdGaussian
    have h_toLp_cont : Continuous (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → E) :=
      PiLp.continuous_toLp 2 _
    have hx_norm_int : Integrable (fun x : Fin (n + 1) → ℝ ↦ ‖WithLp.toLp 2 x‖) μpi := by
      have hz_norm_int : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      rw [← h_map, integrable_map_measure continuous_norm.aestronglyMeasurable
        h_toLp_cont.measurable.aemeasurable] at hz_norm_int
      exact hz_norm_int
    have h_grad_eval : ∀ (y : E) (i : Fin (n + 1)),
        (gradient g y) i = fderiv ℝ g y (e i) := fun y i ↦ by
      rw [← inner_gradient_eq_fderiv, PiLp.inner_apply]
      simp [e, EuclideanSpace.basisFun_apply]
    have h_grad_cont : ∀ i : Fin (n + 1),
        Continuous (fun x : Fin (n + 1) → ℝ ↦
          fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i)) := fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        (g.continuous_fderiv.comp (continuous_const.add (h_toLp_cont.const_smul σ)))
    have h_grad_bdd : ∀ i : Fin (n + 1), ∀ y : E, |fderiv ℝ g y (e i)| ≤ g.bound₁ := by
      intro i y
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ g y (e i)‖ ≤ ‖fderiv ℝ g y‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g y‖ := by rw [(e.orthonormal.1 i), mul_one]
        _ ≤ g.bound₁ := g.le_bound₁ y
    have h_term_int_L : ∀ i : Fin (n + 1),
        Integrable (fun x : Fin (n + 1) → ℝ ↦
          fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i) * x i) μpi := fun i ↦ by
      refine (hx_norm_int.const_mul g.bound₁).mono'
        ((h_grad_cont i).mul (continuous_apply i)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (h_grad_bdd i _) ?_ (abs_nonneg _) g.nonneg₁
      have hxi : |(WithLp.toLp 2 x) i| ≤ ‖WithLp.toLp 2 x‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 x) i
      simpa using hxi
    have h_term_int_R : ∀ i : Fin (n + 1),
        Integrable (fun x : Fin (n + 1) → ℝ ↦
          (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i)) μpi := fun i ↦ by
      have hc : Continuous (fun x : Fin (n + 1) → ℝ ↦
          (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
          ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.comp
            (g.continuous_fderiv_two.comp (continuous_const.add (h_toLp_cont.const_smul σ))))
      refine (integrable_const g.bound₂).mono' hc.aestronglyMeasurable ?_
      filter_upwards with x
      have h1 : ‖(fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i)‖ ≤
          ‖fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)‖ * ‖e i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)‖ ≤
          ‖fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x)‖ * ‖e i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [(e.orthonormal.1 i), mul_one] at h1 h2
      exact h1.trans (h2.trans (g.le_bound₂ _))
    have h_coord : ∀ i : Fin (n + 1),
        ∫ x : Fin (n + 1) → ℝ,
            fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i) * x i ∂μpi =
          σ * ∫ x : Fin (n + 1) → ℝ,
            (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i) ∂μpi := fun i ↦ by
      let μrest : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
      let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
      have hmp : MeasurePreserving eqv ((gaussianReal 0 1).prod μrest) μpi :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i).symm
      have h_eq_L := hmp.integral_comp'
        (fun x : Fin (n + 1) → ℝ ↦ fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i) * x i)
      have h_eq_R := hmp.integral_comp'
        (fun x : Fin (n + 1) → ℝ ↦
          (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i))
      rw [← h_eq_L, ← h_eq_R]
      have h_int_L_prod : Integrable
          (fun p : ℝ × (Fin n → ℝ) ↦
            fderiv ℝ g (x₀ + σ • WithLp.toLp 2 (eqv p)) (e i) * (eqv p) i)
          ((gaussianReal 0 1).prod μrest) :=
        (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr (h_term_int_L i)
      have h_int_R_prod : Integrable
          (fun p : ℝ × (Fin n → ℝ) ↦
            (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 (eqv p)) (e i)) (e i))
          ((gaussianReal 0 1).prod μrest) :=
        (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr (h_term_int_R i)
      rw [integral_prod_symm _ h_int_L_prod, integral_prod_symm _ h_int_R_prod,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
      let y₀ : E := x₀ + σ • WithLp.toLp 2 (Fin.insertNth i 0 z')
      have h_insert_eq : ∀ t : ℝ,
          x₀ + σ • WithLp.toLp 2 (eqv (t, z')) = y₀ + (σ * t) • e i := fun t ↦ by
        apply PiLp.ext
        intro j
        have hj : eqv (t, z') j = Fin.insertNth (α := fun _ ↦ ℝ) i t z' j := rfl
        dsimp only [y₀]
        rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only
        rw [hj]
        have he_eval : ∀ k : Fin (n + 1), (e i).ofLp k = if k = i then (1 : ℝ) else 0 := fun k ↦ by
          change (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i).ofLp k = _
          rw [EuclideanSpace.basisFun_apply]
          exact PiLp.single_apply 2 ℝ i 1 k
        rw [he_eval j]
        by_cases hji : j = i
        · subst hji
          simp [Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          simp [Fin.succAbove_ne]
      have h_eval_t : ∀ t : ℝ, (eqv (t, z')) i = t := fun t ↦ by
        change Fin.insertNth (α := fun _ ↦ ℝ) i t z' i = t
        simp
      simp_rw [h_insert_eq, h_eval_t]
      let g_line : ℝ → ℝ := fun t ↦ fderiv ℝ g (y₀ + (σ * t) • e i) (e i)
      let g'_line : ℝ → ℝ := fun t ↦
        σ * (fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i) (e i)) (e i)
      have hg_diff : ∀ t : ℝ, HasDerivAt g_line (g'_line t) t := fun t ↦ by
        have h_pos : HasDerivAt (fun τ ↦ y₀ + (σ * τ) • e i) (σ • e i) t := by
          have h1 : HasDerivAt (fun τ ↦ σ * τ) σ t := by
            simpa using (hasDerivAt_id t).const_mul σ
          have h2 := (hasDerivAt_const t y₀).add (h1.smul_const (e i))
          rw [zero_add] at h2
          exact h2
        have h_comp := (g.differentiable_fderiv (y₀ + (σ * t) • e i)).hasFDerivAt.comp_hasDerivAt
          t h_pos
        have h_app := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp_hasDerivAt t h_comp
        change HasDerivAt g_line (σ * (fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i) (e i)) (e i)) t
        simpa [Function.comp_def, g_line, map_smul, smul_eq_mul] using h_app
      have hg'_cont : Continuous g'_line :=
        continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
          ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.comp
            (g.continuous_fderiv_two.comp
              (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)))))
      have hg_bdd : ∃ C, ∀ t, |g_line t| ≤ C := ⟨g.bound₁, fun t ↦ h_grad_bdd i _⟩
      have hg'_bdd : ∃ C', ∀ t, |g'_line t| ≤ C' := ⟨|σ| * g.bound₂, fun t ↦ by
        dsimp only [g'_line]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hbi : ‖e i‖ = 1 := e.orthonormal.1 i
        have h1 : |(fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i) (e i)) (e i)| ≤
            ‖fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i) (e i)‖ * 1 := by
          rw [← hbi, ← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i) (e i)‖ ≤
            ‖fderiv ℝ (fderiv ℝ g) (y₀ + (σ * t) • e i)‖ * 1 := by
          rw [← hbi]
          exact ContinuousLinearMap.le_opNorm _ _
        rw [mul_one] at h1 h2
        exact h1.trans (h2.trans (g.le_bound₂ _))⟩
      simpa [g_line, g'_line, integral_const_mul] using
        gaussianReal_stein_identity hg_diff hg'_cont hg_bdd hg'_bdd
    have h_lhs : ∫ z : E, inner ℝ (gradient g (x₀ + σ • z)) z ∂stdGaussian E =
        ∑ i : Fin (n + 1), ∫ x : Fin (n + 1) → ℝ,
          fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i) * x i ∂μpi := by
      have h_cont_L : Continuous (fun z : E ↦ inner ℝ (gradient g (x₀ + σ • z)) z) := by
        have heq : (fun z : E ↦ inner ℝ (gradient g (x₀ + σ • z)) z) =
            fun z : E ↦ fderiv ℝ g (x₀ + σ • z) z :=
          funext fun z ↦ inner_gradient_eq_fderiv g (x₀ + σ • z) z
        rw [heq]
        exact (g.continuous_fderiv.comp
          (continuous_const.add (continuous_id.const_smul σ))).clm_apply continuous_id
      rw [← h_map, integral_map h_toLp_cont.measurable.aemeasurable h_cont_L.aestronglyMeasurable]
      have h_sum_fn : (fun x : Fin (n + 1) → ℝ ↦
            inner ℝ (gradient g (x₀ + σ • WithLp.toLp 2 x)) (WithLp.toLp 2 x)) =
          fun x ↦ ∑ i : Fin (n + 1), fderiv ℝ g (x₀ + σ • WithLp.toLp 2 x) (e i) * x i := by
        funext x
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [h_grad_eval, mul_comm]
      change ∫ x, inner ℝ (gradient g (x₀ + σ • WithLp.toLp 2 x)) (WithLp.toLp 2 x) ∂μpi = _
      rw [h_sum_fn, integral_finsetSum _ fun i _ ↦ h_term_int_L i]
    have h_rhs : σ * ∫ z : E, Δ (g : E → ℝ) (x₀ + σ • z) ∂stdGaussian E =
        ∑ i : Fin (n + 1), σ * ∫ x : Fin (n + 1) → ℝ,
          (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i) ∂μpi := by
      have h_cont_R : Continuous (fun z : E ↦ Δ (g : E → ℝ) (x₀ + σ • z)) :=
        g.continuous_laplacian.comp (continuous_const.add (continuous_id.const_smul σ))
      rw [← h_map, integral_map h_toLp_cont.measurable.aemeasurable h_cont_R.aestronglyMeasurable]
      have h_sum_fn : (fun x : Fin (n + 1) → ℝ ↦ Δ (g : E → ℝ) (x₀ + σ • WithLp.toLp 2 x)) =
          fun x ↦ ∑ i : Fin (n + 1),
            (fderiv ℝ (fderiv ℝ g) (x₀ + σ • WithLp.toLp 2 x) (e i)) (e i) :=
        funext fun x ↦ laplacian_eq_sum_fderiv_two g (x₀ + σ • WithLp.toLp 2 x)
      change σ * ∫ x, Δ (g : E → ℝ) (x₀ + σ • WithLp.toLp 2 x) ∂μpi = _
      rw [h_sum_fn, integral_finsetSum _ fun i _ ↦ h_term_int_R i, Finset.mul_sum]
    rw [h_lhs, h_rhs]
    exact Finset.sum_congr rfl fun i _ ↦ h_coord i

end SteinIdentity

section GaussianKernelFlows

/-- General Gaussian-convolved stochastic flow `(μ₀ × γ_d)_# ((x₀, z) ↦ a(t, x₀) + σ(t) z)`. -/
def gaussianKernelFlow {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (a : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ t, Measurable (a t)) (σ : ℝ → ℝ) (t : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ a t p.1 + σ t • p.2),
    (Measure.isProbabilityMeasure_map_iff
      (((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))).aemeasurable).mpr
      inferInstance⟩

@[simp]
lemma coe_gaussianKernelFlow {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (a : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ t, Measurable (a t)) (σ : ℝ → ℝ) (t : ℝ) :
    (gaussianKernelFlow μ₀ a ha σ t : Measure (EuclideanSpace ℝ (Fin d))) =
      ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ a t p.1 + σ t • p.2) := rfl

lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have heq : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [heq]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hc

lemma dotProduct_smul_one_mulVec {d : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    dotProduct ξ.ofLp ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ.ofLp) = c * ‖ξ‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- `gaussianKernelFlow` coincides with the Markov-kernel convolution
`μ₀.bind (fun x₀ ↦ multivariateGaussian (a t x₀) ((σ t ^ 2) • 1))`. -/
theorem gaussianKernelFlow_eq_bind_multivariateGaussian {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (a : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ t, Measurable (a t)) (σ : ℝ → ℝ) (t : ℝ) :
    (gaussianKernelFlow μ₀ a ha σ t : Measure (EuclideanSpace ℝ (Fin d))) =
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).bind
        (fun x₀ ↦ multivariateGaussian (a t x₀)
          (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let K : E → Measure E := fun x₀ ↦
    multivariateGaussian (a t x₀) (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hK_meas : Measurable K :=
    measurable_multivariateGaussian.comp ((ha t).prodMk measurable_const)
  have hK_prob : ∀ x₀, IsProbabilityMeasure (K x₀) := fun _ ↦ by
    dsimp only [K, multivariateGaussian]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmap_meas : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
    ((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
  have h_kernel_eq : ∀ x₀ : E,
      (stdGaussian E).map (fun z : E ↦ a t x₀ + σ t • z) = K x₀ := fun x₀ ↦ by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have h_split : (fun z : E ↦ Complex.exp ((inner ℝ (a t x₀ + σ t • z) ξ : ℂ) * Complex.I)) =
        fun z ↦ Complex.exp ((inner ℝ (a t x₀) ξ : ℂ) * Complex.I) *
          Complex.exp ((inner ℝ z (σ t • ξ) : ℂ) * Complex.I) := by
      funext z
      rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [h_split, integral_const_mul, ← charFun_apply, charFun_stdGaussian]
    dsimp only [K]
    rw [charFun_multivariateGaussian (posSemidef_smul_one (sq_nonneg (σ t))),
      real_inner_comm ξ (a t x₀), ← Complex.exp_add]
    change Complex.exp _ = Complex.exp
      ((inner ℝ ξ (a t x₀) : ℂ) * Complex.I -
        ((dotProduct ξ.ofLp
          (Matrix.mulVec (σ t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ξ.ofLp) : ℝ) : ℂ) / 2)
    rw [dotProduct_smul_one_mulVec, norm_smul, Real.norm_eq_abs]
    have hsq : ((|σ t| * ‖ξ‖ : ℝ) : ℂ) ^ 2 = ((σ t ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by rw [mul_pow, sq_abs])
    rw [hsq]
    push_cast
    congr 1
    ring
  ext s hs
  rw [coe_gaussianKernelFlow, Measure.map_apply hmap_meas hs,
    Measure.bind_apply hs hK_meas.aemeasurable, Measure.prod_apply (hs.preimage hmap_meas)]
  refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  rw [← h_kernel_eq x₀, Measure.map_apply (by fun_prop) hs]
  rfl

lemma hasDerivAt_integral_gaussianKernelFlow {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (a a' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ t, Measurable (a t)) (σ σ' : ℝ → ℝ)
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb_int : Integrable b (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (M : ℝ)
    (ha_deriv : ∀ r ∈ s, ∀ x₀, HasDerivAt (fun τ ↦ a τ x₀) (a' r x₀) r)
    (ha'_meas : Measurable (a' t))
    (ha'_bound : ∀ r ∈ s, ∀ x₀, ‖a' r x₀‖ ≤ b x₀)
    (hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r)
    (hσ'_bound : ∀ r ∈ s, |σ' r| ≤ M)
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    HasDerivAt
      (fun r ↦ ∫ y, φ y ∂(gaussianKernelFlow μ₀ a ha σ r :
        Measure (EuclideanSpace ℝ (Fin d))))
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2)
        ∂((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))) t := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let μprod : Measure (E × E) := μ0.prod (stdGaussian E)
  have hmap_meas : ∀ r, Measurable (fun p : E × E ↦ a r p.1 + σ r • p.2) := fun r ↦
    ((ha r).comp measurable_fst).add (measurable_snd.const_smul (σ r))
  have h_lhs : (fun r ↦ ∫ y, φ y ∂(gaussianKernelFlow μ₀ a ha σ r : Measure E)) =
      fun r ↦ ∫ p : E × E, φ (a r p.1 + σ r • p.2) ∂μprod := by
    funext r
    rw [coe_gaussianKernelFlow, integral_map (hmap_meas r).aemeasurable
      φ.continuous.aestronglyMeasurable]
  rw [h_lhs]
  have h_ae_deriv : ∀ᵐ p ∂μprod, ∀ r ∈ s,
      HasDerivAt (fun τ ↦ φ (a τ p.1 + σ τ • p.2))
        (inner ℝ (gradient φ (a r p.1 + σ r • p.2)) (a' r p.1 + σ' r • p.2)) r := by
    refine ae_of_all _ fun p r hr ↦ ?_
    have h_pos : HasDerivAt (fun τ ↦ a τ p.1 + σ τ • p.2) (a' r p.1 + σ' r • p.2) r :=
      (ha_deriv r hr p.1).add ((hσ_deriv r hr).smul_const p.2)
    have hfd := (φ.differentiable (a r p.1 + σ r • p.2)).hasFDerivAt.comp_hasDerivAt r h_pos
    rwa [← inner_gradient_eq_fderiv] at hfd
  have h_ae_bound : ∀ᵐ p ∂μprod, ∀ r ∈ s,
      ‖inner ℝ (gradient φ (a r p.1 + σ r • p.2)) (a' r p.1 + σ' r • p.2)‖ ≤
        φ.bound₁ * (b p.1 + M * ‖p.2‖) := by
    refine ae_of_all _ fun p r hr ↦ ?_
    rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ (a r p.1 + σ r • p.2) (a' r p.1 + σ' r • p.2)‖
        ≤ ‖fderiv ℝ φ (a r p.1 + σ r • p.2)‖ * ‖a' r p.1 + σ' r • p.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ φ.bound₁ * (‖a' r p.1‖ + ‖σ' r • p.2‖) :=
          mul_le_mul (φ.le_bound₁ _) (norm_add_le _ _) (norm_nonneg _) φ.nonneg₁
      _ ≤ φ.bound₁ * (b p.1 + M * ‖p.2‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (ha'_bound r hr p.1) ?_) φ.nonneg₁
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hσ'_bound r hr) (norm_nonneg _)
  have hb_prod : Integrable (fun p : E × E ↦ φ.bound₁ * (b p.1 + M * ‖p.2‖)) μprod := by
    have hz : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
      (IsGaussian.integrable_id (μ := stdGaussian E)).norm
    exact ((hb_int.comp_fst (ν := stdGaussian E)).add
      ((hz.comp_snd (μ := μ0)).const_mul M)).const_mul φ.bound₁
  have h_meas_F : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun p : E × E ↦ φ (a r p.1 + σ r • p.2)) μprod :=
    Filter.Eventually.of_forall fun r ↦
      (φ.continuous.measurable.comp (hmap_meas r)).aestronglyMeasurable
  have h_int_F : Integrable (fun p : E × E ↦ φ (a t p.1 + σ t • p.2)) μprod := by
    refine (integrable_const φ.bound₀).mono'
      (φ.continuous.measurable.comp (hmap_meas t)).aestronglyMeasurable ?_
    filter_upwards with p
    simpa [Real.norm_eq_abs] using φ.le_bound₀ (a t p.1 + σ t • p.2)
  have h_grad_meas : Measurable (gradient (φ : E → ℝ)) :=
    (continuous_gradient_of_boundedC2Test φ).measurable
  have hm_dir : Measurable (fun p : E × E ↦ a' t p.1 + σ' t • p.2) :=
    (ha'_meas.comp measurable_fst).add (measurable_snd.const_smul (σ' t))
  have h_meas_F' : AEStronglyMeasurable
      (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2))
      μprod :=
    (continuous_inner.measurable.comp
      ((h_grad_meas.comp (hmap_meas t)).prodMk hm_dir)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas_F h_int_F h_meas_F'
    h_ae_bound hb_prod h_ae_deriv).2

end GaussianKernelFlows

section MultidimHeatPDE

/-- Multidimensional heat flow `μ_t = (μ₀ × γ_d)_# ((x₀, z) ↦ x₀ + √(2 ν t) z)`. -/
def heatFlow {d : ℕ} (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν t : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  gaussianKernelFlow μ₀ (fun _ x₀ ↦ x₀) (fun _ ↦ measurable_id)
    (fun s ↦ Real.sqrt (2 * ν * s)) t

@[simp]
lemma heatFlow_zero {d : ℕ} (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (ν : ℝ) :
    heatFlow μ₀ ν 0 = μ₀ := by
  apply Subtype.ext
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + Real.sqrt (2 * ν * 0) • p.2) = Prod.fst := by
    funext p
    simp
  change (heatFlow μ₀ ν 0 : Measure (EuclideanSpace ℝ (Fin d))) =
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
  rw [heatFlow, coe_gaussianKernelFlow, heq, Measure.map_fst_prod]
  simp [measure_univ]

lemma heatFlow_eq_bind_multivariateGaussian {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    (heatFlow μ₀ ν t : Measure (EuclideanSpace ℝ (Fin d))) =
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).bind
        (fun x₀ ↦ multivariateGaussian x₀ ((2 * ν * t) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hsq : Real.sqrt (2 * ν * t) ^ 2 = 2 * ν * t :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hν) ht)
  simpa [heatFlow, hsq] using
    gaussianKernelFlow_eq_bind_multivariateGaussian μ₀ (fun _ x₀ ↦ x₀)
      (fun _ ↦ measurable_id) (fun s ↦ Real.sqrt (2 * ν * s)) t

/-- **Multidimensional heat Fokker–Planck PDE (`23.17`, nonzero diffusion `ν > 0`).**
In arbitrary dimension `d`, for any diffusivity `ν > 0` and any initial probability measure `μ₀`,
the Gaussian convolution flow `heatFlow μ₀ ν t = μ₀ * N(0, 2 ν t I_d)` satisfies `μ_0 = μ₀` and
the weak-form heat PDE `d/dt ∫ φ dμ_t = ν ∫ Δ φ dμ_t` (`IsWeakFokkerPlanck μ 0 ν (Ioi 0)`) on all
`BoundedC2Test` functions (including Schwartz and compactly supported `C²` test functions). This
differs from the variational JKO formulation of `[jordan1998]` by proving the multidimensional
heat PDE directly on the explicit Gaussian convolution flow via Stein integration by parts. -/
@[main_result, cite jordan1998 "Multidimensional heat equation as Fokker-Planck PDE"
  (relation := adapted)]
theorem multidim_heat_fokker_planck {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ν : ℝ} (hν : 0 < ν) :
    heatFlow μ₀ ν 0 = μ₀ ∧
      IsWeakFokkerPlanck (heatFlow μ₀ ν) (fun _ _ ↦ 0) ν (Set.Ioi 0) := by
  refine ⟨heatFlow_zero μ₀ ν, fun φ t ht ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let σ : ℝ → ℝ := fun r ↦ Real.sqrt (2 * ν * r)
  let σ' : ℝ → ℝ := fun r ↦ ν / Real.sqrt (2 * ν * r)
  have h_fp_eq : fpGenerator (fun _ _ ↦ (0 : E)) ν φ t = fun x ↦ ν * Δ (φ : E → ℝ) x := by
    funext x
    simp [fpGenerator]
  have h_int_fp : Integrable (fun x ↦ fpGenerator (fun _ _ ↦ (0 : E)) ν φ t x)
      (heatFlow μ₀ ν t : Measure E) := by
    rw [h_fp_eq]
    exact (φ.integrable_laplacian (heatFlow μ₀ ν t : Measure E)).const_mul ν
  refine ⟨h_int_fp, ?_⟩
  have ht_pos : 0 < t := ht
  let s : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have hs_mem : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    have h2νr_pos : 0 < 2 * ν * r := mul_pos (mul_pos (by norm_num) hν) hr_pos
    have h_inner : HasDerivAt (fun τ ↦ 2 * ν * τ) (2 * ν) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * ν)
    convert h_inner.sqrt h2νr_pos.ne' using 1
    dsimp only [σ']
    ring
  let M : ℝ := ν / Real.sqrt (ν * t)
  have hσ'_bound : ∀ r ∈ s, |σ' r| ≤ M := fun r hr ↦ by
    have h_low : ν * t < 2 * ν * r := by nlinarith [hr.1, hν]
    have h_sqrt_pos : 0 < Real.sqrt (ν * t) := Real.sqrt_pos.mpr (mul_pos hν ht_pos)
    have h_sqrt_le : Real.sqrt (ν * t) ≤ Real.sqrt (2 * ν * r) := Real.sqrt_le_sqrt h_low.le
    rw [abs_of_nonneg (div_nonneg hν.le (Real.sqrt_nonneg _))]
    exact div_le_div_of_nonneg_left hν.le h_sqrt_pos h_sqrt_le
  have h_hd := hasDerivAt_integral_gaussianKernelFlow μ₀ (fun _ x₀ ↦ x₀) (fun _ _ ↦ 0)
    (fun _ ↦ measurable_id) σ σ' hs_mem (fun _ ↦ 0) (integrable_zero _ _ _) M
    (fun r _ x₀ ↦ hasDerivAt_const r x₀) measurable_const
    (fun _ _ _ ↦ by simp) hσ_deriv hσ'_bound φ
  have h_deriv_rhs :
      (∫ p : E × E, inner ℝ (gradient φ (p.1 + σ t • p.2)) ((0 : E) + σ' t • p.2)
        ∂(μ0.prod (stdGaussian E))) =
      ∫ x : E, fpGenerator (fun _ _ ↦ (0 : E)) ν φ t x ∂(heatFlow μ₀ ν t : Measure E) := by
    have h_grad_meas : Measurable (gradient (φ : E → ℝ)) :=
      (continuous_gradient_of_boundedC2Test φ).measurable
    have hm : Measurable (fun p : E × E ↦ p.1 + σ t • p.2) :=
      measurable_fst.add (measurable_snd.const_smul (σ t))
    have hint_prod : Integrable
        (fun p : E × E ↦ inner ℝ (gradient φ (p.1 + σ t • p.2)) (σ' t • p.2))
        (μ0.prod (stdGaussian E)) := by
      have hz : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      refine ((hz.comp_snd (μ := μ0)).const_mul (φ.bound₁ * |σ' t|)).mono' ?_ ?_
      · exact (continuous_inner.measurable.comp
          ((h_grad_meas.comp hm).prodMk (measurable_snd.const_smul (σ' t)))).aestronglyMeasurable
      · filter_upwards with p
        rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ φ (p.1 + σ t • p.2) (σ' t • p.2)‖
            ≤ ‖fderiv ℝ φ (p.1 + σ t • p.2)‖ * ‖σ' t • p.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ φ.bound₁ * (|σ' t| * ‖p.2‖) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (φ.le_bound₁ _)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ = φ.bound₁ * |σ' t| * ‖p.2‖ := by ring
    simp_rw [zero_add]
    have h_stein : ∀ x₀ : E,
        (∫ z : E, inner ℝ (gradient φ (x₀ + σ t • z)) (σ' t • z) ∂stdGaussian E) =
          ν * ∫ z : E, Δ (φ : E → ℝ) (x₀ + σ t • z) ∂stdGaussian E := fun x₀ ↦ by
      have h_inner_pull : ∀ z : E,
          inner ℝ (gradient φ (x₀ + σ t • z)) (σ' t • z) =
            σ' t * inner ℝ (gradient φ (x₀ + σ t • z)) z := fun z ↦
        real_inner_smul_right _ _ _
      simp_rw [h_inner_pull]
      simp_rw [integral_const_mul]
      rw [multidim_gaussian_stein_identity φ x₀ (σ t)]
      have h_cancel : σ' t * σ t = ν := by
        have h2νt_pos : 0 < 2 * ν * t := mul_pos (mul_pos (by norm_num) hν) ht_pos
        dsimp only [σ, σ']
        rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2νt_pos)]
      rw [← mul_assoc, h_cancel]
    have h_prod_outer : (∫ p : E × E, inner ℝ (gradient φ (p.1 + σ t • p.2)) (σ' t • p.2)
          ∂(μ0.prod (stdGaussian E))) =
        ∫ x₀ : E, ν * ∫ z : E, Δ (φ : E → ℝ) (x₀ + σ t • z) ∂stdGaussian E ∂μ0 := by
      rw [integral_prod _ hint_prod]
      refine integral_congr_ae (ae_of_all _ fun x₀ ↦ h_stein x₀)
    rw [h_prod_outer]
    have h_lap_int : Integrable (fun p : E × E ↦ Δ (φ : E → ℝ) (p.1 + σ t • p.2))
        (μ0.prod (stdGaussian E)) := by
      refine (integrable_const ((d : ℝ) * φ.bound₂)).mono'
        (φ.continuous_laplacian.measurable.comp hm).aestronglyMeasurable ?_
      filter_upwards with p
      exact φ.norm_laplacian_le _
    have h_lap_prod : (∫ x₀ : E, ν * ∫ z : E, Δ (φ : E → ℝ) (x₀ + σ t • z) ∂stdGaussian E ∂μ0) =
        ∫ p : E × E, ν * Δ (φ : E → ℝ) (p.1 + σ t • p.2) ∂(μ0.prod (stdGaussian E)) := by
      rw [integral_prod _ (h_lap_int.const_mul ν)]
      refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
      simp_rw [integral_const_mul]
    rw [h_lap_prod]
    have heq_push : ∫ p : E × E, ν * Δ (φ : E → ℝ) (p.1 + σ t • p.2)
          ∂(μ0.prod (stdGaussian E)) =
        ∫ x : E, ν * Δ (φ : E → ℝ) x ∂(heatFlow μ₀ ν t : Measure E) := by
      symm
      change ∫ x : E, ν * Δ (φ : E → ℝ) x ∂((μ0.prod (stdGaussian E)).map
        (fun p : E × E ↦ p.1 + σ t • p.2)) = _
      rw [integral_map (f := fun x : E ↦ ν * Δ (φ : E → ℝ) x) hm.aemeasurable
        (continuous_const.mul φ.continuous_laplacian).aestronglyMeasurable]
    rw [heq_push, h_fp_eq]
  change HasDerivAt (fun s ↦ ∫ x, φ x ∂(heatFlow μ₀ ν s : Measure E))
    (∫ x, fpGenerator (fun _ _ ↦ (0 : E)) ν φ t x ∂(heatFlow μ₀ ν t : Measure E)) t
  rw [← h_deriv_rhs]
  exact h_hd

end MultidimHeatPDE

section MultidimLangevinPDE

/-- Multidimensional Ornstein–Uhlenbeck / overdamped Langevin flow centered at `m` with
restoring rate `θ` and diffusivity `ν`:
`x₀ ↦ m + exp(-θ t) • (x₀ - m) + √((ν/θ)(1 - exp(-2 θ t))) • z`. -/
def ouFlow {d : ℕ} (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d)) (θ ν t : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  gaussianKernelFlow μ₀
    (fun s x₀ ↦ m + Real.exp (-θ * s) • (x₀ - m))
    (fun s ↦ measurable_const.add ((measurable_id.sub_const m).const_smul (Real.exp (-θ * s))))
    (fun s ↦ Real.sqrt ((ν / θ) * (1 - Real.exp (-2 * θ * s)))) t

@[simp]
lemma ouFlow_zero {d : ℕ} (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d)) (θ ν : ℝ) :
    ouFlow μ₀ m θ ν 0 = μ₀ := by
  apply Subtype.ext
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (m + Real.exp (-θ * 0) • (p.1 - m)) +
        Real.sqrt ((ν / θ) * (1 - Real.exp (-2 * θ * 0))) • p.2) = Prod.fst := by
    funext p
    simp
  change (ouFlow μ₀ m θ ν 0 : Measure (EuclideanSpace ℝ (Fin d))) =
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
  rw [ouFlow, coe_gaussianKernelFlow, heq, Measure.map_fst_prod]
  simp [measure_univ]

private lemma integrable_fpGenerator_linear_drift {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (m : EuclideanSpace ℝ (Fin d)) {θ ν : ℝ} (hθ : 0 < θ)
    (h_mom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ)
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Integrable (fun x ↦ fpGenerator (fun _ y ↦ -θ • (y - m)) ν φ t x) μ := by
  have hv_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (gradient φ y) (-θ • (y - m))) μ := by
    refine ((h_mom.add (integrable_const ‖m‖)).const_mul (φ.bound₁ * θ)).mono' ?_ ?_
    · have heq : (fun y ↦ inner ℝ (gradient φ y) (-θ • (y - m))) =
          fun y ↦ fderiv ℝ φ y (-θ • (y - m)) :=
        funext fun y ↦ inner_gradient_eq_fderiv φ y _
      rw [heq]
      exact (φ.continuous_fderiv.clm_apply
        ((continuous_id.sub continuous_const).const_smul (-θ))).aestronglyMeasurable
    · filter_upwards with y
      rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ φ y (-θ • (y - m))‖
          ≤ ‖fderiv ℝ φ y‖ * ‖-θ • (y - m)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ φ.bound₁ * (θ * (‖y‖ + ‖m‖)) := by
            refine mul_le_mul (φ.le_bound₁ _) ?_ (norm_nonneg _) φ.nonneg₁
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ]
            exact mul_le_mul_of_nonneg_left (norm_sub_le y m) hθ.le
        _ = φ.bound₁ * θ * (‖y‖ + ‖m‖) := by ring
  exact hv_int.add ((φ.integrable_laplacian μ).const_mul ν)

/-- **Multidimensional overdamped Langevin / Ornstein–Uhlenbeck Fokker–Planck PDE (`23.17`).**
In arbitrary dimension `d`, for any restoring rate `θ > 0`, diffusivity `ν > 0`, mean `m : E`,
and any initial probability measure `μ₀` with finite first moment `Integrable ‖·‖ μ₀`, the
Ornstein–Uhlenbeck Gaussian convolution flow `ouFlow μ₀ m θ ν` satisfies `μ_0 = μ₀` and the
weak-form Fokker–Planck PDE
`d/dt ∫ φ dμ_t = ∫ (⟪∇ φ(x), -θ • (x - m)⟫ + ν Δ φ(x)) dμ_t`
on `(0, ∞)` for all `BoundedC2Test` functions. This differs from the JKO variational scheme of
`[jordan1998]` by directly verifying the weak PDE on the explicit `d`-dimensional Ornstein–Uhlenbeck
Gaussian flow using multidimensional Stein integration by parts. -/
@[main_result, cite jordan1998 "Multidimensional overdamped Langevin Fokker-Planck PDE"
  (relation := adapted)]
theorem multidim_langevin_fokker_planck {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d)) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν)
    (hμ₀_mom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) :
    ouFlow μ₀ m θ ν 0 = μ₀ ∧
      IsWeakFokkerPlanck (ouFlow μ₀ m θ ν) (fun _ x ↦ -θ • (x - m)) ν (Set.Ioi 0) := by
  refine ⟨ouFlow_zero μ₀ m θ ν, fun φ t ht ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let v : ℝ → E → E := fun _ x ↦ -θ • (x - m)
  let a : ℝ → E → E := fun r x₀ ↦ m + Real.exp (-θ * r) • (x₀ - m)
  let a' : ℝ → E → E := fun r x₀ ↦ (-θ * Real.exp (-θ * r)) • (x₀ - m)
  let σ : ℝ → ℝ := fun r ↦ Real.sqrt ((ν / θ) * (1 - Real.exp (-2 * θ * r)))
  let σ' : ℝ → ℝ := fun r ↦ (ν * Real.exp (-2 * θ * r)) / σ r
  have ha_meas : ∀ r, Measurable (a r) := fun r ↦
    measurable_const.add ((measurable_id.sub_const m).const_smul (Real.exp (-θ * r)))
  have h_mom_sub : Integrable (fun x₀ : E ↦ ‖x₀ - m‖) μ0 := by
    refine (hμ₀_mom.add (integrable_const ‖m‖)).mono'
      (continuous_id.sub continuous_const).norm.aestronglyMeasurable ?_
    filter_upwards with x₀
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_sub_le x₀ m
  have h_norm_int_flow : Integrable (fun y : E ↦ ‖y‖) (ouFlow μ₀ m θ ν t : Measure E) := by
    have hmap_meas : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
      ((ha_meas t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
    rw [ouFlow, coe_gaussianKernelFlow, integrable_map_measure continuous_norm.aestronglyMeasurable
      hmap_meas.aemeasurable]
    have hz : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
      (IsGaussian.integrable_id (μ := stdGaussian E)).norm
    refine (((integrable_const ‖m‖).add
        ((h_mom_sub.comp_fst (ν := stdGaussian E)).const_mul (Real.exp (-θ * t)))).add
        ((hz.comp_snd (μ := μ0)).const_mul |σ t|)).mono' ?_ ?_
    · exact (continuous_norm.comp ((continuous_const.add
        ((continuous_fst.sub continuous_const).const_smul (Real.exp (-θ * t)))).add
        (continuous_snd.const_smul (σ t)))).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
      calc ‖a t p.1 + σ t • p.2‖
          ≤ ‖m + Real.exp (-θ * t) • (p.1 - m)‖ + ‖σ t • p.2‖ := norm_add_le _ _
        _ ≤ (‖m‖ + Real.exp (-θ * t) * ‖p.1 - m‖) + |σ t| * ‖p.2‖ := by
            refine add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs])
            calc ‖m + Real.exp (-θ * t) • (p.1 - m)‖
                ≤ ‖m‖ + ‖Real.exp (-θ * t) • (p.1 - m)‖ := norm_add_le _ _
              _ = ‖m‖ + Real.exp (-θ * t) * ‖p.1 - m‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h_int_fp : Integrable (fun x : E ↦ fpGenerator v ν φ t x)
      (ouFlow μ₀ m θ ν t : Measure E) :=
    integrable_fpGenerator_linear_drift (ouFlow μ₀ m θ ν t : Measure E) m hθ h_norm_int_flow φ t
  refine ⟨h_int_fp, ?_⟩
  have ht_pos : 0 < t := ht
  let s : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have hs_mem : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h_arg_pos : ∀ r > 0, 0 < (ν / θ) * (1 - Real.exp (-2 * θ * r)) := fun r hr ↦
    mul_pos (div_pos hν hθ) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have h_arg_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
      (ν / θ) * (1 - Real.exp (-2 * θ * r₁)) ≤ (ν / θ) * (1 - Real.exp (-2 * θ * r₂)) :=
    fun hle ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) (div_nonneg hν.le hθ.le)
  have ha_deriv : ∀ r ∈ s, ∀ x₀ : E, HasDerivAt (fun τ ↦ a τ x₀) (a' r x₀) r := fun r _ x₀ ↦ by
    have h1 : HasDerivAt (fun τ ↦ -θ * τ) (-θ) r := by
      simpa using (hasDerivAt_id r).const_mul (-θ)
    convert (h1.exp.smul_const (x₀ - m)).const_add m using 1
    dsimp only [a']
    ring_nf
  have ha'_bound : ∀ r ∈ s, ∀ x₀ : E, ‖a' r x₀‖ ≤ θ * ‖x₀ - m‖ := fun r hr x₀ ↦ by
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    have hexp_le : Real.exp (-θ * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [a']
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hθ,
      abs_of_pos (Real.exp_pos _)]
    calc θ * Real.exp (-θ * r) * ‖x₀ - m‖ ≤ θ * 1 * ‖x₀ - m‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hθ.le) (norm_nonneg _)
      _ = θ * ‖x₀ - m‖ := by ring
  have hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    have h1 : HasDerivAt (fun τ ↦ -2 * θ * τ) (-2 * θ) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 * θ)
    have h2 : HasDerivAt (fun τ ↦ (ν / θ) * (1 - Real.exp (-2 * θ * τ)))
        ((ν / θ) * (-(Real.exp (-2 * θ * r) * (-2 * θ)))) r := by
      simpa using ((hasDerivAt_const r (1 : ℝ)).sub h1.exp).const_mul (ν / θ)
    have h_inner_eq : (ν / θ) * (-(Real.exp (-2 * θ * r) * (-2 * θ))) =
        2 * ν * Real.exp (-2 * θ * r) := by
      field_simp [hθ.ne']
    rw [h_inner_eq] at h2
    convert h2.sqrt (h_arg_pos r hr_pos).ne' using 1
    dsimp only [σ, σ']
    ring
  let M : ℝ := ν / σ (t / 2)
  have hσ'_bound : ∀ r ∈ s, |σ' r| ≤ M := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    have h_s_pos : 0 < σ (t / 2) := Real.sqrt_pos.mpr (h_arg_pos (t / 2) (by positivity))
    have h_s_le : σ (t / 2) ≤ σ r := Real.sqrt_le_sqrt (h_arg_mono hr.1.le)
    have hexp_le : Real.exp (-2 * θ * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hν.le (Real.exp_pos _).le) (Real.sqrt_nonneg _))]
    calc (ν * Real.exp (-2 * θ * r)) / σ r
        ≤ (ν * 1) / σ r := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hν.le) (Real.sqrt_nonneg _)
      _ = ν / σ r := by rw [mul_one]
      _ ≤ ν / σ (t / 2) := div_le_div_of_nonneg_left hν.le h_s_pos h_s_le
  have h_hd := hasDerivAt_integral_gaussianKernelFlow μ₀ a a' ha_meas σ σ' hs_mem
    (fun x₀ ↦ θ * ‖x₀ - m‖) (h_mom_sub.const_mul θ) M ha_deriv
    ((measurable_id.sub_const m).const_smul (-θ * Real.exp (-θ * t)))
    ha'_bound hσ_deriv hσ'_bound φ
  have h_deriv_rhs :
      (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2)
        ∂(μ0.prod (stdGaussian E))) =
      ∫ y : E, fpGenerator v ν φ t y ∂(ouFlow μ₀ m θ ν t : Measure E) := by
    have h_inner_split : ∀ p : E × E,
        inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2) =
          inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (v t (a t p.1 + σ t • p.2)) +
          (θ * σ t + σ' t) * inner ℝ (gradient φ (a t p.1 + σ t • p.2)) p.2 := fun p ↦ by
      have h_alg : a' t p.1 + σ' t • p.2 =
          v t (a t p.1 + σ t • p.2) + (θ * σ t + σ' t) • p.2 := by
        dsimp only [a, a', v]
        rw [show m + Real.exp (-θ * t) • (p.1 - m) + σ t • p.2 - m =
          Real.exp (-θ * t) • (p.1 - m) + σ t • p.2 by abel]
        module
      rw [h_alg, inner_add_right]
      congr 1
      exact real_inner_smul_right _ _ _
    simp_rw [h_inner_split]
    have hmap_meas : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
      ((ha_meas t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
    have h_grad_meas : Measurable (gradient (φ : E → ℝ)) :=
      (continuous_gradient_of_boundedC2Test φ).measurable
    have hv_c : Continuous (v t) := (continuous_id.sub continuous_const).const_smul (-θ : ℝ)
    have h_v_int_prod : Integrable
        (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (v t (a t p.1 + σ t • p.2)))
        (μ0.prod (stdGaussian E)) := by
      have hv_part : Integrable (fun y : E ↦ inner ℝ (gradient φ y) (v t y))
          (ouFlow μ₀ m θ ν t : Measure E) := by
        have heq : (fun y : E ↦ inner ℝ (gradient φ y) (v t y)) =
            fun y ↦ fpGenerator v ν φ t y - ν * Δ (φ : E → ℝ) y := by
          funext y
          simp [fpGenerator]
        rw [heq]
        exact h_int_fp.sub ((φ.integrable_laplacian _).const_mul ν)
      rw [ouFlow, coe_gaussianKernelFlow, integrable_map_measure] at hv_part
      · exact hv_part
      · have heq : (fun y : E ↦ inner ℝ (gradient φ y) (v t y)) =
            fun y ↦ fderiv ℝ φ y (v t y) := funext fun y ↦ inner_gradient_eq_fderiv _ _ _
        rw [heq]
        exact (φ.continuous_fderiv.clm_apply hv_c).aestronglyMeasurable
      · exact hmap_meas.aemeasurable
    have h_z_int_prod : Integrable
        (fun p : E × E ↦ (θ * σ t + σ' t) * inner ℝ (gradient φ (a t p.1 + σ t • p.2)) p.2)
        (μ0.prod (stdGaussian E)) := by
      have hz : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      refine ((hz.comp_snd (μ := μ0)).const_mul (φ.bound₁ * |θ * σ t + σ' t|)).mono' ?_ ?_
      · exact (measurable_const.mul
          (continuous_inner.measurable.comp
            ((h_grad_meas.comp hmap_meas).prodMk measurable_snd))).aestronglyMeasurable
      · filter_upwards with p
        rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        calc |θ * σ t + σ' t| * ‖fderiv ℝ φ (a t p.1 + σ t • p.2) p.2‖
            ≤ |θ * σ t + σ' t| * (φ.bound₁ * ‖p.2‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (φ.le_bound₁ _) (norm_nonneg _))
          _ = φ.bound₁ * |θ * σ t + σ' t| * ‖p.2‖ := by ring
    rw [integral_add h_v_int_prod h_z_int_prod]
    have h_part1 :
        ∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (v t (a t p.1 + σ t • p.2))
          ∂(μ0.prod (stdGaussian E)) =
        ∫ y : E, inner ℝ (gradient φ y) (v t y) ∂(ouFlow μ₀ m θ ν t : Measure E) := by
      symm
      rw [ouFlow, coe_gaussianKernelFlow, integral_map hmap_meas.aemeasurable]
      have heq : (fun y : E ↦ inner ℝ (gradient φ y) (v t y)) =
          fun y ↦ fderiv ℝ φ y (v t y) := funext fun y ↦ inner_gradient_eq_fderiv _ _ _
      rw [heq]
      exact (φ.continuous_fderiv.clm_apply hv_c).aestronglyMeasurable
    have h_part2 :
        ∫ p : E × E, (θ * σ t + σ' t) * inner ℝ (gradient φ (a t p.1 + σ t • p.2)) p.2
          ∂(μ0.prod (stdGaussian E)) =
        ∫ y : E, ν * Δ (φ : E → ℝ) y ∂(ouFlow μ₀ m θ ν t : Measure E) := by
      rw [integral_prod _ h_z_int_prod]
      have h_stein : ∀ x₀ : E,
          (∫ z : E, (θ * σ t + σ' t) * inner ℝ (gradient φ (a t x₀ + σ t • z)) z
            ∂stdGaussian E) =
            ν * ∫ z : E, Δ (φ : E → ℝ) (a t x₀ + σ t • z) ∂stdGaussian E := fun x₀ ↦ by
        rw [integral_const_mul, multidim_gaussian_stein_identity φ (a t x₀) (σ t)]
        have h_cancel : (θ * σ t + σ' t) * σ t = ν := by
          have hσ_pos : 0 < σ t := Real.sqrt_pos.mpr (h_arg_pos t ht_pos)
          have hσ_sq : σ t * σ t = (ν / θ) * (1 - Real.exp (-2 * θ * t)) :=
            Real.mul_self_sqrt (h_arg_pos t ht_pos).le
          dsimp only [σ']
          calc (θ * σ t + (ν * Real.exp (-2 * θ * t)) / σ t) * σ t
              = θ * (σ t * σ t) + ((ν * Real.exp (-2 * θ * t)) / σ t) * σ t := by ring
            _ = θ * ((ν / θ) * (1 - Real.exp (-2 * θ * t))) + ν * Real.exp (-2 * θ * t) := by
                rw [hσ_sq, div_mul_cancel₀ _ hσ_pos.ne']
            _ = ν := by field_simp [hθ.ne']; ring
        rw [← mul_assoc, h_cancel]
      have h_eq_z : ∫ x₀ : E, ∫ z : E, (θ * σ t + σ' t) *
            inner ℝ (gradient φ (a t (x₀, z).1 + σ t • (x₀, z).2)) (x₀, z).2
            ∂stdGaussian E ∂μ0 =
          ∫ x₀ : E, ν * ∫ z : E, Δ (φ : E → ℝ) (a t x₀ + σ t • z) ∂stdGaussian E ∂μ0 :=
        integral_congr_ae (ae_of_all _ fun x₀ ↦ h_stein x₀)
      rw [h_eq_z]
      have h_lap_int : Integrable (fun p : E × E ↦ Δ (φ : E → ℝ) (a t p.1 + σ t • p.2))
          (μ0.prod (stdGaussian E)) := by
        refine (integrable_const ((d : ℝ) * φ.bound₂)).mono'
          (φ.continuous_laplacian.measurable.comp hmap_meas).aestronglyMeasurable ?_
        filter_upwards with p
        exact φ.norm_laplacian_le _
      have h_lap_prod :
          (∫ x₀ : E, ν * ∫ z : E, Δ (φ : E → ℝ) (a t x₀ + σ t • z) ∂stdGaussian E ∂μ0) =
          ∫ p : E × E, ν * Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂(μ0.prod (stdGaussian E)) := by
        rw [integral_prod _ (h_lap_int.const_mul ν)]
        refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
        simp_rw [integral_const_mul]
      rw [h_lap_prod]
      symm
      change ∫ y : E, ν * Δ (φ : E → ℝ) y ∂((μ0.prod (stdGaussian E)).map
        (fun p : E × E ↦ a t p.1 + σ t • p.2)) = _
      rw [integral_map (f := fun y : E ↦ ν * Δ (φ : E → ℝ) y) hmap_meas.aemeasurable
        (continuous_const.mul φ.continuous_laplacian).aestronglyMeasurable]
    rw [h_part1, h_part2, ← integral_add]
    · rfl
    · have heq : (fun y : E ↦ inner ℝ (gradient φ y) (v t y)) =
          fun y ↦ fpGenerator v ν φ t y - ν * Δ (φ : E → ℝ) y := by
        funext y
        simp [fpGenerator]
      rw [heq]
      exact h_int_fp.sub ((φ.integrable_laplacian _).const_mul ν)
    · exact (φ.integrable_laplacian _).const_mul ν
  change HasDerivAt (fun s ↦ ∫ x, φ x ∂(ouFlow μ₀ m θ ν s : Measure E))
    (∫ y, fpGenerator v ν φ t y ∂(ouFlow μ₀ m θ ν t : Measure E)) t
  rw [← h_deriv_rhs]
  exact h_hd

end MultidimLangevinPDE

section GibbsEquilibriumAndContraction

/-- Stationary Gibbs Gaussian measure `N(m, (ν / θ) I_d)` for the multidimensional overdamped
Langevin / Ornstein–Uhlenbeck process. -/
def gibbsEquilibrium {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (θ ν : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨multivariateGaussian m ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ)), by
    dsimp only [multivariateGaussian]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

@[simp]
lemma coe_gibbsEquilibrium {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (θ ν : ℝ) :
    (gibbsEquilibrium m θ ν : Measure (EuclideanSpace ℝ (Fin d))) =
      multivariateGaussian m ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

private lemma gibbsEquilibrium_stationary {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    IsWeakFokkerPlanck (fun _ ↦ gibbsEquilibrium m θ ν) (fun _ x ↦ -θ • (x - m)) ν Set.univ := by
  let E := EuclideanSpace ℝ (Fin d)
  let v : ℝ → E → E := fun _ x ↦ -θ • (x - m)
  let σ_inf : ℝ := Real.sqrt (ν / θ)
  have hγ_mom : Integrable (fun x : E ↦ ‖x‖) (gibbsEquilibrium m θ ν : Measure E) := by
    rw [coe_gibbsEquilibrium]
    exact (IsGaussian.integrable_id (μ := multivariateGaussian m
      ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ)))).norm
  intro φ t _
  refine ⟨integrable_fpGenerator_linear_drift (gibbsEquilibrium m θ ν : Measure E)
    m hθ hγ_mom φ t, ?_⟩
  have h_zero : ∫ x : E, fpGenerator v ν φ t x ∂(gibbsEquilibrium m θ ν : Measure E) = 0 := by
    have h_eq_std : (gibbsEquilibrium m θ ν : Measure E) =
        (stdGaussian E).map (fun z : E ↦ m + σ_inf • z) := by
      apply Measure.ext_of_charFun
      funext ξ
      rw [coe_gibbsEquilibrium, charFun_multivariateGaussian
        (posSemidef_smul_one (div_nonneg hν.le hθ.le))]
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      have h_split : (fun z : E ↦ Complex.exp ((inner ℝ (m + σ_inf • z) ξ : ℂ) * Complex.I)) =
          fun z ↦ Complex.exp ((inner ℝ m ξ : ℂ) * Complex.I) *
            Complex.exp ((inner ℝ z (σ_inf • ξ) : ℂ) * Complex.I) := by
        funext z
        rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
          Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [h_split, integral_const_mul, ← charFun_apply, charFun_stdGaussian,
        real_inner_comm ξ m, ← Complex.exp_add]
      have hσ_sq : σ_inf ^ 2 = ν / θ := Real.sq_sqrt (div_nonneg hν.le hθ.le)
      change Complex.exp
          ((inner ℝ ξ m : ℂ) * Complex.I -
            ((dotProduct ξ.ofLp
              (Matrix.mulVec ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ξ.ofLp) : ℝ) : ℂ) / 2) =
        Complex.exp _
      rw [dotProduct_smul_one_mulVec, norm_smul, Real.norm_eq_abs]
      have hsq : ((|σ_inf| * ‖ξ‖ : ℝ) : ℂ) ^ 2 = (((ν / θ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (by rw [mul_pow, sq_abs, hσ_sq])
      rw [hsq]
      push_cast
      congr 1
      ring
    have h_cont_fp : Continuous (fun x : E ↦ fpGenerator v ν φ t x) := by
      have hv_c : Continuous (v t) := (continuous_id.sub continuous_const).const_smul (-θ : ℝ)
      have heq : ∀ x : E, inner ℝ (gradient φ x) (v t x) = fderiv ℝ φ x (v t x) :=
        fun x ↦ inner_gradient_eq_fderiv φ x (v t x)
      dsimp only [fpGenerator]
      simp_rw [heq]
      exact (φ.continuous_fderiv.clm_apply hv_c).add (continuous_const.mul φ.continuous_laplacian)
    rw [h_eq_std, integral_map (by fun_prop) h_cont_fp.aestronglyMeasurable]
    have h_sub_id : ∀ z : E,
        fpGenerator v ν φ t (m + σ_inf • z) =
          -(θ * σ_inf) * inner ℝ (gradient φ (m + σ_inf • z)) z +
            ν * Δ (φ : E → ℝ) (m + σ_inf • z) := fun z ↦ by
      dsimp only [fpGenerator, v]
      rw [add_sub_cancel_left, smul_smul, real_inner_smul_right]
      ring
    simp_rw [h_sub_id]
    have hz_int1 : Integrable
        (fun z : E ↦ -(θ * σ_inf) * inner ℝ (gradient φ (m + σ_inf • z)) z) (stdGaussian E) := by
      have hz : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      refine (hz.const_mul (φ.bound₁ * |-(θ * σ_inf)|)).mono' ?_ ?_
      · have heq : (fun z : E ↦ -(θ * σ_inf) * inner ℝ (gradient φ (m + σ_inf • z)) z) =
            fun z ↦ -(θ * σ_inf) * fderiv ℝ φ (m + σ_inf • z) z := by
          funext z
          rw [inner_gradient_eq_fderiv]
        rw [heq]
        exact (continuous_const.mul ((φ.continuous_fderiv.comp
          (continuous_const.add (continuous_id.const_smul σ_inf))).clm_apply
            continuous_id)).aestronglyMeasurable
      · filter_upwards with z
        rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        calc |-(θ * σ_inf)| * ‖fderiv ℝ φ (m + σ_inf • z) z‖
            ≤ |-(θ * σ_inf)| * (φ.bound₁ * ‖z‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (φ.le_bound₁ _) (norm_nonneg _))
          _ = φ.bound₁ * |-(θ * σ_inf)| * ‖z‖ := by ring
    have hz_int2 : Integrable (fun z : E ↦ ν * Δ (φ : E → ℝ) (m + σ_inf • z))
        (stdGaussian E) := by
      refine (integrable_const (|ν| * ((d : ℝ) * φ.bound₂))).mono'
        (continuous_const.mul (φ.continuous_laplacian.comp
          (continuous_const.add (continuous_id.const_smul σ_inf)))).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (φ.norm_laplacian_le _) (abs_nonneg _)
    rw [integral_add hz_int1 hz_int2, integral_const_mul, integral_const_mul,
      multidim_gaussian_stein_identity φ m σ_inf]
    have h_cancel : -(θ * σ_inf) * σ_inf + ν = 0 := by
      have hσ_sq : σ_inf * σ_inf = ν / θ := Real.mul_self_sqrt (div_nonneg hν.le hθ.le)
      calc -(θ * σ_inf) * σ_inf + ν = -θ * (σ_inf * σ_inf) + ν := by ring
        _ = -θ * (ν / θ) + ν := by rw [hσ_sq]
        _ = 0 := by field_simp [hθ.ne']; ring
    rw [show -(θ * σ_inf) * (σ_inf * ∫ z : E, Δ (φ : E → ℝ) (m + σ_inf • z)
          ∂stdGaussian E) +
        ν * ∫ z : E, Δ (φ : E → ℝ) (m + σ_inf • z) ∂stdGaussian E =
        (-(θ * σ_inf) * σ_inf + ν) * ∫ z : E, Δ (φ : E → ℝ) (m + σ_inf • z)
          ∂stdGaussian E by ring, h_cancel, zero_mul]
  rw [h_zero]
  exact hasDerivAt_const t _

private lemma gibbsEquilibrium_invariant {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    ∀ t ≥ 0, ouFlow (gibbsEquilibrium m θ ν) m θ ν t = gibbsEquilibrium m θ ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ := gibbsEquilibrium m θ ν
  have : IsProbabilityMeasure (γ : Measure E) := γ.prop
  have : IsFiniteMeasure (γ : Measure E) := inferInstance
  intro t ht
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext ξ
  let a : E → E := fun x₀ ↦ m + Real.exp (-θ * t) • (x₀ - m)
  let σt : ℝ := Real.sqrt ((ν / θ) * (1 - Real.exp (-2 * θ * t)))
  have hmap_meas : Measurable (fun p : E × E ↦ a p.1 + σt • p.2) :=
    ((measurable_const.add ((measurable_id.sub_const m).const_smul
      (Real.exp (-θ * t)))).comp measurable_fst).add (measurable_snd.const_smul σt)
  have hint : Integrable
      (fun p : E × E ↦ Complex.exp ((inner ℝ (a p.1 + σt • p.2) ξ : ℂ) * Complex.I))
      ((γ : Measure E).prod (stdGaussian E)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun y : E ↦
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)).measurable.comp
        hmap_meas).aestronglyMeasurable
    · filter_upwards with p
      rw [Complex.norm_exp_ofReal_mul_I]
  have h_lhs : charFun (ouFlow γ m θ ν t : Measure E) ξ =
      Complex.exp ((inner ℝ m ξ : ℂ) * Complex.I -
        ((Real.exp (-2 * θ * t) * (ν / θ) + σt ^ 2) * ‖ξ‖ ^ 2 : ℂ) / 2) := by
    rw [ouFlow, coe_gaussianKernelFlow, charFun_apply,
      integral_map hmap_meas.aemeasurable (by fun_prop), integral_prod _ hint]
    have h_inner_z : ∀ x₀ : E,
        (∫ y : E, Complex.exp ((inner ℝ (a (x₀, y).1 + σt • (x₀, y).2) ξ : ℂ) * Complex.I)
            ∂stdGaussian E) =
          Complex.exp ((inner ℝ (a x₀) ξ : ℂ) * Complex.I) *
            Complex.exp (-(σt ^ 2 * ‖ξ‖ ^ 2 : ℂ) / 2) := fun x₀ ↦ by
      have h_split : (fun z : E ↦ Complex.exp ((inner ℝ (a x₀ + σt • z) ξ : ℂ) * Complex.I)) =
          fun z ↦ Complex.exp ((inner ℝ (a x₀) ξ : ℂ) * Complex.I) *
            Complex.exp ((inner ℝ z (σt • ξ) : ℂ) * Complex.I) := by
        funext z
        rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
          Complex.ofReal_add, add_mul, Complex.exp_add]
      change ∫ z : E, Complex.exp ((inner ℝ (a x₀ + σt • z) ξ : ℂ) * Complex.I) ∂stdGaussian E = _
      rw [h_split, integral_const_mul, ← charFun_apply, charFun_stdGaussian]
      congr 1
      rw [norm_smul, Real.norm_eq_abs]
      have hsq : ((|σt| * ‖ξ‖ : ℝ) : ℂ) ^ 2 = ((σt ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (by rw [mul_pow, sq_abs])
      rw [hsq]
      push_cast
      ring
    simp_rw [h_inner_z, integral_mul_const]
    have h_int_x₀ :
        ∫ x₀ : E, Complex.exp ((inner ℝ (a x₀) ξ : ℂ) * Complex.I) ∂(γ : Measure E) =
          Complex.exp ((inner ℝ m ξ : ℂ) * Complex.I) *
            Complex.exp (-(Real.exp (-2 * θ * t) * (ν / θ) * ‖ξ‖ ^ 2 : ℂ) / 2) := by
      have h_split : (fun x₀ : E ↦ Complex.exp ((inner ℝ (a x₀) ξ : ℂ) * Complex.I)) =
          fun x₀ ↦ Complex.exp ((inner ℝ (m - Real.exp (-θ * t) • m) ξ : ℂ) * Complex.I) *
            Complex.exp ((inner ℝ x₀ (Real.exp (-θ * t) • ξ) : ℂ) * Complex.I) := by
        funext x₀
        have h_vec : a x₀ = (m - Real.exp (-θ * t) • m) + Real.exp (-θ * t) • x₀ := by
          dsimp only [a]
          module
        rw [h_vec, inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
          Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [h_split, integral_const_mul, ← charFun_apply, coe_gibbsEquilibrium,
        charFun_multivariateGaussian (posSemidef_smul_one (div_nonneg hν.le hθ.le))]
      have hlin : inner ℝ (m - Real.exp (-θ * t) • m) ξ + inner ℝ (Real.exp (-θ * t) • ξ) m =
          inner ℝ m ξ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm ξ m]
        ring
      change _ * Complex.exp
          ((inner ℝ (Real.exp (-θ * t) • ξ) m : ℂ) * Complex.I -
            ((dotProduct (Real.exp (-θ * t) • ξ).ofLp
              (Matrix.mulVec ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ))
                (Real.exp (-θ * t) • ξ).ofLp) : ℝ) : ℂ) / 2) = _
      rw [dotProduct_smul_one_mulVec, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow]
      have h_exp_sq : Real.exp (-θ * t) ^ 2 = Real.exp (-2 * θ * t) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h_exp_sq, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlinC : ((inner ℝ (m - Real.exp (-θ * t) • m) ξ : ℂ) +
          (inner ℝ (Real.exp (-θ * t) • ξ) m : ℂ)) = (inner ℝ m ξ : ℂ) := by
        exact_mod_cast hlin
      have hdotC : ((ν / θ * (Real.exp (-2 * θ * t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
          ((Real.exp (-2 * θ * t) * (ν / θ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        congr 1
        ring
      rw [hdotC]
      push_cast
      linear_combination Complex.I * hlinC
    rw [h_int_x₀, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h_rhs : charFun (γ : Measure E) ξ =
      Complex.exp ((inner ℝ m ξ : ℂ) * Complex.I - ((ν / θ) * ‖ξ‖ ^ 2 : ℂ) / 2) := by
    rw [coe_gibbsEquilibrium, charFun_multivariateGaussian
      (posSemidef_smul_one (div_nonneg hν.le hθ.le))]
    change Complex.exp
        ((inner ℝ ξ m : ℂ) * Complex.I -
          ((dotProduct ξ.ofLp
            (Matrix.mulVec ((ν / θ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ξ.ofLp) : ℝ) : ℂ) / 2) = _
    rw [dotProduct_smul_one_mulVec, real_inner_comm ξ m]
    push_cast
    rfl
  have hσ_sq : σt ^ 2 = (ν / θ) * (1 - Real.exp (-2 * θ * t)) :=
    Real.sq_sqrt (mul_nonneg (div_nonneg hν.le hθ.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
  have h_sum_var : Real.exp (-2 * θ * t) * (ν / θ) + σt ^ 2 = ν / θ := by
    rw [hσ_sq]
    ring
  rw [h_lhs, h_rhs]
  rw [show (↑(Real.exp (-2 * θ * t)) * (↑ν / ↑θ) + ↑σt ^ 2) =
      (↑(Real.exp (-2 * θ * t) * (ν / θ) + σt ^ 2) : ℂ) by push_cast; rfl, h_sum_var]
  push_cast
  rfl

private lemma ouFlow_w2_contraction {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (θ ν : ℝ)
    (μ₀ ν₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    wassersteinTwoCost (ouFlow μ₀ m θ ν t : Measure (EuclideanSpace ℝ (Fin d)))
      (ouFlow ν₀ m θ ν t : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (Real.exp (-2 * θ * t)) *
          wassersteinTwoCost (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
            (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let ν0 : Measure E := ν₀
  obtain ⟨π₀, hπ₀, hπ₀_opt⟩ := exists_optimal_wassersteinTwoCoupling μ0 ν0
  let a : E → E := fun x₀ ↦ m + Real.exp (-θ * t) • (x₀ - m)
  let σt : ℝ := Real.sqrt ((ν / θ) * (1 - Real.exp (-2 * θ * t)))
  let F : (E × E) × E → E × E := fun pz ↦ (a pz.1.1 + σt • pz.2, a pz.1.2 + σt • pz.2)
  have ha_meas : Measurable a :=
    measurable_const.add ((measurable_id.sub_const m).const_smul (Real.exp (-θ * t)))
  have hF_meas : Measurable F :=
    ((ha_meas.comp (measurable_fst.comp measurable_fst)).add
      (measurable_snd.const_smul σt)).prodMk
    ((ha_meas.comp (measurable_snd.comp measurable_fst)).add
      (measurable_snd.const_smul σt))
  let π_t : Measure (E × E) := (π₀.prod (stdGaussian E)).map F
  have hπ₀_prob : IsProbabilityMeasure π₀ := ⟨by
    calc π₀ Set.univ = (π₀.map Prod.fst) Set.univ := by
          rw [Measure.map_apply measurable_fst .univ]
          rfl
      _ = μ0 Set.univ := by rw [hπ₀.map_fst]
      _ = 1 := measure_univ⟩
  have h_coup : IsCoupling π_t (ouFlow μ₀ m θ ν t : Measure E)
      (ouFlow ν₀ m θ ν t : Measure E) := by
    constructor
    · rw [Measure.map_map measurable_fst hF_meas]
      have hcomp : Prod.fst ∘ F =
          (fun p : E × E ↦ a p.1 + σt • p.2) ∘ Prod.map Prod.fst id := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map π₀ (stdGaussian E) measurable_fst measurable_id,
        hπ₀.map_fst, Measure.map_id]
      rfl
    · rw [Measure.map_map measurable_snd hF_meas]
      have hcomp : Prod.snd ∘ F =
          (fun p : E × E ↦ a p.1 + σt • p.2) ∘ Prod.map Prod.snd id := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map π₀ (stdGaussian E) measurable_snd measurable_id,
        hπ₀.map_snd, Measure.map_id]
      rfl
  have h_w2_le := wassersteinTwoCost_le_lintegral h_coup
  rw [lintegral_map (by fun_prop) hF_meas] at h_w2_le
  have h_edist_sq : ∀ pz : (E × E) × E,
      edist (F pz).1 (F pz).2 ^ 2 =
        ENNReal.ofReal (Real.exp (-2 * θ * t)) * edist pz.1.1 pz.1.2 ^ 2 := fun pz ↦ by
    have hdiff : (F pz).1 - (F pz).2 = Real.exp (-θ * t) • (pz.1.1 - pz.1.2) := by
      dsimp only [F, a]
      module
    rw [edist_eq_enorm_sub, hdiff, enorm_smul, Real.enorm_eq_ofReal_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← edist_eq_enorm_sub]
    congr 1
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [h_edist_sq] at h_w2_le
  have h_lint_prod : (∫⁻ pz : (E × E) × E,
        ENNReal.ofReal (Real.exp (-2 * θ * t)) * edist pz.1.1 pz.1.2 ^ 2
        ∂(π₀.prod (stdGaussian E))) =
      ENNReal.ofReal (Real.exp (-2 * θ * t)) * ∫⁻ p : E × E, edist p.1 p.2 ^ 2 ∂π₀ := by
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    rw [lintegral_prod_symm _ (by fun_prop)]
    simp [lintegral_const, measure_univ]
  rw [h_lint_prod, hπ₀_opt] at h_w2_le
  exact h_w2_le

/-- **Multidimensional Langevin Gibbs stationarity, invariance, and `W₂²` contraction (`23.17`).**
For any dimension `d`, restoring rate `θ > 0`, diffusivity `ν > 0`, and mean `m : E`:
1. The Gibbs equilibrium `γ_∞ = multivariateGaussian m ((ν/θ) • 1)` is a stationary weak solution
   of the Langevin Fokker–Planck PDE `IsWeakFokkerPlanck (fun _ ↦ γ_∞) (fun _ x ↦ -θ • (x - m)) ν
   Set.univ`;
2. `γ_∞` is invariant under the Ornstein–Uhlenbeck flow (`ouFlow γ_∞ m θ ν t = γ_∞` for `t ≥ 0`);
3. Any two solutions `ouFlow μ₀ m θ ν t` and `ouFlow ν₀ m θ ν t` satisfy exact synchronous-coupling
   contraction `W₂²(μ_t, ν_t) ≤ exp(-2 θ t) W₂²(μ₀, ν₀)` for all `t ≥ 0`, and hence
   `W₂²(ouFlow μ₀ m θ ν t, γ_∞) ≤ exp(-2 θ t) W₂²(μ₀, γ_∞)`.
This differs from the abstract metric EVI convergence theory of `[ambrosio2008]` by combining the
explicit multidimensional Ornstein–Uhlenbeck flow, weak Fokker–Planck stationarity of `γ_∞`, and
synchronous-coupling `W₂²` contraction directly in `EuclideanSpace ℝ (Fin d)`. -/
@[main_result, cite ambrosio2008 "Exponential W2 contraction and Gibbs equilibrium of Langevin flow"
  (relation := adapted)]
theorem multidim_langevin_gibbs_convergence {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    IsWeakFokkerPlanck (fun _ ↦ gibbsEquilibrium m θ ν) (fun _ x ↦ -θ • (x - m)) ν Set.univ ∧
      (∀ t ≥ 0, ouFlow (gibbsEquilibrium m θ ν) m θ ν t = gibbsEquilibrium m θ ν) ∧
      (∀ (μ₀ ν₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {t : ℝ}, 0 ≤ t →
        wassersteinTwoCost (ouFlow μ₀ m θ ν t : Measure (EuclideanSpace ℝ (Fin d)))
          (ouFlow ν₀ m θ ν t : Measure (EuclideanSpace ℝ (Fin d))) ≤
            ENNReal.ofReal (Real.exp (-2 * θ * t)) *
              wassersteinTwoCost (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
                (ν₀ : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {t : ℝ}, 0 ≤ t →
        wassersteinTwoCost (ouFlow μ₀ m θ ν t : Measure (EuclideanSpace ℝ (Fin d)))
          (gibbsEquilibrium m θ ν : Measure (EuclideanSpace ℝ (Fin d))) ≤
            ENNReal.ofReal (Real.exp (-2 * θ * t)) *
              wassersteinTwoCost (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
                (gibbsEquilibrium m θ ν : Measure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨gibbsEquilibrium_stationary m hθ hν, gibbsEquilibrium_invariant m hθ hν,
    fun μ₀ ν₀ t _ ↦ ouFlow_w2_contraction m θ ν μ₀ ν₀ t, fun μ₀ t ht ↦ ?_⟩
  have h := ouFlow_w2_contraction m θ ν μ₀ (gibbsEquilibrium m θ ν) t
  rwa [gibbsEquilibrium_invariant m hθ hν t ht] at h

end GibbsEquilibriumAndContraction

end OptimizationDynamics
