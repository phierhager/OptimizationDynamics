/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.HilbertSampling
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Multidimensional Standard Gaussians, Log-Strongly-Concave Gibbs Measures, and Smoothing

This module builds the finite-dimensional Euclidean infrastructure (`EuclideanSpace ℝ (Fin d)`)
underlying nonasymptotic Wasserstein-2 Langevin convergence (`23.20`):

1. **Standard normal vector `stdNormalVec d`** on `EuclideanSpace ℝ (Fin d)`: exact Lebesgue
   density `(√(2π))⁻¹ ^ d * exp (-‖x‖² / 2)`, mean zero, `E[‖Z‖²] = d`, finite all-order
   polynomial moments `E[‖Z‖^k] < ∞`, and invariance under normalized sum `(Z₁ + Z₂) / √2`.
2. **Gibbs measure `gibbsMeasure`** for `IsStronglyConvexSmooth U gradU m L`: positive finite
   partition function `Z_U`, membership in `WassersteinPProbability 2 0`, all-order polynomial
   moments, and TV-to-`W₂` density stability under uniform potential perturbations.
3. **Gaussian smoothing `smoothU U ε`** (`ε > 0`): preserves `IsStronglyConvexSmooth` (`m, L`),
   produces a globally Lipschitz Hessian `H_ε` (`C^{2,1}`), and converges uniformly in value
   (`O(ε d)`) and gradient (`O(√(ε d))`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set WithLp
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

section StandardNormal

/-- Coordinate-wise standard normal measure on `Fin d → ℝ`. -/
def stdNormalFun (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdNormalFun d) := by
  dsimp [stdNormalFun]
  infer_instance

/-- Standard normal probability measure on `EuclideanSpace ℝ (Fin d)`. -/
def stdNormalVec (d : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨(stdNormalFun d).map (WithLp.toLp 2), instIsProbabilityMeasureMap⟩

lemma stdNormalVec_coe (d : ℕ) :
    (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) =
      (stdNormalFun d).map (WithLp.toLp 2) := rfl

private lemma pi_withDensity_aux {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] :
    Measure.pi (fun _ : Fin n ↦ μ.withDensity f) =
      (Measure.pi (fun _ : Fin n ↦ μ)).withDensity (fun x ↦ ∏ i : Fin n, f (x i)) := by
  induction n with
  | zero =>
      refine Measure.pi_eq fun s _ ↦ ?_
      have huniv : Set.univ.pi s = Set.univ := by ext x; simp
      rw [huniv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp
  | succ n ih =>
      refine Measure.pi_eq fun s hs ↦ ?_
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have he_mp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
      let t : Set ℝ := s 0
      let u : Set (Fin n → ℝ) := Set.univ.pi (fun j : Fin n ↦ s j.succ)
      have ht : MeasurableSet t := hs 0
      have hu : MeasurableSet u := MeasurableSet.univ_pi fun (j : Fin n) ↦ hs j.succ
      have hrect : Set.univ.pi s = e ⁻¹' (t ×ˢ u) := by
        ext x
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_prod,
          Fin.forall_fin_succ, e, t, u, MeasurableEquiv.piFinSuccAbove_apply]
        exact Iff.rfl
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hrect,
        ← lintegral_indicator (e.measurable (ht.prod hu))]
      have hind_eq : (e ⁻¹' (t ×ˢ u)).indicator (fun x : Fin (n + 1) → ℝ ↦ ∏ i, f (x i)) =
          fun x ↦ ((t ×ˢ u).indicator (fun y : ℝ × (Fin n → ℝ) ↦
            f y.1 * ∏ j : Fin n, f (y.2 j))) (e x) := by
        ext x
        by_cases hx : x ∈ e ⁻¹' (t ×ˢ u)
        · have hx' : e x ∈ t ×ˢ u := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Fin.prod_univ_succ]
          simp [e, Fin.tail]
        · have hx' : e x ∉ t ×ˢ u := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hind_eq, ← lintegral_map (by
          refine Measurable.indicator ?_ (ht.prod hu)
          exact (hf.comp measurable_fst).mul
            (Finset.measurable_fun_prod _ fun (j : Fin n) _ ↦ hf.comp
              ((measurable_pi_apply j).comp measurable_snd))) e.measurable,
        he_mp0.map_eq]
      have hprod_ind : (fun y : ℝ × (Fin n → ℝ) ↦ (t ×ˢ u).indicator
          (fun w : ℝ × (Fin n → ℝ) ↦ f w.1 * ∏ j : Fin n, f (w.2 j)) y) =
          fun y ↦ t.indicator f y.1 * u.indicator (fun z : Fin n → ℝ ↦ ∏ j, f (z j)) y.2 := by
        ext ⟨a, b⟩
        by_cases ha : a ∈ t <;> by_cases hb : b ∈ u <;> simp [ha, hb]
      have hmul_int :
          ∫⁻ y : ℝ × (Fin n → ℝ),
            t.indicator f y.1 * u.indicator (fun z : Fin n → ℝ ↦ ∏ j, f (z j)) y.2
              ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) =
          (∫⁻ a, t.indicator f a ∂μ) *
            ∫⁻ b, u.indicator (fun z : Fin n → ℝ ↦ ∏ j, f (z j)) b
              ∂(Measure.pi fun _ : Fin n ↦ μ) :=
        MeasureTheory.lintegral_prod_mul (hf.indicator ht).aemeasurable
          ((Finset.measurable_fun_prod _ fun (j : Fin n) _ ↦
            hf.comp (measurable_pi_apply j)).indicator hu).aemeasurable
      rw [hprod_ind, hmul_int, lintegral_indicator ht, ← withDensity_apply _ ht,
        lintegral_indicator hu, ← withDensity_apply _ hu, ← ih,
        Measure.pi_pi, Fin.prod_univ_succ]

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ e)).map e = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs),
    ← lintegral_indicator hs]
  have hind : (e ⁻¹' s).indicator (g ∘ e) = fun a ↦ (s.indicator g) (e a) := by
    ext a
    by_cases ha : e a ∈ s <;> simp [ha]
  rw [hind, ← lintegral_map (hg.indicator hs) e.measurable, he.map_eq]

/-- Lebesgue density of `stdNormalVec d` on `EuclideanSpace ℝ (Fin d)`. -/
lemma stdNormalVec_eq_withDensity (d : ℕ) :
    (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))) := by
  have h1d : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hfun : stdNormalFun d = (volume : Measure (Fin d → ℝ)).withDensity
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 1 (x i)) := by
    have : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
      rw [← h1d]; infer_instance
    change Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))).withDensity
        (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 1 (x i))
    simp_rw [h1d]
    exact pi_withDensity_aux (n := d) volume (gaussianPDF 0 1) (measurable_gaussianPDF 0 1)
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))) := by
    fun_prop
  have hprod_eq : (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 1 (x i)) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖y‖ ^ 2 / 2))) ∘ e := by
    ext x
    simp only [Function.comp_apply, gaussianPDF_def, gaussianPDFReal_def,
      NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    have hnorm : ‖e x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      simpa [e] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)
    rw [hnorm]
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [stdNormalVec_coe, hfun, hprod_eq]
  exact map_withDensity_equiv e (PiLp.volume_preserving_toLp (Fin d)) hg_meas

lemma stdNormalVec_map_eval (d : ℕ) (i : Fin d) :
    (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x.ofLp i) =
      gaussianReal 0 1 := by
  rw [stdNormalVec_coe, Measure.map_map (by fun_prop) (by fun_prop)]
  change (stdNormalFun d).map (Function.eval i) = gaussianReal 0 1
  exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq

lemma stdNormalVec_norm_pow_integrable (d k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k)
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcoord (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ k)
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hm := memLp_id_gaussianReal' (μ := 0) (v := (1 : ℝ≥0)) k (ENNReal.natCast_ne_top k)
    have hi : Integrable (fun t : ℝ ↦ |t| ^ k) (gaussianReal 0 1) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · simpa [Real.norm_eq_abs] using (hm.integrable_norm_pow (Nat.cast_ne_zero.mpr hk0) :
          Integrable (fun t : ℝ ↦ ‖t‖ ^ k) (gaussianReal 0 1))
    have hmap := stdNormalVec_map_eval d i
    rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at hi
    exact hi
  have hsum_mem : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ i : Fin d, |x.ofLp i|) ^ k)
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hind : ∀ x : EuclideanSpace ℝ (Fin d),
          (∑ i : Fin d, |x.ofLp i|) ^ k ≤ (d : ℝ) ^ k * ∑ i : Fin d, |x.ofLp i| ^ k := by
        intro x
        have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ |x.ofLp i|)
        let M : ℝ := |x.ofLp i₀|
        have hM_le : ∀ i : Fin d, |x.ofLp i| ≤ M := fun i ↦ by
          dsimp [M]
          rw [← hi₀]
          exact Finset.le_sup' (fun j : Fin d ↦ |x.ofLp j|) (Finset.mem_univ i)
        have hsum_le : ∑ i : Fin d, |x.ofLp i| ≤ (d : ℝ) * M := by
          calc ∑ i : Fin d, |x.ofLp i|
              ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun i _ ↦ hM_le i
            _ = (d : ℝ) * M := by simp
        calc (∑ i : Fin d, |x.ofLp i|) ^ k
            ≤ ((d : ℝ) * M) ^ k := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                hsum_le k
          _ = (d : ℝ) ^ k * M ^ k := by ring
          _ ≤ (d : ℝ) ^ k * ∑ i : Fin d, |x.ofLp i| ^ k := by
              gcongr
              dsimp [M]
              exact Finset.single_le_sum (f := fun i : Fin d ↦ |x.ofLp i| ^ k)
                (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (d : ℝ) ^ k * ∑ i : Fin d, |x.ofLp i| ^ k)
          (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) :=
        (integrable_finsetSum _ fun i _ ↦ hcoord i).const_mul _
      exact hdom.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact hind x)
  have hnorm_le_sum (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ∑ i : Fin d, |x.ofLp i| := by
    have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x.ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin d ↦ |x.ofLp i|) (fun _ _ ↦ abs_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  exact hsum_mem.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_sum x) k)

lemma stdNormalVec_integrable_id (d : ℕ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h1 := stdNormalVec_norm_pow_integrable d 1
  simp only [pow_one] at h1
  exact h1.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by simp)

lemma integral_stdNormalVec_eq_zero (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), x
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
  ext i
  let Li : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hcomp : Li (∫ x : EuclideanSpace ℝ (Fin d), x
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x : EuclideanSpace ℝ (Fin d), Li x
        ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Li.integral_comp_comm (stdNormalVec_integrable_id d)).symm
  have hLi (x : EuclideanSpace ℝ (Fin d)) : Li x = x.ofLp i := rfl
  change Li (∫ x : EuclideanSpace ℝ (Fin d), x
    ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))) = 0
  rw [hcomp]
  simp_rw [hLi]
  have hmap : ∫ x : EuclideanSpace ℝ (Fin d), x.ofLp i
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ t : ℝ, t ∂gaussianReal 0 1 := by
    rw [← stdNormalVec_map_eval d i, integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, integral_id_gaussianReal]

lemma integral_norm_sq_stdNormalVec (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) = d := by
  have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, (x.ofLp i) ^ 2 := by
    ext x
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
  rw [hsq, integral_finsetSum]
  · simp_rw [show ∀ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (x.ofLp i) ^ 2
        ∂(stdNormalVec d : Measure _) = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 from fun i ↦ by
      rw [← stdNormalVec_map_eval d i, integral_map (by fun_prop) (by fun_prop)]]
    have hvar : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_eq_sub (X := id)
        (memLp_id_gaussianReal' (μ := 0) (v := (1 : ℝ≥0)) 2 (by norm_num))
      simpa [variance_id_gaussianReal, integral_id_gaussianReal] using hv.symm
    simp [hvar]
  · intro i _
    simpa [sq_abs] using (by
      have hm := memLp_id_gaussianReal' (μ := 0) (v := (1 : ℝ≥0)) 2 (by norm_num)
      have hi : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow (by positivity)
      rw [← stdNormalVec_map_eval d i, integrable_map_measure (by fun_prop) (by fun_prop)] at hi
      exact hi)

lemma integral_norm_stdNormalVec_le_sqrt (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) ≤ Real.sqrt d := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (stdNormalVec d : Measure _) := by
    simpa using stdNormalVec_norm_pow_integrable d 1
  have h2 := stdNormalVec_norm_pow_integrable d 2
  have hsq : (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂(stdNormalVec d : Measure _)) ^ 2 ≤ d := by
    let c : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂(stdNormalVec d : Measure _)
    have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ - c) ^ 2
        ∂(stdNormalVec d : Measure _) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ - c) ^ 2) =
        fun x ↦ (‖x‖ ^ 2 - 2 * c * ‖x‖) + c ^ 2 := by
      ext x; ring
    have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 - 2 * c * ‖x‖)
        (stdNormalVec d : Measure _) :=
      h2.sub (h1.const_mul _)
    rw [hexp, integral_add hi1 (integrable_const _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const] at hnn
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hnn
    have h2' : c ^ 2 ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdNormalVec d : Measure _) := by
      dsimp [c] at hnn ⊢
      linarith
    exact h2'.trans_eq (integral_norm_sq_stdNormalVec d)
  exact Real.le_sqrt_of_sq_le hsq

lemma stdNormalVec_lintegral_edist_sq (d : ℕ) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), edist z 0 ^ (2 : ℝ)
      ∂(stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal d := by
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) ↦ edist z 0 ^ (2 : ℝ)) =
      fun z ↦ ENNReal.ofReal (‖z‖ ^ 2) := by
    ext z
    simp [edist_dist, dist_zero_right]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (stdNormalVec_norm_pow_integrable d 2)
    (Filter.Eventually.of_forall fun z ↦ sq_nonneg _), integral_norm_sq_stdNormalVec]

private lemma prod_prod_comm_mp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    (ν₁ : Measure γ) (ν₂ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    Measure.map (Equiv.prodProdProdComm α β γ δ) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  have h1 := measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)
  have h2 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm
  have hswap : MeasurePreserving (Prod.swap : β × γ → γ × β) (μ₂.prod ν₁) (ν₁.prod μ₂) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h3 := (MeasurePreserving.id μ₁).prod (hswap.prod (MeasurePreserving.id ν₂))
  have h4 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)
  have h5 := (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm
  have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert hcomp.map_eq
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl

private lemma pi_prod_map_zip {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi (fun i ↦ (μ i).prod (ν i)) := by
  induction n with
  | zero =>
      symm
      refine Measure.pi_eq fun s _ ↦ ?_
      have huniv : Set.univ.pi s = Set.univ := by ext x; simp
      rw [huniv, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
      simp
  | succ n ih =>
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      symm
      let eL1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let eL2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp1 := measurePreserving_piFinSuccAbove μ 0
      have hmp2 := measurePreserving_piFinSuccAbove ν 0
      have hmap_prod :
          ((Measure.pi μ).prod (Measure.pi ν)).map (Prod.map eL1 eL2) =
            ((μ 0).prod (Measure.pi fun j ↦ μ j.succ)).prod
              ((ν 0).prod (Measure.pi fun j ↦ ν j.succ)) :=
        (hmp1.prod hmp2).map_eq
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre : (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹'
          Set.univ.pi s =
          Prod.map eL1 eL2 ⁻¹' {q | (q.1.1, q.2.1) ∈ s 0 ∧
            (fun j : Fin n ↦ (q.1.2 j, q.2.2 j)) ∈ Set.univ.pi fun (j : Fin n) ↦ s j.succ} := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.map_apply,
          Set.mem_ofPred_eq, Fin.forall_fin_succ, eL1, eL2]
        rfl
      have hzip_meas : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
          fun (j : Fin n) ↦ (q.1.2 j, q.2.2 j)) :=
        measurable_pi_iff.mpr fun j ↦ Measurable.prodMk
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      have hmeas_int : MeasurableSet {q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) |
          (q.1.1, q.2.1) ∈ s 0 ∧
            (fun j : Fin n ↦ (q.1.2 j, q.2.2 j)) ∈ Set.univ.pi fun (j : Fin n) ↦ s j.succ} := by
        refine MeasurableSet.inter ?_ ?_
        · exact (hs 0).preimage (Measurable.prodMk
            (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
        · exact (MeasurableSet.univ_pi fun (j : Fin n) ↦ hs j.succ).preimage hzip_meas
      rw [hpre, ← Measure.map_apply (eL1.measurable.prodMap eL2.measurable) hmeas_int, hmap_prod]
      have hswap : {q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) | (q.1.1, q.2.1) ∈ s 0 ∧
          (fun j : Fin n ↦ (q.1.2 j, q.2.2 j)) ∈ Set.univ.pi fun (j : Fin n) ↦ s j.succ} =
          (Equiv.prodProdProdComm ℝ (Fin n → ℝ) ℝ (Fin n → ℝ)) ⁻¹'
            (s 0 ×ˢ ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun j ↦ (p.1 j, p.2 j)) ⁻¹'
              Set.univ.pi fun (j : Fin n) ↦ s j.succ)) := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp
      have hcomm : Measure.map (Equiv.prodProdProdComm ℝ (Fin n → ℝ) ℝ (Fin n → ℝ))
          (((μ 0).prod (Measure.pi fun j ↦ μ j.succ)).prod
            ((ν 0).prod (Measure.pi fun j ↦ ν j.succ))) =
          ((μ 0).prod (ν 0)).prod
            ((Measure.pi fun j ↦ μ j.succ).prod (Measure.pi fun j ↦ ν j.succ)) :=
        prod_prod_comm_mp _ _ _ _
      have hcomm_meas : Measurable (Equiv.prodProdProdComm ℝ (Fin n → ℝ) ℝ (Fin n → ℝ)) :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      rw [hswap, ← Measure.map_apply hcomm_meas
        ((hs 0).prod ((MeasurableSet.univ_pi fun (j : Fin n) ↦ hs j.succ).preimage (by fun_prop))),
        hcomm, Measure.prod_prod, ← Measure.map_apply (by fun_prop)
          (MeasurableSet.univ_pi fun (j : Fin n) ↦ hs j.succ),
        ih (fun j ↦ μ j.succ) (fun j ↦ ν j.succ), Measure.pi_pi, Fin.prod_univ_succ]

/-- Normalized sum `(Z₁ + Z₂) / √2` of two independent `stdNormalVec d` vectors is
`stdNormalVec d`. -/
lemma stdNormalVec_sum_div_sqrt_two (d : ℕ) :
    ((stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).prod
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))).map
      (fun p ↦ (1 / Real.sqrt 2) • (p.1 + p.2)) =
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h1d : ((gaussianReal 0 (1 : ℝ≥0)).prod (gaussianReal 0 (1 : ℝ≥0))).map
      (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * (p.1 + p.2)) = gaussianReal 0 1 := by
    have hcomp : (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * (p.1 + p.2)) =
        (fun x : ℝ ↦ (1 / Real.sqrt 2) * x) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    change ((gaussianReal 0 (1 : ℝ≥0) ∗ gaussianReal 0 (1 : ℝ≥0))).map
      (fun x : ℝ ↦ (1 / Real.sqrt 2) * x) = gaussianReal 0 1
    rw [gaussianReal_conv_gaussianReal, gaussianReal_map_const_mul]
    congr 1
    · norm_num
    · ext; norm_num
  have hfun : ((stdNormalFun d).prod (stdNormalFun d)).map
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ (1 / Real.sqrt 2) * (p.1 i + p.2 i)) =
      stdNormalFun d := by
    have hcomp : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦
        (1 / Real.sqrt 2) * (p.1 i + p.2 i)) =
        (fun q : Fin d → ℝ × ℝ ↦ fun i ↦ (1 / Real.sqrt 2) * ((q i).1 + (q i).2)) ∘
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) := rfl
    dsimp [stdNormalFun]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      pi_prod_map_zip (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)]
    have hpm : Measure.map (fun q : Fin d → ℝ × ℝ ↦ fun i ↦
        (1 / Real.sqrt 2) * ((q i).1 + (q i).2))
        (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 (1 : ℝ≥0)).prod (gaussianReal 0 (1 : ℝ≥0))) =
        Measure.pi (fun _ : Fin d ↦ ((gaussianReal 0 (1 : ℝ≥0)).prod
          (gaussianReal 0 (1 : ℝ≥0))).map (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * (p.1 + p.2))) :=
      Measure.pi_map_pi (fun _ ↦
        ((continuous_const.mul (continuous_fst.add continuous_snd)).measurable).aemeasurable)
    rw [hpm]
    simp_rw [h1d]
  have hmp1 : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (stdNormalFun d) (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, stdNormalVec_coe d⟩
  have hmap_prod : ((stdNormalVec d : Measure _).prod (stdNormalVec d : Measure _)) =
      ((stdNormalFun d).prod (stdNormalFun d)).map
        (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) :=
    (hmp1.prod hmp1).map_eq.symm
  calc ((stdNormalVec d : Measure _).prod (stdNormalVec d : Measure _)).map
        (fun p ↦ (1 / Real.sqrt 2) • (p.1 + p.2))
      = ((stdNormalFun d).prod (stdNormalFun d)).map
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            WithLp.toLp 2 (fun i ↦ (1 / Real.sqrt 2) * (p.1 i + p.2 i))) := by
        rw [hmap_prod, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
    _ = (stdNormalFun d).map (WithLp.toLp 2) := by
        change ((stdNormalFun d).prod (stdNormalFun d)).map
          ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
            (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ (1 / Real.sqrt 2) * (p.1 i + p.2 i))) = _
        rw [← Measure.map_map (by fun_prop) (by fun_prop), hfun]
    _ = (stdNormalVec d : Measure _) := (stdNormalVec_coe d).symm

end StandardNormal

section GibbsMeasure

/-- Every `C¹` `m`-strongly convex `L`-smooth potential on a complete inner product space admits a
stationary point `x*` with `gradU x* = 0`. -/
lemma IsStronglyConvexSmooth.exists_grad_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    ∃ xStar : H, gradU xStar = 0 := by
  have hL0 := hU.hL_pos
  have hr0 : 0 ≤ 1 - m / L := by
    have : m / L ≤ 1 := (div_le_one hL0).mpr hU.hm_le_L
    linarith
  have hr1 : 1 - m / L < 1 := by
    have : 0 < m / L := div_pos hU.hm_pos hL0
    linarith
  let r : ℝ≥0 := ⟨1 - m / L, hr0⟩
  have hcontract : ContractingWith r (gradientStep (1 / L) gradU) := by
    refine ⟨hr1, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖gradientStep (1 / L) gradU x - gradientStep (1 / L) gradU y‖
        ≤ (1 - m * (1 / L)) * ‖x - y‖ := hU.gradientStep_lipschitz (by positivity) le_rfl x y
      _ = (r : ℝ) * ‖x - y‖ := by
        change (1 - m * (1 / L)) * ‖x - y‖ = (1 - m / L) * ‖x - y‖
        ring
  let xStar : H := hcontract.fixedPoint (gradientStep (1 / L) gradU)
  have hfix : gradientStep (1 / L) gradU xStar = xStar := hcontract.fixedPoint_isFixedPt
  refine ⟨xStar, ?_⟩
  have hsub : (1 / L) • gradU xStar = 0 := by
    have h0 : xStar - (1 / L) • gradU xStar = xStar := hfix
    rw [sub_eq_iff_eq_add] at h0
    have h1 : xStar + 0 = xStar + -((1 / L) • gradU xStar) := by
      simpa [sub_eq_add_neg] using h0.symm
    exact neg_eq_zero.mp (add_left_cancel h1).symm
  exact (smul_eq_zero.mp hsub).resolve_left (one_div_ne_zero hL0.ne')

/-- Volume-preserving / scaling change of variables `z ↦ x₀ + r • z` on
`EuclideanSpace ℝ (Fin d)` for `r > 0`. -/
lemma euclidean_volume_map_affine (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x₀ + r • z) =
      ENNReal.ofReal ((r ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • z) =
      (fun y ↦ x₀ + y) ∘ (fun z ↦ r • z) := rfl
  rw [hcomp, ← Measure.map_map (continuous_const_add x₀).measurable
      (continuous_const_smul r).measurable,
    Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
    Measure.map_smul (f := fun y ↦ x₀ + y) _
      (continuous_const_add x₀).measurable.aemeasurable,
    Measure.IsAddLeftInvariant.map_add_left_eq_self,
    abs_of_pos (inv_pos.mpr (pow_pos hr d))]

/-- Gaussian affine pushforward formula for integrals against `(volume : Measure E)`. -/
lemma euclidean_integral_affine_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : AEStronglyMeasurable f volume) :
    ∫ z : EuclideanSpace ℝ (Fin d), f (x₀ + r • z) ∂volume =
      (r ^ d)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), f y ∂volume := by
  have hmap : Measure.map (fun z ↦ x₀ + r • z) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((r ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    euclidean_volume_map_affine d x₀ hr
  have hf_map : AEStronglyMeasurable f
      (Measure.map (fun z ↦ x₀ + r • z) (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [hmap]
    exact hf.smul_measure _
  have h := integral_map (φ := fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • z)
    ((continuous_const_add x₀).comp (continuous_const_smul r)).measurable.aemeasurable hf_map
  change (∫ y, f y ∂((volume : Measure _).map (fun z ↦ x₀ + r • z))) =
      ∫ z, f (x₀ + r • z) ∂volume at h
  rw [← h, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

lemma euclidean_integrable_norm_pow_exp_neg_sq (d k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x - x₀‖ ^ 2))
      volume := by
  let r : ℝ := (Real.sqrt (2 * c))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr_sq : r ^ 2 * c = 1 / 2 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hc.ne']
  have hstd_eq := stdNormalVec_eq_withDensity d
  have hgauss : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖x₀ + r • z‖ ^ k * ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2))) volume := by
    have hpoly : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (2 : ℝ) ^ k * (‖x₀‖ ^ k + r ^ k * ‖z‖ ^ k))
        (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
      have hi1 := integrable_const (‖x₀‖ ^ k)
        (μ := (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))
      have hi2 := (stdNormalVec_norm_pow_integrable d k).const_mul (r ^ k)
      exact (hi1.add hi2).const_mul ((2 : ℝ) ^ k)
    have hnorm_std : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x₀ + r • z‖ ^ k)
        (stdNormalVec d : Measure _) := by
      refine hpoly.mono (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have h1 : ‖x₀ + r • z‖ ≤ ‖x₀‖ + r * ‖z‖ :=
        (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_of_nonneg hr.le])
      have h2 : ‖x₀‖ + r * ‖z‖ ≤ 2 * max ‖x₀‖ (r * ‖z‖) := by
        linarith [le_max_left ‖x₀‖ (r * ‖z‖), le_max_right ‖x₀‖ (r * ‖z‖)]
      calc ‖x₀ + r • z‖ ^ k
          ≤ (2 * max ‖x₀‖ (r * ‖z‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) k
        _ = (2 : ℝ) ^ k * (max ‖x₀‖ (r * ‖z‖)) ^ k := by ring
        _ ≤ (2 : ℝ) ^ k * (‖x₀‖ ^ k + r ^ k * ‖z‖ ^ k) := by
            gcongr
            rcases max_choice ‖x₀‖ (r * ‖z‖) with hm | hm <;> rw [hm]
            · linarith [show 0 ≤ r ^ k * ‖z‖ ^ k by positivity]
            · rw [mul_pow]; linarith [show 0 ≤ ‖x₀‖ ^ k by positivity]
    rw [hstd_eq, integrable_withDensity_iff (by fun_prop) (Filter.Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)] at hnorm_std
    have heq_real : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x₀ + r • z‖ ^ k *
        (ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2))).toReal) =
        fun z ↦ ‖x₀ + r • z‖ ^ k * ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2)) := by
      ext z; rw [ENNReal.toReal_ofReal (by positivity)]
    rw [heq_real] at hnorm_std
    exact hnorm_std
  have hgauss' : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖x₀ + r • z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2)) volume := by
    have hmul := hgauss.const_mul ((√(2 * Real.pi))⁻¹ ^ d)⁻¹
    have hne : (√(2 * Real.pi))⁻¹ ^ d ≠ 0 := by positivity
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((√(2 * Real.pi))⁻¹ ^ d)⁻¹ *
          (‖x₀ + r • z‖ ^ k * ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2)))) =
        fun z ↦ ‖x₀ + r • z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2) := by
      ext z
      calc ((√(2 * Real.pi))⁻¹ ^ d)⁻¹ *
            (‖x₀ + r • z‖ ^ k * ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2)))
          = (((√(2 * Real.pi))⁻¹ ^ d)⁻¹ * (√(2 * Real.pi))⁻¹ ^ d) *
              (‖x₀ + r • z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2)) := by ring
        _ = ‖x₀ + r • z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2) := by rw [inv_mul_cancel₀ hne, one_mul]
    rw [heq] at hmul
    exact hmul
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x₀ + r • z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2)) =
      fun z ↦ ‖x₀ + r • z‖ ^ k * Real.exp (-c * ‖(x₀ + r • z) - x₀‖ ^ 2) := by
    ext z
    congr 2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    calc -‖z‖ ^ 2 / 2 = -(1 / 2) * ‖z‖ ^ 2 := by ring
      _ = -(r ^ 2 * c) * ‖z‖ ^ 2 := by rw [hr_sq]
      _ = -c * (r ^ 2 * ‖z‖ ^ 2) := by ring
  rw [hcomp] at hgauss'
  have hmap := integrable_map_measure (μ := volume)
    (f := fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • z)
    (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x - x₀‖ ^ 2))
    (by fun_prop) (by fun_prop)
  have heq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ k * Real.exp (-c * ‖x - x₀‖ ^ 2)) (volume.map (fun z ↦ x₀ + r • z)) :=
    hmap.mpr hgauss'
  rw [euclidean_volume_map_affine d x₀ hr,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
    at heq
  exact heq

lemma euclidean_pos_integral_exp_neg_sq (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖x - x₀‖ ^ 2) ∂volume := by
  let r : ℝ := (Real.sqrt (2 * c))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr_sq : r ^ 2 * c = 1 / 2 := by
    dsimp [r]; rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hc.ne']
  have h1 : (∫ z : EuclideanSpace ℝ (Fin d),
      (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2) ∂volume) = 1 := by
    have hprob := measure_univ (μ := (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))
    rw [stdNormalVec_eq_withDensity d, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hprob
    have hi0 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ 0 * Real.exp (-(1 / 2) * ‖z - 0‖ ^ 2)) volume :=
      euclidean_integrable_norm_pow_exp_neg_sq d 0 0 (show (0 : ℝ) < 1 / 2 by norm_num)
    have hi : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2)) volume := by
      simpa [div_eq_mul_inv, neg_div, mul_comm] using hi0.const_mul ((√(2 * Real.pi))⁻¹ ^ d)
    have heq := ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have hof : ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d),
        (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2) ∂volume) = 1 := by
      simpa [div_eq_mul_inv, neg_div] using heq.trans hprob
    exact ENNReal.ofReal_eq_one.mp hof
  have h0 : 0 < ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume := by
    rw [integral_const_mul] at h1
    have hc_pos : 0 < (√(2 * Real.pi))⁻¹ ^ d := by positivity
    nlinarith
  have haff := euclidean_integral_affine_smul d x₀ hr
    (f := fun x ↦ Real.exp (-c * ‖x - x₀‖ ^ 2)) (by fun_prop)
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖(x₀ + r • z) - x₀‖ ^ 2)) =
      fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) := by
    ext z
    congr 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    calc -c * (r ^ 2 * ‖z‖ ^ 2) = -(r ^ 2 * c) * ‖z‖ ^ 2 := by ring
      _ = -(1 / 2) * ‖z‖ ^ 2 := by rw [hr_sq]
      _ = -‖z‖ ^ 2 / 2 := by ring
  rw [hcomp] at haff
  have hpos_pow : 0 < (r ^ d)⁻¹ := by positivity
  have hmul : 0 < (r ^ d)⁻¹ *
      ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖y - x₀‖ ^ 2) ∂volume := by
    rw [smul_eq_mul] at haff
    linarith
  exact (mul_pos_iff_of_pos_left hpos_pow).mp hmul

lemma IsStronglyConvexSmooth.continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hU.hasFDeriv x).continuousAt

lemma IsStronglyConvexSmooth.integrable_norm_pow_exp_neg {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-U x)) volume := by
  obtain ⟨xStar, hxStar⟩ := hU.exists_grad_eq_zero
  have hm0 := hU.hm_pos
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-U xStar) * (‖x‖ ^ k * Real.exp (-(m / 2) * ‖x - xStar‖ ^ 2))) volume :=
    (euclidean_integrable_norm_pow_exp_neg_sq d k xStar (by positivity)).const_mul _
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-U x)) := by
    have hc : Continuous U := hU.continuous
    fun_prop
  refine hdom.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hlo := hU.quad_lower xStar x
  rw [hxStar, inner_zero_left, add_zero] at hlo
  have hle : Real.exp (-U x) ≤ Real.exp (-U xStar) * Real.exp (-(m / 2) * ‖x - xStar‖ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ‖x‖ ^ k * Real.exp (-U x)
      ≤ ‖x‖ ^ k * (Real.exp (-U xStar) * Real.exp (-(m / 2) * ‖x - xStar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.exp (-U xStar) * (‖x‖ ^ k * Real.exp (-(m / 2) * ‖x - xStar‖ ^ 2)) := by ring

lemma IsStronglyConvexSmooth.integrable_exp_neg {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    Integrable (fun x ↦ Real.exp (-U x)) volume := by
  simpa using hU.integrable_norm_pow_exp_neg 0

lemma IsStronglyConvexSmooth.pos_integral_exp_neg {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    0 < ∫ x, Real.exp (-U x) ∂volume := by
  obtain ⟨xStar, hxStar⟩ := hU.exists_grad_eq_zero
  have hL0 := hU.hL_pos
  have hlo_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-U xStar) * Real.exp (-(L / 2) * ‖x - xStar‖ ^ 2)) volume := by
    simpa using (euclidean_integrable_norm_pow_exp_neg_sq d 0 xStar (by positivity)).const_mul
      (Real.exp (-U xStar))
  have hle : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-U xStar) * Real.exp (-(L / 2) * ‖x - xStar‖ ^ 2) ≤ Real.exp (-U x) := by
    intro x
    have hup := hU.quad_upper xStar x
    rw [hxStar, inner_zero_left, add_zero] at hup
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-U xStar) * Real.exp (-(L / 2) * ‖x - xStar‖ ^ 2) ∂volume := by
    rw [integral_const_mul]
    exact mul_pos (Real.exp_pos _) (euclidean_pos_integral_exp_neg_sq d xStar (by positivity))
  exact hpos.trans_le (integral_mono hlo_int hU.integrable_exp_neg hle)

/-- Gibbs normalizing constant `Z_U = ∫ exp (-U x) dx` on `EuclideanSpace ℝ (Fin d)`. -/
def gibbsPartition {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, Real.exp (-U x) ∂volume

/-- Unnormalized density `Z_U⁻¹ * exp (-U x)` of the Gibbs measure `π_U`. -/
def gibbsDensity {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gibbsPartition U)⁻¹ * Real.exp (-U x)

lemma gibbsDensity_nonneg {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gibbsDensity U x :=
  mul_nonneg (inv_nonneg.mpr hU.pos_integral_exp_neg.le) (Real.exp_pos _).le

/-- Gibbs probability measure `π_U(dx) = Z_U⁻¹ exp (-U x) dx` in `WassersteinPProbability 2 0`
for any `C¹` `m`-strongly convex `L`-smooth potential `U` on `EuclideanSpace ℝ (Fin d)`. -/
def gibbsMeasure {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) :
    WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) where
  toProbabilityMeasure :=
    ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity U x)), ⟨by
      have hc : Continuous U := hU.continuous
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hi : Integrable (gibbsDensity U) volume :=
        hU.integrable_exp_neg.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (gibbsDensity_nonneg U hU))]
      have hZ : gibbsPartition U ≠ 0 := hU.pos_integral_exp_neg.ne'
      simp only [gibbsDensity, integral_const_mul]
      change ENNReal.ofReal ((gibbsPartition U)⁻¹ * gibbsPartition U) = 1
      rw [inv_mul_cancel₀ hZ, ENNReal.ofReal_one]⟩⟩
  finiteMoment := by
    have hc : Continuous U := hU.continuous
    have hi2 : Integrable (fun x ↦ ‖x‖ ^ 2 * gibbsDensity U x) volume := by
      have h2 := hU.integrable_norm_pow_exp_neg 2
      simpa [gibbsDensity, mul_left_comm, mul_comm, mul_assoc] using
        h2.const_mul (gibbsPartition U)⁻¹
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (‖x‖ ^ 2) := by
      ext x; simp [edist_dist, dist_zero_right]
    change ∫⁻ x, edist x 0 ^ (2 : ℝ)
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity U x))) < ∞
    have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (gibbsDensity U x)) := by
      dsimp [gibbsDensity]; fun_prop
    rw [hpt, lintegral_withDensity_eq_lintegral_mul volume hg_meas (by fun_prop)]
    have hmul : (fun x ↦ ENNReal.ofReal (gibbsDensity U x) * ENNReal.ofReal (‖x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * gibbsDensity U x) := by
      ext x
      rw [← ENNReal.ofReal_mul (gibbsDensity_nonneg U hU x), mul_comm]
    change ∫⁻ x, ENNReal.ofReal (gibbsDensity U x) * ENNReal.ofReal (‖x‖ ^ 2) ∂volume < ∞
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (gibbsDensity_nonneg U hU x))]
    exact ENNReal.ofReal_lt_top

lemma gibbsMeasure_coe {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) :
    ((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity U x)) := rfl

lemma gibbsMeasure_norm_pow_integrable {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k)
      ((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hc : Continuous U := hU.continuous
  have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (gibbsDensity U x)) := by
    dsimp [gibbsDensity]; fun_prop
  rw [gibbsMeasure_coe, integrable_withDensity_iff hg_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun x ↦ ‖x‖ ^ k * gibbsDensity U x) volume := by
    simpa [gibbsDensity, mul_left_comm, mul_comm, mul_assoc] using
      (hU.integrable_norm_pow_exp_neg k).const_mul (gibbsPartition U)⁻¹
  simpa [ENNReal.toReal_ofReal (gibbsDensity_nonneg U hU _), mul_comm] using hi

/-- Density-ratio stability of `gibbsMeasure` in `W₂`: if `|U₁ x - U₂ x| ≤ δ` everywhere, then
`W₂(gibbsMeasure U₁, gibbsMeasure U₂)² ≤ 4 * (exp (2 * δ) - 1) * E_{π_{U₂}}[‖X‖²]`. -/
lemma gibbsMeasure_dist_sq_le [Fact ((1 : ℝ) ≤ 2)] {d : ℕ}
    {U₁ U₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU₁ gradU₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₁ L₁ m₂ L₂ δ : ℝ}
    (hU₁ : IsStronglyConvexSmooth U₁ gradU₁ m₁ L₁)
    (hU₂ : IsStronglyConvexSmooth U₂ gradU₂ m₂ L₂)
    (hδ0 : 0 ≤ δ) (hδ : ∀ x, |U₁ x - U₂ x| ≤ δ) :
    dist (gibbsMeasure U₁ hU₁) (gibbsMeasure U₂ hU₂) ^ 2 ≤
      4 * (Real.exp (2 * δ) - 1) *
        ∫ x, ‖x‖ ^ 2 ∂((gibbsMeasure U₂ hU₂).toProbabilityMeasure :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  let p₁ := gibbsDensity U₁
  let p₂ := gibbsDensity U₂
  have hc₁ : Continuous U₁ := hU₁.continuous
  have hc₂ : Continuous U₂ := hU₂.continuous
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := gibbsDensity_nonneg U₁ hU₁
  have hp₂_nn : ∀ x, 0 ≤ p₂ x := gibbsDensity_nonneg U₂ hU₂
  have hZ₁_pos : 0 < gibbsPartition U₁ := hU₁.pos_integral_exp_neg
  have hZ₂_pos : 0 < gibbsPartition U₂ := hU₂.pos_integral_exp_neg
  have hexp_lo : ∀ x, Real.exp (-δ) * Real.exp (-U₂ x) ≤ Real.exp (-U₁ x) := fun x ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hδ x)).2])
  have hexp_hi : ∀ x, Real.exp (-U₁ x) ≤ Real.exp δ * Real.exp (-U₂ x) := fun x ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hδ x)).1])
  have hZ_lo : Real.exp (-δ) * gibbsPartition U₂ ≤ gibbsPartition U₁ := by
    have hi := integral_mono (hU₂.integrable_exp_neg.const_mul _) hU₁.integrable_exp_neg hexp_lo
    simpa [gibbsPartition, integral_const_mul] using hi
  have hZ_hi : gibbsPartition U₁ ≤ Real.exp δ * gibbsPartition U₂ := by
    have hi := integral_mono hU₁.integrable_exp_neg (hU₂.integrable_exp_neg.const_mul _) hexp_hi
    simpa [gibbsPartition, integral_const_mul] using hi
  have hp_hi : ∀ x, p₁ x ≤ Real.exp (2 * δ) * p₂ x := fun x ↦ by
    have hinv : (gibbsPartition U₁)⁻¹ ≤ (Real.exp (-δ) * gibbsPartition U₂)⁻¹ :=
      inv_anti₀ (mul_pos (Real.exp_pos _) hZ₂_pos) hZ_lo
    calc p₁ x = (gibbsPartition U₁)⁻¹ * Real.exp (-U₁ x) := rfl
      _ ≤ (Real.exp (-δ) * gibbsPartition U₂)⁻¹ * (Real.exp δ * Real.exp (-U₂ x)) :=
          mul_le_mul hinv (hexp_hi x) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (2 * δ) * p₂ x := by
          rw [mul_inv, Real.exp_neg, inv_inv, show Real.exp (2 * δ) = Real.exp δ * Real.exp δ
            by rw [← Real.exp_add]; ring_nf]
          dsimp [p₂, gibbsDensity]; ring
  have hp_lo : ∀ x, Real.exp (-2 * δ) * p₂ x ≤ p₁ x := fun x ↦ by
    have hinv : (Real.exp δ * gibbsPartition U₂)⁻¹ ≤ (gibbsPartition U₁)⁻¹ :=
      inv_anti₀ hZ₁_pos hZ_hi
    calc Real.exp (-2 * δ) * p₂ x
        = (Real.exp δ * gibbsPartition U₂)⁻¹ * (Real.exp (-δ) * Real.exp (-U₂ x)) := by
          rw [mul_inv, Real.exp_neg, show -2 * δ = -(δ + δ) by ring, Real.exp_neg, Real.exp_add,
            mul_inv]
          dsimp [p₂, gibbsDensity]; ring
      _ ≤ (gibbsPartition U₁)⁻¹ * Real.exp (-U₁ x) :=
          mul_le_mul hinv (hexp_lo x) (by positivity) (inv_nonneg.mpr hZ₁_pos.le)
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min (p₁ x) (p₂ x)
  let r₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p₁ x - m x
  let r₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p₂ x - m x
  have hm_nn : ∀ x, 0 ≤ m x := fun x ↦ le_min (hp₁_nn x) (hp₂_nn x)
  have hr₁_nn : ∀ x, 0 ≤ r₁ x := fun x ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ x, 0 ≤ r₂ x := fun x ↦ sub_nonneg.mpr (min_le_right _ _)
  have hr₁_le : ∀ x, r₁ x ≤ (Real.exp (2 * δ) - 1) * p₂ x := fun x ↦ by
    dsimp [r₁, m]
    rcases le_total (p₁ x) (p₂ x) with h | h
    · rw [min_eq_left h, sub_self]
      exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (hp₂_nn x)
    · rw [min_eq_right h]
      linarith [hp_hi x]
  have hr₂_le : ∀ x, r₂ x ≤ (Real.exp (2 * δ) - 1) * p₂ x := fun x ↦ by
    dsimp [r₂, m]
    rcases le_total (p₁ x) (p₂ x) with h | h
    · rw [min_eq_left h]
      have h1 : 1 - Real.exp (-2 * δ) ≤ Real.exp (2 * δ) - 1 := by
        have hpos : Real.exp (-2 * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hprod : Real.exp (-2 * δ) * (Real.exp (2 * δ) - 1) = 1 - Real.exp (-2 * δ) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; simp
        rw [← hprod]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp (by linarith))) hpos
      calc p₂ x - p₁ x ≤ (1 - Real.exp (-2 * δ)) * p₂ x := by linarith [hp_lo x]
        _ ≤ (Real.exp (2 * δ) - 1) * p₂ x := mul_le_mul_of_nonneg_right h1 (hp₂_nn x)
    · rw [min_eq_right h, sub_self]
      exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (hp₂_nn x)
  have hp₁_int : Integrable p₁ volume := hU₁.integrable_exp_neg.const_mul _
  have hp₂_int : Integrable p₂ volume := hU₂.integrable_exp_neg.const_mul _
  have hm_int : Integrable m volume :=
    hp₂_int.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hm_nn x), Real.norm_of_nonneg (hp₂_nn x)]
      exact min_le_right _ _)
  have hr₁_int : Integrable r₁ volume := hp₁_int.sub hm_int
  have hr₂_int : Integrable r₂ volume := hp₂_int.sub hm_int
  have hp₁_univ : ∫ x, p₁ x ∂volume = 1 := by
    change ∫ x, (gibbsPartition U₁)⁻¹ * Real.exp (-U₁ x) ∂volume = 1
    rw [integral_const_mul]
    change (gibbsPartition U₁)⁻¹ * gibbsPartition U₁ = 1
    exact inv_mul_cancel₀ hZ₁_pos.ne'
  have hp₂_univ : ∫ x, p₂ x ∂volume = 1 := by
    change ∫ x, (gibbsPartition U₂)⁻¹ * Real.exp (-U₂ x) ∂volume = 1
    rw [integral_const_mul]
    change (gibbsPartition U₂)⁻¹ * gibbsPartition U₂ = 1
    exact inv_mul_cancel₀ hZ₂_pos.ne'
  let η : ℝ := ∫ x, r₁ x ∂volume
  have hη_eq : ∫ x, r₂ x ∂volume = η := by
    dsimp [η, r₁, r₂]
    rw [integral_sub hp₂_int hm_int, integral_sub hp₁_int hm_int, hp₁_univ, hp₂_univ]
  have hη_nn : 0 ≤ η := integral_nonneg hr₁_nn
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · have hr₁_ae : r₁ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hr₁_nn) hr₁_int).mp
        hη0.symm
    have hr₂_ae : r₂ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hr₂_nn) hr₂_int).mp
        (hη_eq.trans hη0.symm)
    have hp_ae : p₁ =ᵐ[volume] p₂ := by
      filter_upwards [hr₁_ae, hr₂_ae] with x hx1 hx2
      dsimp [r₁, r₂] at hx1 hx2
      linarith
    have heq_m : (gibbsMeasure U₁ hU₁).toProbabilityMeasure =
        (gibbsMeasure U₂ hU₂).toProbabilityMeasure := by
      apply Subtype.ext
      change volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity U₁ x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity U₂ x))
      refine withDensity_congr_ae ?_
      filter_upwards [hp_ae] with x hx
      dsimp only [p₁, p₂] at hx
      rw [hx]
    have heq : gibbsMeasure U₁ hU₁ = gibbsMeasure U₂ hU₂ :=
      WassersteinPProbability.ext heq_m
    rw [heq, dist_self, zero_pow two_ne_zero]
    have hnn_int : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂((gibbsMeasure U₂ hU₂).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin d))) := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn_exp : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    positivity
  · let ν₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (m x))
    let ν₁ := volume.withDensity (fun x ↦ ENNReal.ofReal (r₁ x))
    let ν₂ := volume.withDensity (fun x ↦ ENNReal.ofReal (r₂ x))
    have hν₁_univ : ν₁ univ = ENNReal.ofReal η := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hr₁_int (Filter.Eventually.of_forall hr₁_nn)]
    have hν₂_univ : ν₂ univ = ENNReal.ofReal η := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hr₂_int (Filter.Eventually.of_forall hr₂_nn),
        hη_eq]
    have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by rw [hν₁_univ]; exact ENNReal.ofReal_lt_top⟩
    have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by rw [hν₂_univ]; exact ENNReal.ofReal_lt_top⟩
    have hν₁_sf : SFinite ν₁ := inferInstance
    have hν₂_sf : SFinite ν₂ := inferInstance
    let π := ν₀.map (fun x ↦ (x, x)) + ENNReal.ofReal η⁻¹ • (ν₁.prod ν₂)
    have hp₁_meas : Measurable p₁ := by
      dsimp [p₁, gibbsDensity]
      exact measurable_const.mul (Real.continuous_exp.comp hc₁.neg).measurable
    have hp₂_meas : Measurable p₂ := by
      dsimp [p₂, gibbsDensity]
      exact measurable_const.mul (Real.continuous_exp.comp hc₂.neg).measurable
    have hm_meas : Measurable (fun x ↦ ENNReal.ofReal (m x)) :=
      ENNReal.measurable_ofReal.comp (hp₁_meas.min hp₂_meas)
    have hr₁_meas : Measurable (fun x ↦ ENNReal.ofReal (r₁ x)) :=
      ENNReal.measurable_ofReal.comp (hp₁_meas.sub (hp₁_meas.min hp₂_meas))
    have hr₂_meas : Measurable (fun x ↦ ENNReal.ofReal (r₂ x)) :=
      ENNReal.measurable_ofReal.comp (hp₂_meas.sub (hp₁_meas.min hp₂_meas))
    have hcanc : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne',
        ENNReal.ofReal_one]
    have hfst : π.map Prod.fst =
        (↑(gibbsMeasure U₁ hU₁).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Measure.map_add _ _ measurable_fst, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_smul (f := Prod.fst) _ measurable_fst.aemeasurable,
        @Measure.map_fst_prod _ _ _ _ ν₁ ν₂ hν₂_sf,
        hν₂_univ, smul_smul, hcanc, one_smul]
      change ν₀.map id + ν₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))
      rw [Measure.map_id, ← withDensity_add_left hm_meas]
      congr 1; ext x
      change ENNReal.ofReal (m x) + ENNReal.ofReal (r₁ x) = ENNReal.ofReal (p₁ x)
      rw [← ENNReal.ofReal_add (hm_nn x) (hr₁_nn x)]
      congr 1; dsimp [r₁]; ring
    have hsnd : π.map Prod.snd =
        (↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Measure.map_add _ _ measurable_snd, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_smul (f := Prod.snd) _ measurable_snd.aemeasurable,
        @Measure.map_snd_prod _ _ _ _ ν₁ ν₂ hν₂_sf,
        hν₁_univ, smul_smul, hcanc, one_smul]
      change ν₀.map id + ν₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))
      rw [Measure.map_id, ← withDensity_add_left hm_meas]
      congr 1; ext x
      change ENNReal.ofReal (m x) + ENNReal.ofReal (r₂ x) = ENNReal.ofReal (p₂ x)
      rw [← ENNReal.ofReal_add (hm_nn x) (hr₂_nn x)]
      congr 1; dsimp [r₂]; ring
    have hcp : IsCoupling π
        (↑(gibbsMeasure U₁ hU₁).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        (↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) :=
      ⟨hfst, hsnd⟩
    have hcost_le : wassersteinPCost 2
        (↑(gibbsMeasure U₁ hU₁).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        (↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (4 * (Real.exp (2 * δ) - 1)) *
          ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (Fin d)))) := by
      have hdiag0 : ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(ν₀.map (fun x ↦ (x, x))) = 0 := by
        rw [lintegral_map (by fun_prop) (by fun_prop)]
        simp
      have hprod_le : ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(ν₁.prod ν₂) ≤
          (∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂ν₁) * ν₂ univ +
            ν₁ univ * ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν₂ := by
        have hpt (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
            edist w.1 w.2 ^ (2 : ℝ) ≤
              ENNReal.ofReal (2 * ‖w.1‖ ^ 2) + ENNReal.ofReal (2 * ‖w.2‖ ^ 2) := by
          rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have htri : ‖w.1 - w.2‖ ≤ ‖w.1‖ + ‖w.2‖ := norm_sub_le _ _
          have hsq : ‖w.1 - w.2‖ ^ 2 ≤ (‖w.1‖ + ‖w.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖w.1‖ - ‖w.2‖)]
        calc ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(ν₁.prod ν₂)
            ≤ ∫⁻ w, (ENNReal.ofReal (2 * ‖w.1‖ ^ 2) + ENNReal.ofReal (2 * ‖w.2‖ ^ 2))
                ∂(ν₁.prod ν₂) := lintegral_mono hpt
          _ = (∫⁻ w, ENNReal.ofReal (2 * ‖w.1‖ ^ 2) ∂(ν₁.prod ν₂)) +
                ∫⁻ w, ENNReal.ofReal (2 * ‖w.2‖ ^ 2) ∂(ν₁.prod ν₂) :=
              lintegral_add_left (by fun_prop) _
          _ = (∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂ν₁) * ν₂ univ +
                ν₁ univ * ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν₂ := by
              congr 1
              · rw [@lintegral_prod _ _ _ _ ν₁ ν₂ hν₂_sf _ (by fun_prop)]
                simp_rw [lintegral_const]
                exact lintegral_mul_const _ (by fun_prop)
              · rw [@lintegral_prod _ _ _ _ ν₁ ν₂ hν₂_sf _ (by fun_prop)]
                simp [lintegral_const, mul_comm]
      have hterm1 : ∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂ν₁ ≤
          ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1)) *
            ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
              Measure (EuclideanSpace ℝ (Fin d))) := by
        have hp₂_ofReal_meas : Measurable (fun x ↦ ENNReal.ofReal (p₂ x)) :=
          ENNReal.measurable_ofReal.comp hp₂_meas
        rw [lintegral_withDensity_eq_lintegral_mul volume hr₁_meas (by fun_prop),
          gibbsMeasure_coe]
        change _ ≤ ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1)) *
          ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x)))
        rw [lintegral_withDensity_eq_lintegral_mul volume hp₂_ofReal_meas (by fun_prop),
          ← lintegral_const_mul _ (by fun_prop)]
        have hpos_exp : 0 ≤ 2 * (Real.exp (2 * δ) - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
        refine lintegral_mono fun x ↦ ?_
        dsimp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hr₁_nn x),
          ← ENNReal.ofReal_mul (hp₂_nn x),
          ← ENNReal.ofReal_mul hpos_exp]
        apply ENNReal.ofReal_le_ofReal
        calc r₁ x * (2 * ‖x‖ ^ 2)
            ≤ ((Real.exp (2 * δ) - 1) * p₂ x) * (2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hr₁_le x) (by positivity)
          _ = 2 * (Real.exp (2 * δ) - 1) * (p₂ x * ‖x‖ ^ 2) := by ring
      have hterm2 : ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν₂ ≤
          ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1)) *
            ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
              Measure (EuclideanSpace ℝ (Fin d))) := by
        have hp₂_ofReal_meas : Measurable (fun x ↦ ENNReal.ofReal (p₂ x)) :=
          ENNReal.measurable_ofReal.comp hp₂_meas
        rw [lintegral_withDensity_eq_lintegral_mul volume hr₂_meas (by fun_prop),
          gibbsMeasure_coe]
        change _ ≤ ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1)) *
          ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x)))
        rw [lintegral_withDensity_eq_lintegral_mul volume hp₂_ofReal_meas (by fun_prop),
          ← lintegral_const_mul _ (by fun_prop)]
        have hpos_exp : 0 ≤ 2 * (Real.exp (2 * δ) - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
        refine lintegral_mono fun x ↦ ?_
        dsimp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hr₂_nn x),
          ← ENNReal.ofReal_mul (hp₂_nn x),
          ← ENNReal.ofReal_mul hpos_exp]
        apply ENNReal.ofReal_le_ofReal
        calc r₂ x * (2 * ‖x‖ ^ 2)
            ≤ ((Real.exp (2 * δ) - 1) * p₂ x) * (2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hr₂_le x) (by positivity)
          _ = 2 * (Real.exp (2 * δ) - 1) * (p₂ x * ‖x‖ ^ 2) := by ring
      have hnorm2_int :
          ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (Fin d))) =
          ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
            Measure (EuclideanSpace ℝ (Fin d)))) :=
        (ofReal_integral_eq_lintegral_ofReal (gibbsMeasure_norm_pow_integrable U₂ hU₂ 2)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      calc wassersteinPCost 2 _ _
          ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂π := wassersteinPCost_le_lintegral hcp
        _ = (∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(ν₀.map (fun x ↦ (x, x)))) +
              ENNReal.ofReal η⁻¹ * ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(ν₁.prod ν₂) := by
            simp [π, lintegral_add_measure, lintegral_smul_measure]
        _ ≤ 0 + ENNReal.ofReal η⁻¹ *
              ((∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂ν₁) * ν₂ univ +
                ν₁ univ * ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν₂) := by
            rw [hdiag0]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        _ = ∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂ν₁ +
              ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν₂ := by
            rw [zero_add, hν₁_univ, hν₂_univ, mul_add]
            congr 1
            · rw [mul_comm (ENNReal.ofReal η⁻¹), mul_assoc, mul_comm (ENNReal.ofReal η), hcanc,
                mul_one]
            · rw [← mul_assoc, hcanc, one_mul]
        _ ≤ (ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1)) +
              ENNReal.ofReal (2 * (Real.exp (2 * δ) - 1))) *
              ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(↑(gibbsMeasure U₂ hU₂).toProbabilityMeasure :
                Measure (EuclideanSpace ℝ (Fin d))) := by
            rw [add_mul]; exact add_le_add hterm1 hterm2
        _ = ENNReal.ofReal (4 * (Real.exp (2 * δ) - 1)) *
              ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂((gibbsMeasure U₂ hU₂).toProbabilityMeasure :
                Measure (EuclideanSpace ℝ (Fin d)))) := by
            rw [← hnorm2_int, ← ENNReal.ofReal_add
              (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by linarith))))
              (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by linarith))))]
            ring_nf
    rw [show dist (gibbsMeasure U₁ hU₁) (gibbsMeasure U₂ hU₂) ^ 2 =
        dist (gibbsMeasure U₁ hU₁) (gibbsMeasure U₂ hU₂) ^ (2 : ℝ) from (Real.rpow_two _).symm,
      WassersteinPProbability.dist_rpow_eq_cost]
    have hnn_exp : 0 ≤ 4 * (Real.exp (2 * δ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
    have hnn_int : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂((gibbsMeasure U₂ hU₂).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin d))) := integral_nonneg fun _ ↦ sq_nonneg _
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hcost_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn_exp, ENNReal.toReal_ofReal hnn_int] at hreal

end GibbsMeasure

end OptimizationDynamics.Transport

