/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments
public import OptimizationDynamics.Probability.Multidim.BrownianSystem

/-! # Independent Filtered Multidimensional Brownian Systems (`16.08`)

This module defines `IsIndepCexpFilteredBrownian`, strengthening `IsOrthogonalFilteredBrownian` from
pairwise orthogonality to full joint Gaussian increment independence via the complex exponential
martingale identity, and proves that the canonical `m`-fold product Wiener space satisfies it.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim


section IndepBrownian

variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- Exact complex Gaussian exponential moment: for `X ~ N(0, v)` and any `c : ℂ`,
`𝔼[exp(c X)] = exp(c² v / 2)`. -/
private theorem integral_cexp_gaussianReal {v : ℝ≥0} (c : ℂ) :
    ∫ x : ℝ, Complex.exp (c * (x : ℂ)) ∂(gaussianReal 0 v) =
      Complex.exp (c ^ 2 * (v : ℂ) / 2) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let a : ℝ := c.re
    let b : ℝ := c.im
    have hc_eq : c = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have h_tilt : gaussianReal (a * (v : ℝ)) v =
        (gaussianReal 0 v).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (a * x - a ^ 2 * (v : ℝ) / 2))) := by
      have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
      ext s hs
      rw [withDensity_apply _ hs, gaussianReal_of_var_ne_zero _ hv,
        gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ hs,
        setLIntegral_withDensity_eq_setLIntegral_mul _
          (by fun_prop) (by fun_prop) hs]
      refine setLIntegral_congr_fun hs fun x _ ↦ ?_
      simp only [Pi.mul_apply, gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      congr 1
      simp only [gaussianPDFReal, sub_zero]
      rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      congr 2
      have h_v : (v : ℝ) ≠ 0 := hv_ne
      field_simp [h_v]; ring
    have h_int_eq :
        ∫ x : ℝ, Complex.exp (c * (x : ℂ)) ∂(gaussianReal 0 v) =
          Complex.exp ((a ^ 2 * (v : ℝ) / 2 : ℝ) : ℂ) *
            charFun (gaussianReal (a * (v : ℝ)) v) b := by
      rw [charFun_apply_real, h_tilt, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hc_eq]
      push_cast
      ring
    rw [h_int_eq, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    rw [hc_eq]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- Integrability of `exp(c X)` under `gaussianReal 0 v` for any `c : ℂ`. -/
private theorem integrable_cexp_gaussianReal {v : ℝ≥0} (c : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (gaussianReal 0 v) := by
  have hnorm : (fun x : ℝ ↦ ‖Complex.exp (c * (x : ℂ))‖) =
      fun x : ℝ ↦ Real.exp (c.re * x) := by
    ext x
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hint_real : Integrable (fun x : ℝ ↦ Real.exp (c.re * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal c.re
  exact (integrable_norm_iff (by fun_prop)).mp (by rwa [hnorm])

/-- An `m`-dimensional filtered Brownian system with jointly independent Gaussian increments
`W_v - W_u ~ N(0, (v - u) I_m)` independent of `ℱ u`. -/
structure IsIndepCexpFilteredBrownian {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : Fin m → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop extends
    IsOrthogonalFilteredBrownian W ℱ μ where
  /-- Joint complex exponential martingale identity for increments past `ℱ u`. -/
  setIntegral_cexp_increment : ∀ {u v : ℝ≥0}, u ≤ v →
    ∀ {A : Set Ω}, MeasurableSet[ℱ u] A → ∀ (c : Fin m → ℂ),
      ∫ ω in A, Complex.exp (∑ j : Fin m, c j * ((W j v ω - W j u ω : ℝ) : ℂ)) ∂μ =
        ((μ.real A : ℝ) : ℂ) *
          Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)

/-- For a sorted list of times,
`∑_{r} (s_r - s_{r-1}) * (∑_{q ≥ r} t_q)² = ∑_{p, q} t_p t_q min(s_p, s_q)`. -/
private theorem sum_step_mul_tail_sq {n : ℕ} (s : Fin n → ℝ≥0) (hs : Monotone s)
    (t : Fin n → ℝ) :
    ∑ r : Fin n,
        ((s r - if _h : r.val = 0 then (0 : ℝ≥0) else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) *
          (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q), t q) ^ 2 =
      ∑ p : Fin n, ∑ q : Fin n, t p * t q * (min (s p) (s q) : ℝ) := by
  have htel (k : Fin n) :
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
          ((s r - if h : r.val = 0 then (0 : ℝ≥0) else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) =
        (s k : ℝ) := by
    induction hn : k.val generalizing k with
    | zero =>
      have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ k) = {k} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hr ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
      rw [hf, Finset.sum_singleton, dite_eq_left hn, tsub_zero]
    | succ d ih =>
      let prev : Fin n := ⟨d, by omega⟩
      have hprev_lt : prev < k := by change d < k.val; omega
      have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ k) =
          insert k (Finset.univ.filter (fun r : Fin n ↦ r ≤ prev)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hr
          by_cases heq : r = k
          · exact Or.inl heq
          · right; change r.val ≤ d
            have : r.val < k.val := lt_of_le_of_ne hr (fun h ↦ heq (Fin.ext h))
            omega
        · rintro (rfl | hr)
          · exact le_rfl
          · exact hr.trans hprev_lt.le
      have hk_not : k ∉ Finset.univ.filter (fun r : Fin n ↦ r ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hprev_lt
      rw [hf, Finset.sum_insert hk_not, ih prev rfl, dite_eq_right (by omega)]
      have hpeq : (⟨k.val - 1, by omega⟩ : Fin n) = prev := Fin.ext (show k.val - 1 = d by omega)
      rw [hpeq, NNReal.coe_sub (hs hprev_lt.le)]; ring
  calc ∑ r : Fin n,
        ((s r - if _h : r.val = 0 then (0 : ℝ≥0) else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) *
          (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q), t q) ^ 2
      = ∑ r : Fin n, ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ r ≤ p),
          ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q),
            t p * t q *
              ((s r - if h : r.val = 0 then (0 : ℝ≥0)
                else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : Fin n, ∑ q : Fin n, t p * t q *
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ min p q),
            ((s r - if h : r.val = 0 then (0 : ℝ≥0)
              else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) := by
        have hstep (r : Fin n) :
            ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ r ≤ p),
              ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q),
                t p * t q *
                  ((s r - if h : r.val = 0 then (0 : ℝ≥0)
                    else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ) =
            ∑ p : Fin n, ∑ q : Fin n,
              if r ≤ min p q then
                t p * t q *
                  ((s r - if h : r.val = 0 then (0 : ℝ≥0)
                    else s ⟨r.val - 1, by omega⟩ : ℝ≥0) : ℝ)
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hrp : r ≤ p
          · rw [ite_eq_left hrp, Finset.sum_filter]
            exact Finset.sum_congr rfl fun q _ ↦ by simp [hrp]
          · rw [ite_eq_right hrp]
            exact (Finset.sum_eq_zero fun q _ ↦ by simp [hrp]).symm
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ p : Fin n, ∑ q : Fin n, t p * t q * (min (s p) (s q) : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [htel (min p q), hs.map_min, NNReal.coe_min]

/-- Recover joint Gaussian increment law on `A ∈ ℱ u` from the complex exponential identity. -/
theorem map_increment_pi_gaussian_of_cexp [IsProbabilityMeasure μ]
    (hmeas : ∀ (j : Fin m) (t : ℝ≥0), Measurable (W j t))
    (hcexp : ∀ {u v : ℝ≥0}, u ≤ v →
      ∀ {A : Set Ω}, MeasurableSet[ℱ u] A → ∀ (c : Fin m → ℂ),
        ∫ ω in A, Complex.exp (∑ j : Fin m, c j * ((W j v ω - W j u ω : ℝ) : ℂ)) ∂μ =
          ((μ.real A : ℝ) : ℂ) *
            Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2))
    {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    (μ.restrict A).map (fun ω (j : Fin m) ↦ W j v ω - W j u ω) =
      μ A • Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (v - u)) := by
  let ν₁ : Measure (Fin m → ℝ) := (μ.restrict A).map (fun ω j ↦ W j v ω - W j u ω)
  let ν₂ : Measure (Fin m → ℝ) := μ A • Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (v - u))
  have hmeas_inc : Measurable (fun ω (j : Fin m) ↦ W j v ω - W j u ω) :=
    measurable_pi_iff.mpr fun j ↦ (hmeas j v).sub (hmeas j u)
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν₂ := ⟨by simp [ν₂, Measure.smul_apply, measure_univ, measure_lt_top]⟩
  let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.toMeasurableEquiv
  suffices hE : ν₁.map e = ν₂.map e by
    have := congrArg (Measure.map e.symm) hE
    simpa [Measure.map_map e.symm.measurable e.measurable] using this
  have : IsFiniteMeasure (ν₁.map e) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν₂.map e) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h1 : charFun (ν₁.map e) t =
      ∫ ω in A, Complex.exp
        (∑ j : Fin m, (Complex.I * (t j : ℂ)) * ((W j v ω - W j u ω : ℝ) : ℂ)) ∂μ := by
    rw [charFun_apply, integral_map e.measurable.aemeasurable (by fun_prop),
      integral_map hmeas_inc.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [e]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1
    simp only [star_trivial, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph]
    change Complex.ofReal (∑ j : Fin m, t.ofLp j * (W j v ω - W j u ω)) * Complex.I = _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have h2 : charFun (ν₂.map e) t =
      ((μ.real A : ℝ) : ℂ) *
        Complex.exp (((v - u : ℝ≥0) : ℂ) *
          (∑ j : Fin m, (Complex.I * (t j : ℂ)) ^ 2) / 2) := by
    rw [charFun_apply, integral_map e.measurable.aemeasurable (by fun_prop)]
    dsimp only [ν₂]
    rw [integral_smul_measure, Complex.real_smul]
    congr 1
    have h_eq : (fun x : Fin m → ℝ ↦
        Complex.exp ((inner ℝ (e x) t : ℂ) * Complex.I)) =
        fun x : Fin m → ℝ ↦
          ∏ j : Fin m, Complex.exp ((Complex.I * (t j : ℂ)) * (x j : ℂ)) := by
      ext x; rw [← Complex.exp_sum]; congr 1
      dsimp only [e]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Homeomorph.toMeasurableEquiv_coe,
        ContinuousLinearEquiv.coe_toHomeomorph]
      change Complex.ofReal (∑ j : Fin m, t.ofLp j * x j) * Complex.I = _
      rw [Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [h_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (x : ℝ) ↦
      Complex.exp ((Complex.I * (t j : ℂ)) * (x : ℂ)))]
    simp_rw [integral_cexp_gaussianReal, ← Complex.exp_sum]
    congr 1; rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  exact hcexp huv hA (fun j ↦ Complex.I * (t j : ℂ))

/-- Recover `IsIndepCexpFilteredBrownian` from the complex exponential increment identity, path
continuity, adaptedness, and `W_j(0) = 0` a.s. on a probability space. -/
theorem isIndepFilteredBrownian_of_cexp [IsProbabilityMeasure μ]
    (hcont : ∀ (j : Fin m) (ω : Ω), Continuous (fun t : ℝ≥0 ↦ W j t ω))
    (hadapt : ∀ (j : Fin m) (t : ℝ≥0), StronglyMeasurable[ℱ t] (W j t))
    (hzero : ∀ j : Fin m, ∀ᵐ ω ∂μ, W j 0 ω = 0)
    (hcexp : ∀ {u v : ℝ≥0}, u ≤ v →
      ∀ {A : Set Ω}, MeasurableSet[ℱ u] A → ∀ (c : Fin m → ℂ),
        ∫ ω in A, Complex.exp (∑ j : Fin m, c j * ((W j v ω - W j u ω : ℝ) : ℂ)) ∂μ =
          ((μ.real A : ℝ) : ℂ) *
            Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)) :
    IsIndepCexpFilteredBrownian W ℱ μ := by
  have hmeas (j : Fin m) (t : ℝ≥0) : Measurable (W j t) :=
    ((hadapt j t).mono (ℱ.le t)).measurable
  have h_joint {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :=
    map_increment_pi_gaussian_of_cexp hmeas hcexp huv hA
  have h_coord_joint (j : Fin m) {u v : ℝ≥0} (huv : u ≤ v)
      {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      (μ.restrict A).map (fun ω ↦ W j v ω - W j u ω) = μ A • gaussianReal 0 (v - u) := by
    have hm_pi : Measurable (fun ω (k : Fin m) ↦ W k v ω - W k u ω) :=
      measurable_pi_iff.mpr fun k ↦ (hmeas k v).sub (hmeas k u)
    have hmap := congrArg (Measure.map (Function.eval j)) (h_joint huv hA)
    rw [Measure.map_map (measurable_pi_apply j) hm_pi,
      Measure.map_smul (μ A) (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 (v - u)) j).map_eq] at hmap
    exact hmap
  have h_indep (j : Fin m) {u v : ℝ≥0} (huv : u ≤ v) :
      Indep (MeasurableSpace.comap (fun ω ↦ W j v ω - W j u ω) inferInstance) (ℱ u) μ := by
    rw [Indep_iff]
    rintro E A ⟨B, hB, rfl⟩ hA
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν B) (h_coord_joint j huv hA)
    have h2 := congrArg (fun ν : Measure ℝ ↦ ν B) (h_coord_joint j huv MeasurableSet.univ)
    simp only [Measure.restrict_univ, Measure.smul_apply, smul_eq_mul, measure_univ, one_mul]
      at h1 h2
    have hms : Measurable (fun ω ↦ W j v ω - W j u ω) := (hmeas j v).sub (hmeas j u)
    rw [Measure.map_apply hms hB, Measure.restrict_apply (hms hB)] at h1
    rw [Measure.map_apply hms hB] at h2
    exact h1.trans (by rw [← h2, mul_comm])
  have h_brownian (j : Fin m) : IsFilteredPreBrownian (W j) ℱ μ := by
    have h_hasLaw (I : Finset ℝ≥0) :
        HasLaw (fun ω ↦ I.restrict (W j · ω)) (gaussianProjectiveFamily I) μ := by
      have hm_res : Measurable (fun ω (i : I) ↦ W j i.val ω) :=
        measurable_pi_iff.mpr fun i ↦ hmeas j i.val
      refine ⟨hm_res.aemeasurable, ?_⟩
      let n := I.card
      let eI : Fin n ≃ I := (I.orderIsoOfFin rfl).toEquiv
      let s : Fin n → ℝ≥0 := fun r ↦ (eI r).val
      have hs : Monotone s := (I.orderIsoOfFin rfl).monotone
      let φ : (I → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eI.symm).trans
          (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv
      suffices hφ : (μ.map (fun ω (i : I) ↦ W j i.val ω)).map φ =
          (gaussianProjectiveFamily I).map φ by
        have h := congrArg (Measure.map φ.symm) hφ
        rw [Measure.map_map φ.symm.measurable φ.measurable,
          Measure.map_map φ.symm.measurable φ.measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h
        exact h
      have : IsFiniteMeasure ((μ.map (fun ω (i : I) ↦ W j i.val ω)).map φ) :=
        Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ((gaussianProjectiveFamily I).map φ) :=
        Measure.isFiniteMeasure_map _ _
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      have h_rhs : charFun ((gaussianProjectiveFamily I).map φ) t =
          Complex.exp (- ((∑ p : Fin n, ∑ q : Fin n,
            t p * t q * (min (s p) (s q) : ℝ) : ℝ) : ℂ) / 2) := by
        have hB0 := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw I
        have hB0_eq : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·)) =
            gaussianProjectiveFamily I := hB0.map_eq
        rw [← hB0_eq, charFun_apply, integral_map φ.measurable.aemeasurable (by fun_prop),
          integral_map hB0.aemeasurable (by fun_prop)]
        have h_law_gauss : HasGaussianLaw (fun ω : C(ℝ≥0, ℝ) ↦
            ∑ p : Fin n, ω (s p) * t p) wienerMeasure := by
          have hgp := isBrownianReal_wienerMeasure.toIsPreBrownianReal.isGaussianProcess
          let L : (I → ℝ) →L[ℝ] ℝ :=
            ∑ p : Fin n, (t p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (eI p)
          have hmap := (hgp.hasGaussianLaw I).map_of_measurable L L.continuous.measurable
          refine hmap.congr (ae_of_all _ fun ω ↦ ?_)
          simp only [Function.comp_apply, L, sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, s]
          exact Finset.sum_congr rfl fun p _ ↦ by
            change t.ofLp p * ω (eI p).val = ω (eI p).val * t.ofLp p; ring
        have hmean : ∫ ω : C(ℝ≥0, ℝ), ∑ p : Fin n, ω (s p) * t p ∂wienerMeasure = 0 := by
          rw [integral_finsetSum]
          · refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [integral_mul_const,
              isBrownianReal_wienerMeasure.toIsPreBrownianReal.integral_eval (s p), zero_mul]
          · intro p _
            exact (isBrownianReal_wienerMeasure.toIsPreBrownianReal.integrable_eval (s p))
              |>.mul_const _
        have hvar : Var[fun ω : C(ℝ≥0, ℝ) ↦ ∑ p : Fin n, ω (s p) * t p; wienerMeasure] =
            ∑ p : Fin n, ∑ q : Fin n, t p * t q * (min (s p) (s q) : ℝ) := by
          have hmem (p : Fin n) : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω (s p) * t p) 2 wienerMeasure :=
            (isBrownianReal_wienerMeasure.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval
              (s p)).memLp_two.mul_const _
          rw [← covariance_self (Finset.aemeasurable_fun_sum _ fun p _ ↦ (hmem p).aemeasurable)]
          have hcov := covariance_sum_sum (μ := wienerMeasure)
            (X := fun p ω ↦ ω (s p) * t p) (Y := fun q ω ↦ ω (s q) * t q) hmem hmem
          have hfeq : (fun ω : C(ℝ≥0, ℝ) ↦ ∑ p : Fin n, ω (s p) * t p) =
              ∑ p : Fin n, fun ω : C(ℝ≥0, ℝ) ↦ ω (s p) * t p := by
            ext ω; exact (Finset.sum_apply ω (Finset.univ : Finset (Fin n))
              (fun p ω ↦ ω (s p) * t p)).symm
          rw [hfeq, hcov]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [covariance_mul_const_left, covariance_mul_const_right,
            isBrownianReal_wienerMeasure.toIsPreBrownianReal.covariance_eval (s p) (s q),
            NNReal.coe_min]
          ring
        have hcf_eq :
            ∫ ω : C(ℝ≥0, ℝ),
              Complex.exp ((inner ℝ (φ (I.restrict (ω ·))) t : ℂ) * Complex.I) ∂wienerMeasure =
            charFun (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ∑ p : Fin n, ω (s p) * t p)) 1 := by
          rw [charFun_apply_real, integral_map
            (Finset.measurable_sum _ fun p _ ↦
              (ContinuousMap.measurable_eval (s p)).mul_const _).aemeasurable (by fun_prop)]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [φ]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp only [star_trivial, MeasurableEquiv.trans_apply, Homeomorph.toMeasurableEquiv_coe,
            ContinuousLinearEquiv.coe_toHomeomorph, Complex.ofReal_one, s]
          rw [one_mul]
          congr 3
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change t.ofLp p *
            (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eI.symm
              (I.restrict (ω ·)) p) = ω (eI p).val * t.ofLp p
          rw [show p = eI.symm (eI p) from (Equiv.symm_apply_apply eI p).symm,
            MeasurableEquiv.piCongrLeft_apply_apply]
          simp only [Equiv.symm_apply_apply]
          change t.ofLp p * ω (eI p).val = ω (eI p).val * t.ofLp p; ring
        have hv_nn : 0 ≤ ∑ p : Fin n, ∑ q : Fin n, t p * t q * (min (s p) (s q) : ℝ) := by
          rw [← hvar]; exact variance_nonneg _ _
        rw [hcf_eq, h_law_gauss.map_eq_gaussianReal, charFun_gaussianReal, hmean, hvar,
          Real.coe_toNNReal _ hv_nn]
        congr 1; push_cast; ring
      have h_lhs : charFun ((μ.map (fun ω (i : I) ↦ W j i.val ω)).map φ) t =
          Complex.exp (- ((∑ p : Fin n, ∑ q : Fin n,
            t p * t q * (min (s p) (s q) : ℝ) : ℝ) : ℂ) / 2) := by
        rw [charFun_apply, integral_map φ.measurable.aemeasurable (by fun_prop),
          integral_map hm_res.aemeasurable (by fun_prop)]
        let a : Fin n → ℝ := fun r ↦ ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q), t q
        let sPrev (r : Fin n) : ℝ≥0 :=
          if h : r.val = 0 then (0 : ℝ≥0) else s ⟨r.val - 1, by omega⟩
        have h_tele (ω : Ω) (h0 : W j 0 ω = 0) :
            ∑ p : Fin n, W j (s p) ω * t p =
              ∑ r : Fin n, a r * (W j (s r) ω - W j (sPrev r) ω) := by
          have hW_tel (p : Fin n) :
              W j (s p) ω = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ p),
                (W j (s r) ω - W j (sPrev r) ω) := by
            induction hp : p.val generalizing p with
            | zero =>
              have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ p) = {p} := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun hr ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
              rw [hf, Finset.sum_singleton]; dsimp only [sPrev]
              rw [dite_eq_left hp, h0, sub_zero]
            | succ d ih =>
              let prev : Fin n := ⟨d, by omega⟩
              have hprev_lt : prev < p := by change d < p.val; omega
              have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ p) =
                  insert p (Finset.univ.filter (fun r : Fin n ↦ r ≤ prev)) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hr
                  by_cases heq : r = p
                  · exact Or.inl heq
                  · right; change r.val ≤ d
                    have : r.val < p.val := lt_of_le_of_ne hr (fun h ↦ heq (Fin.ext h))
                    omega
                · rintro (rfl | hr)
                  · exact le_rfl
                  · exact hr.trans hprev_lt.le
              have hp_not : p ∉ Finset.univ.filter (fun r : Fin n ↦ r ≤ prev) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hprev_lt
              rw [hf, Finset.sum_insert hp_not, ← ih prev rfl]
              have hsp : sPrev p = s prev := by
                dsimp only [sPrev]
                rw [dite_eq_right (show p.val ≠ 0 by omega)]
                exact congrArg s (Fin.ext (show p.val - 1 = d by omega))
              rw [hsp]; ring
          calc ∑ p : Fin n, W j (s p) ω * t p
              = ∑ p : Fin n, ∑ r : Fin n,
                  if r ≤ p then t p * (W j (s r) ω - W j (sPrev r) ω) else 0 := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [hW_tel p, Finset.sum_mul, Finset.sum_filter]
                exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
            _ = ∑ r : Fin n, a r * (W j (s r) ω - W j (sPrev r) ω) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                dsimp only [a]; rw [Finset.sum_mul, Finset.sum_filter]
        have hpeel : ∀ k : ℕ, k ≤ n →
            ∫ ω, Complex.exp (((∑ r : Fin n, if r.val < k then
              a r * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I) ∂μ =
            ∏ r : Fin n, if r.val < k then
              Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) * (a r) ^ 2 / 2 : ℝ) : ℂ) else 1 := by
          intro k hk
          induction k with
          | zero => simp [probReal_univ]
          | succ d ih =>
            let idx : Fin n := ⟨d, hk⟩
            let u : ℝ≥0 := sPrev idx
            let v : ℝ≥0 := s idx
            have huv : u ≤ v := by
              dsimp only [u, sPrev, v]
              split_ifs with h0
              · exact bot_le
              · exact hs (by change idx.val - 1 ≤ idx.val; omega)
            let past : Ω → ℂ := fun ω ↦ Complex.exp (((∑ r : Fin n, if r.val < d then
              a r * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I)
            let curr : Ω → ℂ := fun ω ↦
              Complex.exp ((Complex.I * (a idx : ℂ)) * ((W j v ω - W j u ω : ℝ) : ℂ))
            have hsplit (ω : Ω) :
                Complex.exp (((∑ r : Fin n, if r.val < d + 1 then
                  a r * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I) =
                past ω * curr ω := by
              dsimp only [past, curr]; rw [← Complex.exp_add]; congr 1
              have hsum :
                  (∑ r : Fin n, if r.val < d + 1 then
                    a r * (W j (s r) ω - W j (sPrev r) ω) else 0) =
                  (∑ r : Fin n, if r.val < d then
                    a r * (W j (s r) ω - W j (sPrev r) ω) else 0) +
                    a idx * (W j v ω - W j u ω) := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
                simp only [show idx.val < d + 1 by change d < d + 1; omega, ite_true,
                  show ¬ idx.val < d by change ¬ d < d; omega, ite_false, zero_add]
                have hrest :
                    ∑ r ∈ Finset.univ.erase idx, (if r.val < d + 1 then
                      a r * (W j (s r) ω - W j (sPrev r) ω) else 0) =
                    ∑ r ∈ Finset.univ.erase idx, (if r.val < d then
                      a r * (W j (s r) ω - W j (sPrev r) ω) else 0) :=
                  Finset.sum_congr rfl fun r hr ↦ by
                    have hne : r.val ≠ d := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
                    simp only [show r.val < d + 1 ↔ r.val < d by omega]
                rw [hrest, add_comm]
              rw [hsum]; push_cast; ring
            have hpast_meas : StronglyMeasurable[ℱ u] past := by
              refine Complex.continuous_exp.comp_stronglyMeasurable ?_
              refine (Complex.continuous_ofReal.comp_stronglyMeasurable ?_).mul
                stronglyMeasurable_const
              refine Finset.stronglyMeasurable_fun_sum _ fun r _ ↦ ?_
              split_ifs with hr
              · refine stronglyMeasurable_const.mul ?_
                have hsr_le : s r ≤ u := by
                  dsimp only [u, sPrev]; rw [dite_eq_right (by change d ≠ 0; omega)]
                  exact hs (by change r.val ≤ d - 1; omega)
                have hpr_le : sPrev r ≤ u := by
                  dsimp only [sPrev]; split_ifs with h0
                  · exact bot_le
                  · exact (hs (by change r.val - 1 ≤ r.val; omega)).trans hsr_le
                exact ((hadapt j (s r)).mono (ℱ.mono hsr_le)).sub
                  ((hadapt j _).mono (ℱ.mono hpr_le))
              · exact stronglyMeasurable_const
            have hpast_bd (ω : Ω) : ‖past ω‖ = 1 := by
              dsimp only [past]; rw [Complex.norm_exp]; simp [Complex.mul_re]
            have hcurr_bd (ω : Ω) : ‖curr ω‖ = 1 := by
              dsimp only [curr]; rw [Complex.norm_exp]; simp [Complex.mul_re]
            have hcurr_sm : StronglyMeasurable curr :=
              Complex.continuous_exp.comp_stronglyMeasurable
                (stronglyMeasurable_const.mul
                  (Complex.continuous_ofReal.comp_stronglyMeasurable
                    (((hadapt j v).mono (ℱ.le v)).sub ((hadapt j u).mono (ℱ.le u)))))
            have hcurr_int : Integrable curr μ :=
              Integrable.of_bound hcurr_sm.aestronglyMeasurable 1
                (ae_of_all _ fun ω ↦ (hcurr_bd ω).le)
            have hprod_int : Integrable (fun ω ↦ past ω * curr ω) μ :=
              Integrable.of_bound ((hpast_meas.mono (ℱ.le u)).mul hcurr_sm).aestronglyMeasurable 1
                (ae_of_all _ fun ω ↦ by rw [norm_mul, hpast_bd ω, hcurr_bd ω, mul_one])
            let c_val : ℂ :=
              Complex.exp (- (((v - u : ℝ≥0) : ℝ) * (a idx) ^ 2 / 2 : ℝ) : ℂ)
            have h_real_pull (f g : Ω → ℝ)
                (hf : StronglyMeasurable[ℱ u] f) (hg : StronglyMeasurable g)
                (hfb : ∀ ω, |f ω| ≤ 1) (hgb : ∀ ω, |g ω| ≤ 1) :
                ∫ ω, f ω * g ω ∂μ = ∫ ω, f ω * (μ[g | ℱ u] ω) ∂μ := by
              have hgi : Integrable g μ :=
                Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
                  simpa [Real.norm_eq_abs] using hgb ω)
              have hpi : Integrable (f * g) μ :=
                Integrable.of_bound ((hf.mono (ℱ.le u)).mul hg).aestronglyMeasurable 1
                  (ae_of_all _ fun ω ↦ by
                    simpa [Pi.mul_apply, Real.norm_eq_abs, abs_mul] using
                      mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) zero_le_one)
              calc ∫ ω, f ω * g ω ∂μ
                  = ∫ ω, μ[f * g | ℱ u] ω ∂μ := (integral_condExp (ℱ.le u)).symm
                _ = ∫ ω, f ω * μ[g | ℱ u] ω ∂μ :=
                    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hpi hgi)
            have hcurr_ce_re : μ[fun ω ↦ (curr ω).re | ℱ u] =ᵐ[μ] fun _ ↦ c_val.re := by
              have hri : Integrable (fun ω ↦ (curr ω).re) μ :=
                Complex.reCLM.integrable_comp hcurr_int
              refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hri
                (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
                stronglyMeasurable_const.aestronglyMeasurable).symm
              intro A hA _
              rw [setIntegral_const, smul_eq_mul]
              have hce := congrArg Complex.re (by
                have h1 := hcexp huv hA (fun k ↦ if k = j then Complex.I * (a idx : ℂ) else 0)
                have hl : (fun ω ↦ Complex.exp
                    (∑ k : Fin m, (if k = j then Complex.I * (a idx : ℂ) else 0) *
                      ((W k v ω - W k u ω : ℝ) : ℂ))) = curr := by ext ω; simp [curr]
                have hr : ((v - u : ℝ≥0) : ℂ) *
                    (∑ k : Fin m, (if k = j then Complex.I * (a idx : ℂ) else 0) ^ 2) / 2 =
                    (- (((v - u : ℝ≥0) : ℝ) * (a idx) ^ 2 / 2 : ℝ) : ℂ) := by
                  simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq',
                    Finset.mem_univ, ite_true]
                  push_cast; rw [mul_pow, Complex.I_sq]; ring
                exact (congrArg (fun f ↦ ∫ ω in A, f ω ∂μ) hl).symm.trans (h1.trans (by rw [hr])))
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hce
              have hre_int : (∫ ω in A, curr ω ∂μ).re = ∫ ω in A, (curr ω).re ∂μ :=
                (Complex.reCLM.integral_comp_comm hcurr_int.integrableOn).symm
              exact (hre_int.symm.trans hce).symm
            have hcurr_ce_im : μ[fun ω ↦ (curr ω).im | ℱ u] =ᵐ[μ] fun _ ↦ c_val.im := by
              have hii : Integrable (fun ω ↦ (curr ω).im) μ :=
                Complex.imCLM.integrable_comp hcurr_int
              refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hii
                (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
                stronglyMeasurable_const.aestronglyMeasurable).symm
              intro A hA _
              rw [setIntegral_const, smul_eq_mul]
              have hce := congrArg Complex.im (by
                have h1 := hcexp huv hA (fun k ↦ if k = j then Complex.I * (a idx : ℂ) else 0)
                have hl : (fun ω ↦ Complex.exp
                    (∑ k : Fin m, (if k = j then Complex.I * (a idx : ℂ) else 0) *
                      ((W k v ω - W k u ω : ℝ) : ℂ))) = curr := by ext ω; simp [curr]
                have hr : ((v - u : ℝ≥0) : ℂ) *
                    (∑ k : Fin m, (if k = j then Complex.I * (a idx : ℂ) else 0) ^ 2) / 2 =
                    (- (((v - u : ℝ≥0) : ℝ) * (a idx) ^ 2 / 2 : ℝ) : ℂ) := by
                  simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq',
                    Finset.mem_univ, ite_true]
                  push_cast; rw [mul_pow, Complex.I_sq]; ring
                exact (congrArg (fun f ↦ ∫ ω in A, f ω ∂μ) hl).symm.trans (h1.trans (by rw [hr])))
              rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hce
              have him_int : (∫ ω in A, curr ω ∂μ).im = ∫ ω in A, (curr ω).im ∂μ :=
                (Complex.imCLM.integral_comp_comm hcurr_int.integrableOn).symm
              exact (him_int.symm.trans hce).symm
            have hpr_sm : StronglyMeasurable[ℱ u] (fun ω ↦ (past ω).re) :=
              Complex.continuous_re.comp_stronglyMeasurable hpast_meas
            have hpi_sm : StronglyMeasurable[ℱ u] (fun ω ↦ (past ω).im) :=
              Complex.continuous_im.comp_stronglyMeasurable hpast_meas
            have hcr_sm : StronglyMeasurable (fun ω ↦ (curr ω).re) :=
              Complex.continuous_re.comp_stronglyMeasurable hcurr_sm
            have hci_sm : StronglyMeasurable (fun ω ↦ (curr ω).im) :=
              Complex.continuous_im.comp_stronglyMeasurable hcurr_sm
            have hpr_bd (ω : Ω) : |(past ω).re| ≤ 1 :=
              (Complex.abs_re_le_norm _).trans (hpast_bd ω).le
            have hpi_bd (ω : Ω) : |(past ω).im| ≤ 1 :=
              (Complex.abs_im_le_norm _).trans (hpast_bd ω).le
            have hcr_bd (ω : Ω) : |(curr ω).re| ≤ 1 :=
              (Complex.abs_re_le_norm _).trans (hcurr_bd ω).le
            have hci_bd (ω : Ω) : |(curr ω).im| ≤ 1 :=
              (Complex.abs_im_le_norm _).trans (hcurr_bd ω).le
            have hpull_eq : ∫ ω, (past * curr) ω ∂μ = (∫ ω, past ω ∂μ) * c_val := by
              have hpast_int : Integrable past μ :=
                Integrable.of_bound (hpast_meas.mono (ℱ.le u)).aestronglyMeasurable 1
                  (ae_of_all _ fun ω ↦ (hpast_bd ω).le)
              have hre_lhs : (∫ ω, (past * curr) ω ∂μ).re =
                  (∫ ω, (past ω).re ∂μ) * c_val.re - (∫ ω, (past ω).im ∂μ) * c_val.im := by
                have h1 : (∫ ω, (past * curr) ω ∂μ).re = ∫ ω, ((past ω).re * (curr ω).re -
                    (past ω).im * (curr ω).im) ∂μ := by
                  rw [← Complex.reCLM_apply]
                  change Complex.reCLM (∫ ω, past ω * curr ω ∂μ) = _
                  rw [← Complex.reCLM.integral_comp_comm hprod_int]
                  exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_re _ _)
                have hi1 : Integrable (fun ω ↦ (past ω).re * (curr ω).re) μ :=
                  Integrable.of_bound ((hpr_sm.mono (ℱ.le u)).mul hcr_sm).aestronglyMeasurable 1
                    (ae_of_all _ fun ω ↦ by
                      simpa [Real.norm_eq_abs, abs_mul] using
                        mul_le_mul (hpr_bd ω) (hcr_bd ω) (abs_nonneg _) zero_le_one)
                have hi2 : Integrable (fun ω ↦ (past ω).im * (curr ω).im) μ :=
                  Integrable.of_bound ((hpi_sm.mono (ℱ.le u)).mul hci_sm).aestronglyMeasurable 1
                    (ae_of_all _ fun ω ↦ by
                      simpa [Real.norm_eq_abs, abs_mul] using
                        mul_le_mul (hpi_bd ω) (hci_bd ω) (abs_nonneg _) zero_le_one)
                rw [h1, integral_sub hi1 hi2,
                  h_real_pull _ _ hpr_sm hcr_sm hpr_bd hcr_bd,
                  h_real_pull _ _ hpi_sm hci_sm hpi_bd hci_bd]
                have ht1 : ∫ ω, (past ω).re * μ[fun ω ↦ (curr ω).re | ℱ u] ω ∂μ =
                    (∫ ω, (past ω).re ∂μ) * c_val.re := by
                  rw [← integral_mul_const]
                  exact integral_congr_ae (hcurr_ce_re.mono fun ω hω ↦ by dsimp only; rw [hω])
                have ht2 : ∫ ω, (past ω).im * μ[fun ω ↦ (curr ω).im | ℱ u] ω ∂μ =
                    (∫ ω, (past ω).im ∂μ) * c_val.im := by
                  rw [← integral_mul_const]
                  exact integral_congr_ae (hcurr_ce_im.mono fun ω hω ↦ by dsimp only; rw [hω])
                rw [ht1, ht2]
              have him_lhs : (∫ ω, (past * curr) ω ∂μ).im =
                  (∫ ω, (past ω).re ∂μ) * c_val.im + (∫ ω, (past ω).im ∂μ) * c_val.re := by
                have h1 : (∫ ω, (past * curr) ω ∂μ).im = ∫ ω, ((past ω).re * (curr ω).im +
                    (past ω).im * (curr ω).re) ∂μ := by
                  rw [← Complex.imCLM_apply]
                  change Complex.imCLM (∫ ω, past ω * curr ω ∂μ) = _
                  rw [← Complex.imCLM.integral_comp_comm hprod_int]
                  exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_im _ _)
                have hi1 : Integrable (fun ω ↦ (past ω).re * (curr ω).im) μ :=
                  Integrable.of_bound ((hpr_sm.mono (ℱ.le u)).mul hci_sm).aestronglyMeasurable 1
                    (ae_of_all _ fun ω ↦ by
                      simpa [Real.norm_eq_abs, abs_mul] using
                        mul_le_mul (hpr_bd ω) (hci_bd ω) (abs_nonneg _) zero_le_one)
                have hi2 : Integrable (fun ω ↦ (past ω).im * (curr ω).re) μ :=
                  Integrable.of_bound ((hpi_sm.mono (ℱ.le u)).mul hcr_sm).aestronglyMeasurable 1
                    (ae_of_all _ fun ω ↦ by
                      simpa [Real.norm_eq_abs, abs_mul] using
                        mul_le_mul (hpi_bd ω) (hcr_bd ω) (abs_nonneg _) zero_le_one)
                rw [h1, integral_add hi1 hi2,
                  h_real_pull _ _ hpr_sm hci_sm hpr_bd hci_bd,
                  h_real_pull _ _ hpi_sm hcr_sm hpi_bd hcr_bd]
                have ht1 : ∫ ω, (past ω).re * μ[fun ω ↦ (curr ω).im | ℱ u] ω ∂μ =
                    (∫ ω, (past ω).re ∂μ) * c_val.im := by
                  rw [← integral_mul_const]
                  exact integral_congr_ae (hcurr_ce_im.mono fun ω hω ↦ by dsimp only; rw [hω])
                have ht2 : ∫ ω, (past ω).im * μ[fun ω ↦ (curr ω).re | ℱ u] ω ∂μ =
                    (∫ ω, (past ω).im ∂μ) * c_val.re := by
                  rw [← integral_mul_const]
                  exact integral_congr_ae (hcurr_ce_re.mono fun ω hω ↦ by dsimp only; rw [hω])
                rw [ht1, ht2]
              have hpr_int : (∫ ω, past ω ∂μ).re = ∫ ω, (past ω).re ∂μ :=
                (Complex.reCLM.integral_comp_comm hpast_int).symm
              have hpi_int : (∫ ω, past ω ∂μ).im = ∫ ω, (past ω).im ∂μ :=
                (Complex.imCLM.integral_comp_comm hpast_int).symm
              apply Complex.ext
              · rw [hre_lhs, Complex.mul_re, hpr_int, hpi_int]
              · rw [him_lhs, Complex.mul_im, hpr_int, hpi_int]
            calc ∫ ω, Complex.exp (((∑ r : Fin n, if r.val < d + 1 then
                    a r * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I) ∂μ
                = ∫ ω, (past * curr) ω ∂μ := integral_congr_ae (ae_of_all _ hsplit)
              _ = (∫ ω, past ω ∂μ) * c_val := hpull_eq
              _ = ∏ r : Fin n, if r.val < d + 1 then
                    Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) * (a r) ^ 2 / 2 : ℝ) : ℂ)
                    else 1 := by
                  rw [ih (by omega), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
                    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
                  simp only [show ¬ idx.val < d by change ¬ d < d; omega, ite_false, one_mul,
                    show idx.val < d + 1 by change d < d + 1; omega, ite_true]
                  have hrest :
                      ∏ r ∈ Finset.univ.erase idx, (if r.val < d then
                        Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) * (a r) ^ 2 / 2 : ℝ) : ℂ)
                        else 1) =
                      ∏ r ∈ Finset.univ.erase idx, (if r.val < d + 1 then
                        Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) * (a r) ^ 2 / 2 : ℝ) : ℂ)
                        else 1) :=
                    Finset.prod_congr rfl fun r hr ↦ by
                      have hne : r.val ≠ d := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
                      simp only [show r.val < d ↔ r.val < d + 1 by omega]
                  rw [hrest, mul_comm]
        have h_eq_cf :
            ∫ ω, Complex.exp ((inner ℝ (φ (fun i : I ↦ W j i.val ω)) t : ℂ) * Complex.I) ∂μ =
            ∫ ω, Complex.exp (((∑ r : Fin n, a r *
              (W j (s r) ω - W j (sPrev r) ω) : ℝ) : ℂ) * Complex.I) ∂μ := by
          refine integral_congr_ae ((hzero j).mono fun ω hω ↦ ?_)
          have hinner : inner ℝ (φ (fun i : I ↦ W j i.val ω)) t =
              ∑ p : Fin n, W j (s p) ω * t p := by
            dsimp only [φ]
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [star_trivial, MeasurableEquiv.trans_apply,
              Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph, s]
            change t.ofLp p *
              (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eI.symm
                (fun i : I ↦ W j i.val ω) p) = _
            rw [show p = eI.symm (eI p) from (Equiv.symm_apply_apply eI p).symm,
              MeasurableEquiv.piCongrLeft_apply_apply]
            simp only [Equiv.symm_apply_apply]
            ring
          dsimp only
          rw [hinner, h_tele ω hω]
        have hprod := hpeel n le_rfl
        simp only [Fin.is_lt, ite_true] at hprod
        rw [h_eq_cf, hprod, ← Complex.exp_sum]
        congr 1
        rw [← sum_step_mul_tail_sq s hs t]
        push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
        congr 2
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [sPrev, a]; push_cast; ring
      rw [h_lhs, h_rhs]
    exact { hasLaw := h_hasLaw, stronglyAdapted := hadapt j, indep := fun _ _ hst ↦ h_indep j hst }
  have h_cross {i j : Fin m} (hij : i ≠ j) {u v : ℝ≥0} (huv : u ≤ v)
      {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, (W i v ω - W i u ω) * (W j v ω - W j u ω) ∂μ = 0 := by
    have hm_pi : Measurable (fun ω (k : Fin m) ↦ W k v ω - W k u ω) :=
      measurable_pi_iff.mpr fun k ↦ (hmeas k v).sub (hmeas k u)
    have h1 := integral_map (μ := μ.restrict A) hm_pi.aemeasurable
      (f := fun x : Fin m → ℝ ↦ x i * x j) (by fun_prop)
    rw [← h1, h_joint huv hA, integral_smul_measure]
    have hprod :
        ∫ x : Fin m → ℝ, x i * x j ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (v - u))) = 0 := by
      let f : Fin m → ℝ → ℝ := fun k x ↦ if k = i ∨ k = j then x else 1
      have hfeq : (fun x : Fin m → ℝ ↦ x i * x j) = fun x ↦ ∏ k : Fin m, f k (x k) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            simp [f, (Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        simp [f, hrest]
      rw [hfeq, MeasureTheory.integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, integral_id_gaussianReal]
    rw [hprod, smul_zero]
  exact { brownian := h_brownian, continuous := hcont, cross_orthog := h_cross,
          setIntegral_cexp_increment := hcexp }

/-- The canonical `m`-dimensional product Wiener space satisfies `IsIndepCexpFilteredBrownian`. -/
theorem isIndepFilteredBrownian_multiWiener (m : ℕ) :
    IsIndepCexpFilteredBrownian (multiWienerCoord m) (multiWienerFiltration m)
      (multiWienerMeasure m) where
  toIsOrthogonalFilteredBrownian := isOrthogonalFilteredBrownian_multiWiener m
  setIntegral_cexp_increment {u v} huv {A} hA c := by
    have hB_wiener : IsFilteredPreBrownian (fun t (x : C(ℝ≥0, ℝ)) ↦ x t)
        wienerFiltration wienerMeasure :=
      isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
        ContinuousMap.measurable_eval
    have h_law_1d : HasLaw (fun x : C(ℝ≥0, ℝ) ↦ x v - x u) (gaussianReal 0 (v - u))
        wienerMeasure :=
      MathFin.hasLaw_increment isBrownianReal_wienerMeasure.toIsPreBrownianReal huv
    let ψ : MultiWienerPath m → ℂ := fun ω ↦
      Complex.exp (∑ j : Fin m, c j * ((ω j v - ω j u : ℝ) : ℂ))
    have hψ_prod : ψ = fun ω ↦ ∏ j : Fin m, Complex.exp (c j * ((ω j v - ω j u : ℝ) : ℂ)) := by
      ext ω; exact Complex.exp_sum _ _
    have hψ_int : Integrable ψ (multiWienerMeasure m) := by
      rw [hψ_prod, multiWienerMeasure]
      exact Integrable.fintype_prod fun j ↦ by
        have hcomp := integrable_cexp_gaussianReal (v := v - u) (c j)
        rw [← h_law_1d.map_eq] at hcomp
        exact (integrable_map_measure (by fun_prop) h_law_1d.aemeasurable).mp hcomp
    let target : ℂ := Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)
    have h_basic : ∀ S, (∃ B : Fin m → Set C(ℝ≥0, ℝ),
        (∀ k, MeasurableSet[wienerFiltration u] (B k)) ∧ S = Set.univ.pi B) →
        ∫ ω in S, ψ ω ∂(multiWienerMeasure m) = ((multiWienerMeasure m).real S : ℂ) * target := by
      rintro S ⟨B, hB_sets, rfl⟩
      have hB0 (k : Fin m) : MeasurableSet (B k) := wienerFiltration.le u (B k) (hB_sets k)
      let f : Fin m → C(ℝ≥0, ℝ) → ℂ := fun k x ↦
        (B k).indicator (fun x ↦ Complex.exp (c k * ((x v - x u : ℝ) : ℂ))) x
      have hind : (Set.univ.pi B).indicator ψ = fun ω ↦ ∏ k : Fin m, f k (ω k) := by
        ext ω
        by_cases hω : ω ∈ Set.univ.pi B
        · rw [Set.indicator_of_mem hω, hψ_prod]
          exact Finset.prod_congr rfl fun k _ ↦ by
            simp [f, Set.indicator_of_mem (hω k (Set.mem_univ k))]
        · rw [Set.indicator_of_notMem hω]
          simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hω
          obtain ⟨k₀, hk₀⟩ := hω
          exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [f, hk₀])).symm
      rw [← integral_indicator (MeasurableSet.univ_pi hB0), hind, multiWienerMeasure,
        MeasureTheory.integral_fintype_prod_eq_prod]
      have h_factor (k : Fin m) :
          ∫ x : C(ℝ≥0, ℝ), f k x ∂wienerMeasure =
            ((wienerMeasure.real (B k) : ℝ) : ℂ) *
              Complex.exp ((c k) ^ 2 * ((v - u : ℝ≥0) : ℂ) / 2) := by
        let inc : C(ℝ≥0, ℝ) → ℝ := fun x ↦ x v - x u
        have hinc_m : Measurable inc :=
          (ContinuousMap.measurable_eval v).sub (ContinuousMap.measurable_eval u)
        have h_map : (wienerMeasure.restrict (B k)).map inc =
            wienerMeasure (B k) • gaussianReal 0 (v - u) := by
          ext s hs
          have h_ind := (Indep_iff _ _ _).mp (hB_wiener.indep u v huv)
            (inc ⁻¹' s) (B k) ⟨s, hs, rfl⟩ (hB_sets k)
          rw [Measure.map_apply hinc_m hs, Measure.restrict_apply (hinc_m hs),
            Measure.smul_apply, smul_eq_mul, h_ind,
            ← h_law_1d.map_eq, Measure.map_apply hinc_m hs, mul_comm]
        have hf_eq : ∫ x : C(ℝ≥0, ℝ), f k x ∂wienerMeasure =
            ∫ y : ℝ, Complex.exp (c k * (y : ℂ)) ∂((wienerMeasure.restrict (B k)).map inc) := by
          rw [integral_map hinc_m.aemeasurable (by fun_prop), ← integral_indicator (hB0 k)]
        rw [hf_eq, h_map, integral_smul_measure, Complex.real_smul, integral_cexp_gaussianReal]
        rfl
      simp_rw [h_factor, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Complex.ofReal_prod]
      · congr 1; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    let cyl := {S : Set (MultiWienerPath m) | ∃ B : Fin m → Set C(ℝ≥0, ℝ),
      (∀ k, MeasurableSet[wienerFiltration u] (B k)) ∧ S = Set.univ.pi B}
    have hpi : IsPiSystem cyl := by
      rintro S₁ ⟨B₁, hB₁, rfl⟩ S₂ ⟨B₂, hB₂, rfl⟩ _
      exact ⟨fun k ↦ B₁ k ∩ B₂ k, fun k ↦ (hB₁ k).inter (hB₂ k), by
        ext ω; simp [Set.mem_pi, forall_and]⟩
    have hgen : MeasurableSpace.generateFrom cyl = multiWienerFiltration m u := by
      refine le_antisymm ?_ ?_
      · refine MeasurableSpace.generateFrom_le ?_
        rintro S ⟨B, hB, rfl⟩; rw [Set.univ_pi_eq_iInter]
        refine MeasurableSet.iInter fun k ↦ ?_
        exact le_iSup (fun j ↦ (wienerFiltration u).comap (fun ω : MultiWienerPath m ↦ ω j)) k
          _ ⟨B k, hB k, rfl⟩
      · refine iSup_le fun j ↦ ?_
        rintro S ⟨B, hB, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Function.update (fun _ ↦ Set.univ) j B, fun k ↦ ?_, ?_⟩
        · by_cases hk : k = j <;> simp [hk, hB, MeasurableSet.univ]
        · ext ω; simp [Set.mem_pi, Function.update_apply]
    refine MeasurableSpace.induction_on_inter
      (C := fun S _ ↦ ∫ ω in S, ψ ω ∂(multiWienerMeasure m) =
        ((multiWienerMeasure m).real S : ℂ) * target)
      (h_eq := hgen.symm) (h_inter := hpi)
      (empty := by simp) (basic := h_basic) (compl := ?_) (iUnion := ?_) A hA
    · intro U hU hU_eq
      have hU0 : MeasurableSet U := (multiWienerFiltration m).le u U hU
      have hsum := integral_add_compl hU0 hψ_int
      have huniv : ∫ ω, ψ ω ∂(multiWienerMeasure m) = target := by
        rw [← setIntegral_univ]
        simpa [probReal_univ] using
          h_basic Set.univ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩
      have hmc : (multiWienerMeasure m).real Uᶜ = 1 - (multiWienerMeasure m).real U :=
        probReal_compl_eq_one_sub hU0
      rw [hU_eq, huniv] at hsum; rw [hmc]; push_cast; linear_combination hsum
    · intro f hf_disj hfm hf_eq
      have hf0 (n : ℕ) : MeasurableSet (f n) := (multiWienerFiltration m).le u _ (hfm n)
      rw [integral_iUnion hf0 hf_disj hψ_int.integrableOn, tsum_congr hf_eq, tsum_mul_right]
      congr 1
      have hsumm : Summable fun n ↦ (multiWienerMeasure m).real (f n) := by
        refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
        rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hf_disj hij) (fun i _ ↦ hf0 i)]
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      have hun : (multiWienerMeasure m).real (⋃ n, f n) =
          ∑' n, (multiWienerMeasure m).real (f n) := by
        simp only [Measure.real, measure_iUnion hf_disj hf0]
        exact ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _
      rw [hun, Complex.ofReal_tsum]

end IndepBrownian

end OptimizationDynamics.OptimalControl.Stochastic
