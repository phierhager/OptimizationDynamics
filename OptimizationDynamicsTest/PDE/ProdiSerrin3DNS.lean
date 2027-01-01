/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for 3D Euler Beltrami ABC Flow & Prodi–Serrin Exponents

Concrete genuine **3D steady Euler solution** with nonzero helicity:
**ABC / Beltrami flow** `u(x) = (sin x₂ + cos x₁, sin x₀ + cos x₂, sin x₁ + cos x₀)`:
1. `abcFlow_div_zero`: `div3 abcFlow x = 0` for ALL `x ∈ ℝ³`!
2. `abcFlow_beltrami`: `curl3 abcFlow x = abcFlow x` for ALL `x ∈ ℝ³` (**Beltrami eigenvector!**)!
3. `abcFlow_lamb_vanishes`: `cross3 (curl3 abcFlow x) (abcFlow x) = 0` (**steady 3D Euler!**)!
4. `prodi_serrin_pairs`: verifies exact `2 / p + 3 / q = 1` for `(4, 6), (8, 4), (5, 5)`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.Parabolic.ProdiSerrin3DNS

open OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS

/-- Classic 3D Arnold–Beltrami–Childress (ABC) flow with `A = B = C = 1`. -/
noncomputable def abcFlow (x : Vec3) : Vec3 :=
  ![Real.sin (x 2) + Real.cos (x 1),
    Real.sin (x 0) + Real.cos (x 2),
    Real.sin (x 1) + Real.cos (x 0)]

private lemma partial3_sin_add_cos (i j₁ j₂ : Fin 3) (x : Vec3) :
    partial3 i (fun y : Vec3 ↦ Real.sin (y j₁) + Real.cos (y j₂)) x =
      (if j₁ = i then Real.cos (x j₁) else 0) +
      (if j₂ = i then -Real.sin (x j₂) else 0) := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y j₁))
      (Real.cos (x j₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (x j₁)).comp_hasFDerivAt x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁).hasFDerivAt (x := x))
  have h2 : HasFDerivAt (fun y : Vec3 ↦ Real.cos (y j₂))
      (-Real.sin (x j₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (x j₂)).comp_hasFDerivAt x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂).hasFDerivAt (x := x))
  have hsum : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y j₁) + Real.cos (y j₂)) _ x := h1.add h2
  unfold partial3
  rw [hsum.fderiv, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **ABC flow is globally divergence-free** on `ℝ³`! -/
theorem abcFlow_div_zero (x : Vec3) : div3 abcFlow x = 0 := by
  simp [div3, abcFlow, partial3_sin_add_cos]

/-- **ABC flow is an exact 3D Beltrami eigenvector**: `∇ × u = u` for ALL `x ∈ ℝ³`! -/
theorem abcFlow_beltrami (x : Vec3) : curl3 abcFlow x = abcFlow x := by
  ext k; fin_cases k <;> simp [curl3, abcFlow, partial3_sin_add_cos] <;> ring

/-- **ABC flow solves the steady 3D incompressible Euler equations** (`(∇ × u) × u = 0`)! -/
theorem abcFlow_lamb_vanishes (x : Vec3) : cross3 (curl3 abcFlow x) (abcFlow x) = 0 := by
  rw [abcFlow_beltrami]
  ext k; fin_cases k <;> simp [cross3] <;> ring

/-- Exact Prodi–Serrin scaling pairs `(4, 6), (8, 4), (5, 5)`. -/
theorem prodi_serrin_pairs :
    (2 : ℝ) / 4 + 3 / 6 = 1 ∧ (2 : ℝ) / 8 + 3 / 4 = 1 ∧ (2 : ℝ) / 5 + 3 / 5 = 1 := by
  norm_num

/-- Concrete verification of `torusIntegral3_partial3_eq_zero` on `sin(x₀)` over `[0, 2π]³`. -/
theorem abc_partial3_zero_torus :
    torusIntegral3 (2 * Real.pi) (partial3 0 (fun x ↦ Real.sin (x 0))) = 0 := by
  have hpi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hp : ∀ x : Vec3, partial3 0 (fun y ↦ Real.sin (y 0)) x = Real.cos (x 0) := fun x ↦ by
    unfold partial3
    have h := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := x))
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h.fderiv |>.trans (by simp)
  refine torusIntegral3_partial3_eq_zero hpi
    (fun p _ ↦ Real.differentiableAt_sin.comp _
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).differentiableAt)
    (by
      refine (Real.continuous_cos.comp continuous_fst).continuousOn.congr fun p _ ↦ ?_
      rw [hp]; rfl)
    (fun x i ↦ by fin_cases i <;> simp [Real.sin_two_pi])

/-- Concrete verification of `torus_sobolev_l6_scalar` on the constant function `1` over `[0, 1]³`.
-/
theorem torus_sobolev_const_one :
    torusLpNorm 1 6 (fun _ ↦ (1 : ℝ)) ≤
      (1 : ℝ)⁻¹ * torusLpNorm 1 2 (fun _ ↦ (1 : ℝ)) +
      4 * Real.sqrt (torusIntegral3 1 (fun x ↦
        partial3 0 (fun _ ↦ (1 : ℝ)) x ^ 2 +
        partial3 1 (fun _ ↦ (1 : ℝ)) x ^ 2 +
        partial3 2 (fun _ ↦ (1 : ℝ)) x ^ 2)) :=
  torus_sobolev_l6_scalar one_pos (fun _ _ ↦ differentiableAt_const 1) continuousOn_const
    (fun i ↦ by
      have : (fun p : Tri3 ↦ partial3 i (fun _ ↦ (1 : ℝ)) (toVec3 p)) = fun _ ↦ 0 := by
        funext p; simp [partial3]
      rw [this]; exact continuousOn_const)

open MeasureTheory Set

/-- Concrete test of `integral_gronwall_l1` on a **discontinuous step coefficient**
`G(s) = if s < 1 then 1 else 2` over `[0, 2]`: from `E t ≤ 1 + ∫₀ᵗ G s * E s ds` with `E ≡ 1`,
proves `1 ≤ exp (∫₀ᵗ G s ds)`. -/
theorem integral_gronwall_l1_step :
    let G : ℝ → ℝ := fun s ↦ if s < 1 then 1 else 2
    ∀ t ∈ Icc (0 : ℝ) 2, (1 : ℝ) ≤ 1 * Real.exp (∫ s in Ioc 0 t, G s) := by
  intro G
  have hG_m : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hG_nn : ∀ s ∈ Ioc (0 : ℝ) 2, 0 ≤ G s := fun s _ ↦ by
    dsimp [G]; split_ifs <;> norm_num
  have hG_int : IntegrableOn G (Ioc 0 2) volume :=
    (integrableOn_const (C := (2 : ℝ))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hG_m.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        dsimp [G]; split_ifs <;> norm_num)
  exact integral_gronwall_l1 (E := fun _ ↦ (1 : ℝ)) (G := G) (A := 1) (M := 1) (T := 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hG_nn hG_int
    aestronglyMeasurable_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by
      have hnn : 0 ≤ ∫ s in Ioc 0 t, G s * 1 :=
        integral_nonneg_of_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          simpa using hG_nn s ⟨hs.1, hs.2.trans ht.2⟩)
      linarith)

/-- Concrete test of `torusLinfNorm` on the 3D Beltrami ABC flow:
`‖abcFlow_0‖_{L^∞([0, 2π]³)} ≤ 2`. -/
theorem abcFlow_linf_norm_le_two :
    torusLinfNorm (2 * Real.pi) (fun x ↦ abcFlow x 0) ≤ 2 := by
  have hm : AEStronglyMeasurable (fun p : Tri3 ↦ abcFlow (toVec3 p) 0)
      (torusMeas (2 * Real.pi)) :=
    ((Real.continuous_sin.comp ((continuous_apply 2).comp continuous_toVec3)).add
      (Real.continuous_cos.comp ((continuous_apply 1).comp continuous_toVec3))).aestronglyMeasurable
  refine torusLinfNorm_le_of_ae_bound (by norm_num) hm (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp [abcFlow]
  calc |Real.sin (toVec3 p 2) + Real.cos (toVec3 p 1)|
      ≤ |Real.sin (toVec3 p 2)| + |Real.cos (toVec3 p 1)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    _ = 2 := by norm_num

/-- Concrete verification of weak Sobolev `torus_sobolev_l6_w12_scalar` on the zero function
over `[0, 1]³` (no `C¹` hypothesis required), plus explicit `L⁶` norm bound check. -/
theorem torus_sobolev_w12_zero :
    MemLp (fun _ : Tri3 ↦ (0 : ℝ)) 6 (torusMeas 1) ∧
    torusLpNorm 1 6 (fun _ ↦ (0 : ℝ)) ≤
      (1 : ℝ)⁻¹ * torusLpNorm 1 2 (fun _ ↦ (0 : ℝ)) +
      4 * Real.sqrt (torusIntegral3 1 (fun _ ↦ (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2)) := by
  have hw : MemPeriodicW12 1 (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, memLp_const (0 : ℝ), fun _ ↦ memLp_const (0 : ℝ),
      fun _ _ _ _ ↦ by simp⟩
  exact torus_sobolev_l6_w12_scalar one_pos hw measurable_const (fun _ ↦ measurable_const)

/-- Concrete test of `prodi_serrin_trilinear_bound_w12_linf` (endpoint `q = ∞, p = 2`)
on `w = 0, v = abcFlow`. -/
theorem abcFlow_prodi_serrin_trilinear_zero :
    |trilinearConvect3 (2 * Real.pi) (fun _ ↦ 0) (fun _ _ _ ↦ 0) abcFlow| ≤
      ((1 : ℝ) / 2) * torusIntegral3 (2 * Real.pi)
        (fun _ ↦ ∑ _k : Fin 3, ∑ _i : Fin 3, (0 : ℝ) ^ 2) +
      (torusLinfNorm (2 * Real.pi) (fun x ↦ Real.sqrt (normSq3 (abcFlow x))) ^ 2 / 1) *
        ((1 / 2 : ℝ) * torusIntegral3 (2 * Real.pi) (fun _ ↦ normSq3 0)) := by
  have hw : MemPeriodicW12Vec (2 * Real.pi) (fun _ ↦ 0) (fun _ _ _ ↦ 0) :=
    fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, memLp_const 0, fun _ ↦ memLp_const 0,
      fun _ _ _ _ ↦ by simp⟩
  have hv_m : ∀ k : Fin 3, Measurable (fun x : Vec3 ↦ abcFlow x k) := fun k ↦ by
    fin_cases k <;> dsimp [abcFlow] <;>
      exact (Real.continuous_sin.comp (continuous_apply _)).measurable.add
        (Real.continuous_cos.comp (continuous_apply _)).measurable
  have hv_top : MemLp (fun p : Tri3 ↦ Real.sqrt (normSq3 (abcFlow (toVec3 p))))
      ⊤ (torusMeas (2 * Real.pi)) := by
    refine MemLp.of_bound
      (Real.continuous_sqrt.comp (by
        unfold normSq3 dot3 abcFlow
        have hc : ∀ i : Fin 3, Continuous (fun p : Tri3 ↦ toVec3 p i) :=
          fun i ↦ (continuous_apply i).comp continuous_toVec3
        exact (((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1))).mul
            ((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1)))).add
          (((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2))).mul
            ((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2)))) |>.add
          (((Real.continuous_sin.comp (hc 1)).add (Real.continuous_cos.comp (hc 0))).mul
            ((Real.continuous_sin.comp (hc 1)).add
              (Real.continuous_cos.comp (hc 0)))))).aestronglyMeasurable
      4 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    dsimp [normSq3, dot3, abcFlow]
    have hs : ∀ t : ℝ, |Real.sin t| ≤ 1 := Real.abs_sin_le_one
    have hc : ∀ t : ℝ, |Real.cos t| ≤ 1 := Real.abs_cos_le_one
    have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → (a + b) * (a + b) ≤ 4 := fun a b ha hb ↦ by
      have := abs_le.mp ha; have := abs_le.mp hb; nlinarith
    have h0 := hb _ _ (hs (toVec3 p 2)) (hc (toVec3 p 1))
    have h1 := hb _ _ (hs (toVec3 p 0)) (hc (toVec3 p 2))
    have h2 := hb _ _ (hs (toVec3 p 1)) (hc (toVec3 p 0))
    nlinarith
  exact (prodi_serrin_trilinear_bound_w12_linf (ν := 1) one_pos hw
    (fun _ ↦ measurable_const) (fun _ _ ↦ measurable_const) hv_m hv_top).2

/-- Concrete verification of `prodi_serrin_weak_strong_uniqueness_linf` (endpoint `q = ∞, p = 2`)
on `w = 0, v = abcFlow`. -/
theorem abcFlow_weak_strong_uniqueness_zero :
    (∀ t ∈ Icc (0 : ℝ) 1, torusIntegral3 (2 * Real.pi) (fun _ ↦ normSq3 0) = 0) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, (fun _ : Tri3 ↦ (0 : Vec3)) =ᵐ[torusMeas (2 * Real.pi)] 0) ∧
    ∫ _s in Ioc (0 : ℝ) 1,
      torusIntegral3 (2 * Real.pi) (fun _ ↦ ∑ _k : Fin 3, ∑ _i : Fin 3, (0 : ℝ) ^ 2) = 0 := by
  have hw : MemPeriodicW12Vec (2 * Real.pi) (fun _ ↦ 0) (fun _ _ _ ↦ 0) :=
    fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, memLp_const 0, fun _ ↦ memLp_const 0,
      fun _ _ _ _ ↦ by simp⟩
  have hv_m : ∀ k : Fin 3, Measurable (fun x : Vec3 ↦ abcFlow x k) := fun k ↦ by
    fin_cases k <;> dsimp [abcFlow] <;>
      exact (Real.continuous_sin.comp (continuous_apply _)).measurable.add
        (Real.continuous_cos.comp (continuous_apply _)).measurable
  have hv_top : MemLp (fun p : Tri3 ↦ Real.sqrt (normSq3 (abcFlow (toVec3 p))))
      ⊤ (torusMeas (2 * Real.pi)) := by
    refine MemLp.of_bound
      (Real.continuous_sqrt.comp (by
        unfold normSq3 dot3 abcFlow
        have hc : ∀ i : Fin 3, Continuous (fun p : Tri3 ↦ toVec3 p i) :=
          fun i ↦ (continuous_apply i).comp continuous_toVec3
        exact (((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1))).mul
            ((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1)))).add
          (((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2))).mul
            ((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2)))) |>.add
          (((Real.continuous_sin.comp (hc 1)).add (Real.continuous_cos.comp (hc 0))).mul
            ((Real.continuous_sin.comp (hc 1)).add
              (Real.continuous_cos.comp (hc 0)))))).aestronglyMeasurable
      4 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    dsimp [normSq3, dot3, abcFlow]
    have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → (a + b) * (a + b) ≤ 4 := fun a b ha hb ↦ by
      have := abs_le.mp ha; have := abs_le.mp hb; nlinarith
    have h0 := hb _ _ (Real.abs_sin_le_one (toVec3 p 2)) (Real.abs_cos_le_one (toVec3 p 1))
    have h1 := hb _ _ (Real.abs_sin_le_one (toVec3 p 0)) (Real.abs_cos_le_one (toVec3 p 2))
    have h2 := hb _ _ (Real.abs_sin_le_one (toVec3 p 1)) (Real.abs_cos_le_one (toVec3 p 0))
    nlinarith
  exact prodi_serrin_weak_strong_uniqueness_linf (L := 2 * Real.pi) (ν := 1) (T := 1) (M := 0)
    (w := fun _ _ ↦ 0) (v := fun _ ↦ abcFlow) (dw := fun _ _ _ _ ↦ 0)
    one_pos zero_le_one le_rfl (fun _ _ ↦ hw) (fun _ _ _ ↦ measurable_const)
    (fun _ _ _ _ ↦ measurable_const) (fun _ _ ↦ hv_m) (fun _ _ ↦ hv_top)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    aestronglyMeasurable_const (fun _ _ ↦ by simp [normSq3, dot3, torusIntegral3])
    (by simp [normSq3, dot3, torusIntegral3])
    (fun _ _ ↦ by simp [normSq3, dot3, torusIntegral3, trilinearConvect3])
    (fun _ _ ↦ by simp [trilinearConvect3, torusIntegral3])
    (fun _ _ ↦ by simp [torusIntegral3])

/-- Non-zero concrete verification of `prodi_serrin_weak_strong_stability_linf` (endpoint
`q = ∞, p = 2`) on the **non-zero** constant vector field `w ≡ (1, 1, 1)` (`dw = 0`,
`normSq3 w = 3 > 0`, `E = 3 * (2π)³ > 0`) and `v = abcFlow`. -/
theorem abcFlow_prodi_serrin_stability_const :
    let L := 2 * Real.pi
    let U := torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (abcFlow x)))
    ∀ t ∈ Icc (0 : ℝ) 1,
      torusIntegral3 L (fun _ ↦ normSq3 (fun _ : Fin 3 ↦ (1 : ℝ))) +
      1 * ∫ _s in Ioc (0 : ℝ) t,
        torusIntegral3 L (fun _ ↦ ∑ _k : Fin 3, ∑ _i : Fin 3, (0 : ℝ) ^ 2) ≤
      torusIntegral3 L (fun _ ↦ normSq3 (fun _ : Fin 3 ↦ (1 : ℝ))) *
        Real.exp (∫ _s in Ioc (0 : ℝ) t, U ^ 2 / 1) := by
  intro L U
  have hL : 0 < L := by positivity
  have hw : MemPeriodicW12Vec L (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 0) :=
    fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, memLp_const 1, fun _ ↦ memLp_const 0,
      fun i ↦ hasPeriodicWeakPartial3_const L 1 i⟩
  have hv_m : ∀ k : Fin 3, Measurable (fun x : Vec3 ↦ abcFlow x k) := fun k ↦ by
    fin_cases k <;> dsimp [abcFlow] <;>
      exact (Real.continuous_sin.comp (continuous_apply _)).measurable.add
        (Real.continuous_cos.comp (continuous_apply _)).measurable
  have hv_top : MemLp (fun p : Tri3 ↦ Real.sqrt (normSq3 (abcFlow (toVec3 p))))
      ⊤ (torusMeas L) := by
    refine MemLp.of_bound
      (Real.continuous_sqrt.comp (by
        unfold normSq3 dot3 abcFlow
        have hc : ∀ i : Fin 3, Continuous (fun p : Tri3 ↦ toVec3 p i) :=
          fun i ↦ (continuous_apply i).comp continuous_toVec3
        exact (((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1))).mul
            ((Real.continuous_sin.comp (hc 2)).add (Real.continuous_cos.comp (hc 1)))).add
          (((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2))).mul
            ((Real.continuous_sin.comp (hc 0)).add (Real.continuous_cos.comp (hc 2)))) |>.add
          (((Real.continuous_sin.comp (hc 1)).add (Real.continuous_cos.comp (hc 0))).mul
            ((Real.continuous_sin.comp (hc 1)).add
              (Real.continuous_cos.comp (hc 0)))))).aestronglyMeasurable
      4 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    dsimp [normSq3, dot3, abcFlow]
    have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → (a + b) * (a + b) ≤ 4 := fun a b ha hb ↦ by
      have := abs_le.mp ha; have := abs_le.mp hb; nlinarith
    have h0 := hb _ _ (Real.abs_sin_le_one (toVec3 p 2)) (Real.abs_cos_le_one (toVec3 p 1))
    have h1 := hb _ _ (Real.abs_sin_le_one (toVec3 p 0)) (Real.abs_cos_le_one (toVec3 p 2))
    have h2 := hb _ _ (Real.abs_sin_le_one (toVec3 p 1)) (Real.abs_cos_le_one (toVec3 p 0))
    nlinarith
  set M := torusIntegral3 L (fun _ ↦ normSq3 (fun _ : Fin 3 ↦ (1 : ℝ)))
  have hM : 0 ≤ M := torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
  exact prodi_serrin_weak_strong_stability_linf (L := L) (ν := 1) (T := 1) (M := M)
    (w := fun _ _ _ ↦ (1 : ℝ)) (v := fun _ ↦ abcFlow) (dw := fun _ _ _ _ ↦ 0)
    one_pos zero_le_one hM (fun _ _ ↦ hw) (fun _ _ _ ↦ measurable_const)
    (fun _ _ _ _ ↦ measurable_const) (fun _ _ ↦ hv_m) (fun _ _ ↦ hv_top)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    aestronglyMeasurable_const (fun _ _ ↦ le_rfl) le_rfl
    (fun _ _ ↦ by simp [trilinearConvect3, torusIntegral3])
    (fun _ _ ↦ by simp [trilinearConvect3, torusIntegral3])
    (fun _ _ ↦ by simp [torusIntegral3])

end OptimizationDynamics.Test.PDE.Parabolic.ProdiSerrin3DNS
