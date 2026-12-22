/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ConstrainedPontryagin
public import OptimizationDynamics.OptimalControl.MeasureAdjoint
public import OptimizationDynamics.OptimalControl.NonsmoothSufficiency
public import OptimizationDynamics.OptimalControl.RadonFritzJohn
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regression Witnesses and Axiom Audit for Section 13 PMP (`13.15`–`13.17`)

Concrete non-vacuous instantiations and `#print axioms` audits for every `@[main_result]`
introduced in `MeasureAdjoint`, `RadonFritzJohn`, `ConstrainedPontryagin`, and
`NonsmoothSufficiency`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped InnerProductSpace BoundedContinuousFunction
open OptimizationDynamics.VariationalAnalysis
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.MeasureAdjoint
open OptimizationDynamics.OptimalControl.ConstrainedPontryagin
open OptimizationDynamics.OptimalControl.NonsmoothSufficiency

namespace OptimizationDynamicsTest.Section13PMPChecked

/-- Concrete `13.15` witness: a Dirac mass `δ₁` on `[0, 2]` induces a jump discontinuity
`p(t) = -1` for `t < 1` and `p(t) = 0` for `t ≥ 1` in the unique right-continuous `BV`
measure-valued adjoint costate. -/
example :
    ∃ p : ℝ → ℝ,
      IsMeasureAdjointCostate (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ ↦ (0 : ℝ)) 0
        (Measure.dirac 1) (fun _ ↦ (1 : ℝ)) 0 2 p ∧
      p 0 = -1 ∧ p 1 = 0 ∧ p 2 = 0 ∧
      BoundedVariationOn p (Icc 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ContinuousWithinAt p (Icc 0 2 ∩ Ici t) t) := by
  have hA : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ))
      (volume.restrict (Icc (0 : ℝ) 2)) := aestronglyMeasurable_const
  have hAnorm : IntegrableOn (fun _ : ℝ ↦ ‖(0 : ℝ →L[ℝ] ℝ)‖) (Icc (0 : ℝ) 2) := by
    simp
  have hg : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 2) := integrableOn_zero
  have hη_m : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ))
      ((Measure.dirac 1).restrict (Ioc (0 : ℝ) 2)) := aestronglyMeasurable_const
  have hη_b : ∀ᵐ s ∂(Measure.dirac 1).restrict (Ioc (0 : ℝ) 2), ‖(1 : ℝ)‖ ≤ 1 :=
    Eventually.of_forall fun _ ↦ by norm_num
  obtain ⟨p, hp, _⟩ := existsUnique_measure_adjoint_costate (by norm_num : (0 : ℝ) ≤ 2)
    hA hAnorm hg hη_m zero_le_one hη_b 0
  have hbv := boundedVariation_of_isMeasureAdjointCostate (by norm_num : (0 : ℝ) ≤ 2)
    hAnorm hA hg hη_m zero_le_one hη_b hp
  have hrc := rightContinuous_of_isMeasureAdjointCostate (by norm_num : (0 : ℝ) ≤ 2)
    hAnorm hA hg hη_m hη_b hp
  have hp0 : p 0 = -1 := by
    have h := hp.2.2.2 0 (by norm_num)
    simpa [Measure.dirac_apply' _ measurableSet_Ioc, (by norm_num : (1 : ℝ) ∈ Ioc (0 : ℝ) 2)]
      using h
  have hp1 : p 1 = 0 := by
    have h := hp.2.2.2 1 (by norm_num)
    simpa [Measure.dirac_apply' _ measurableSet_Ioc, (by norm_num : (1 : ℝ) ∉ Ioc (1 : ℝ) 2)]
      using h
  have hp2 : p 2 = 0 := by
    have h := hp.2.2.2 2 (by norm_num)
    simpa using h
  exact ⟨p, hp, hp0, hp1, hp2, hbv, hrc⟩

/-- Concrete `13.15`/`13.16` witness: Slater Riesz–Markov multiplier for minimizing `J(u) = u`
subject to `1 - u ≤ 0` on `X = [0, 1]` yields a genuinely **nonzero** Radon measure `μ` with
`μ(X) = 1`. -/
example :
    ∃ μ : Measure (Icc (0 : ℝ) 1), μ.Regular ∧ IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      (μ.real univ) = 1 := by
  let J : ℝ → ℝ := id
  let G_path : ℝ → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun u ↦ BoundedContinuousFunction.const _ (1 - u)
  let G_path' : ℝ →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (BoundedContinuousFunction.const _ (-1 : ℝ))
  have hGp_fderiv : HasFDerivAt G_path G_path' 1 := by
    let c1 : Icc (0 : ℝ) 1 →ᵇ ℝ := BoundedContinuousFunction.const (Icc (0 : ℝ) 1) (1 : ℝ)
    have h1 : HasFDerivAt (fun _ : ℝ ↦ c1) (0 : ℝ →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ)) (1 : ℝ) :=
      hasFDerivAt_const c1 (1 : ℝ)
    have h2 : HasFDerivAt (fun u : ℝ ↦ u • c1) ((ContinuousLinearMap.id ℝ ℝ).smulRight c1) 1 :=
      (hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).smul_const c1
    have hsub := h1.sub h2
    convert hsub using 1
    · funext u; ext x; simp [G_path, c1]
    · ext v; simp [G_path', c1]
  obtain ⟨μ, hμ_reg, hμ_fin, _, _, hstat⟩ := exists_radon_multiplier_slater
    (U := ℝ) (X := Icc (0 : ℝ) 1)
    (K := (univ : Set ℝ)) convex_univ (J := J) (G := G_path)
    (fun x ↦ ⟨convex_univ, fun a _ b _ c d _ _ hcd ↦ by
      change 1 - (c * a + d * b) ≤ c * (1 - a) + d * (1 - b); linarith⟩)
    (hasFDerivAt_id (1 : ℝ)) hGp_fderiv (mem_univ _)
    (fun _ ↦ by simp [G_path])
    (fun v hv ↦ by
      have h0 : 1 - v ≤ 0 := hv.2 ⟨0, le_rfl, zero_le_one⟩
      change (1 : ℝ) ≤ v; linarith)
    ⟨2, mem_univ _, fun _ ↦ by simp [G_path]⟩
  have hmass : μ.real univ = 1 := by
    have h2 := hstat 2 (mem_univ _)
    have h0 := hstat 0 (mem_univ _)
    have hev : ∀ v : ℝ, ∫ x : Icc (0 : ℝ) 1, G_path' (v - 1) x ∂μ = -(v - 1) * μ.real univ := by
      intro v
      have : (fun x : Icc (0 : ℝ) 1 ↦ G_path' (v - 1) x) = fun _ ↦ -(v - 1) := by
        ext x; simp [G_path']
      rw [this, integral_const, smul_eq_mul, mul_comm]
    rw [hev 2] at h2
    rw [hev 0] at h0
    change 0 ≤ (2 - 1) + -(2 - 1) * μ.real univ at h2
    change 0 ≤ (0 - 1) + -(0 - 1) * μ.real univ at h0
    linarith
  have hne : μ ≠ 0 := by
    intro h0; simp [h0] at hmass
  exact ⟨μ, hμ_reg, hμ_fin, hne, hmass⟩

/-- Concrete `13.16` witness: autonomous free-terminal-time Hamiltonian transversality
`H(T*, x*(T*), u*(T*), p(T*)) = -1 = ∂_T Φ` on `T* = 1 ∈ (0, 2)`. -/
example :
    pontryaginHamiltonian (fun (_ : ℝ) (_ : ℝ) (_ : ℝ) ↦ (0 : ℝ))
      (fun _ _ _ ↦ (1 : ℝ)) 1 0 0 0 = -1 := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let L : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let Φ : ℝ × ℝ → ℝ := fun q ↦ (q.1 - 1) ^ 2 - q.1
  have hΦ_deriv : HasFDerivAt Φ
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (-1 : ℝ)).coprod (innerSL ℝ (0 : ℝ)))
      (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 - t) (-1) 1 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have heq : (fun h : ℝ ↦ h⁻¹ • (((1 + h - 1) ^ 2 - (1 + h)) - ((1 - 1) ^ 2 - 1))) =ᶠ[𝓝[≠] 0]
          fun h : ℝ ↦ h - 1 := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hne : h ≠ 0 := hh
        simp only [smul_eq_mul]
        field_simp [hne]; ring
      refine (Tendsto.congr' heq.symm ?_)
      have hc : ContinuousAt (fun h : ℝ ↦ h - 1) 0 := continuousAt_id.sub continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomp := h1.hasFDerivAt.comp (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hlin : ((ContinuousLinearMap.id ℝ ℝ).smulRight (-1 : ℝ)).coprod (innerSL ℝ (0 : ℝ)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      ext <;> simp
    rw [hlin]
    exact hcomp
  have hp : IsAdjointCostate (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ ↦ (0 : ℝ)) (-(0 : ℝ))
      0 1 (fun _ ↦ (0 : ℝ)) := ⟨continuousOn_const, fun t _ ↦ by simp⟩
  have hopt_end : ∀ᶠ T in 𝓝 (1 : ℝ), T ∈ Icc (0 : ℝ) 2 →
      Φ (1, 0) + ∫ _ in (0 : ℝ)..1, L 0 0 ≤
        Φ (T, 0 + (T - 1) • f 0 0) + (∫ _ in (0 : ℝ)..1, L 0 0) + (T - 1) * L 0 0 :=
    Eventually.of_forall fun T _ ↦ by
      simp only [Φ, f, L, smul_zero, add_zero, mul_one]
      nlinarith [sq_nonneg (T - 1)]
  exact free_terminal_time_pmp_autonomous (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
    f L Φ (x_star := fun _ ↦ 0) (u_star := fun _ ↦ 0) (-1) 0 hΦ_deriv hp hopt_end

/-- Helper: `0 ∈ clarkeSubdiff |·| 0` on `ℝ`. -/
private lemma zero_mem_clarkeSubdiff_abs :
    (0 : ℝ →L[ℝ] ℝ) ∈ clarkeSubdiff (fun x : ℝ ↦ |x|) 0 := by
  intro d
  change ((0 : ℝ) : EReal) ≤ clarkeDirDeriv (fun x : ℝ ↦ |x|) 0 d
  rw [clarkeDirDeriv_def]
  -- Direct `le_limsup_of_frequently_le` along `(0, t)` with `t > 0`.
  have hfreq : ∃ᶠ q : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ((0 : ℝ) : EReal) ≤ (((|q.1 + q.2 * d| - |q.1|) / q.2 : ℝ) : EReal) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hU
    have h0V : (0 : ℝ) ∈ V := mem_of_mem_nhds hV
    have htW : (W ∩ Ioi (0 : ℝ)).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem hW self_mem_nhdsWithin)
    obtain ⟨t, ht_in, ht_pos⟩ := htW
    refine ⟨(0, t), hVW ⟨h0V, ht_in⟩, ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by
      simp only [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos ht_pos]
      rw [mul_div_cancel_left₀ _ ht_pos.ne']
      exact abs_nonneg d)
  have hcob : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (fun q : ℝ × ℝ ↦ (((|q.1 + q.2 * d| - |q.1|) / q.2 : ℝ) : EReal)) := by
    refine ⟨((|d| : ℝ) : EReal), ?_⟩
    rw [Filter.eventually_map]
    have hm : (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
      Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin
    filter_upwards [hm] with ⟨z, t⟩ ⟨_, ht⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have ht0 : 0 < t := ht
    rw [div_le_iff₀ ht0]
    have h := abs_add_le z (t * d)
    rw [abs_mul, abs_of_pos ht0] at h
    linarith
  exact Filter.le_limsup_of_frequently_le hfreq hcob

/-- Concrete `13.17` Banach-space witness: nonsmooth terminal cost `Φ(x) = |x|` with nonconvex
control set `U_set = {0, 1}` on `[0, 1]`. -/
theorem ex_banach_clarke_arrow_abs :
    ∀ {x : ℝ → ℝ} {w : ℝ → ℝ},
      x 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, x t = 0 + ∫ s in (0 : ℝ)..t, w s) →
      IntegrableOn w (Icc (0 : ℝ) 1) →
      ContinuousOn x (Icc (0 : ℝ) 1) →
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), w t ∈ ({0, 1} : Set ℝ)) →
      |(0 : ℝ)| + ∫ _ in (0 : ℝ)..1, (0 : ℝ) ≤ |x 1| + ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
  intro x w hx0 hxe hwi hxc hw_in
  have hΦ_lip : IsLocallyLipschitzAt (fun y : ℝ ↦ |y|) 0 :=
    ⟨1, zero_le_one, univ, Filter.univ_mem, fun y _ z _ ↦ by
      simpa [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub y z⟩
  have hΦ_conv : ConvexOn ℝ univ (fun y : ℝ ↦ |y|) := by
    refine ⟨convex_univ, fun a _ b _ c d hc hd _ ↦ ?_⟩
    simpa [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd] using
      norm_add_le (c • a) (d • b)
  have hHmax0 : ∀ (t x : ℝ),
      banachMaximizedHamiltonian (fun _ _ v ↦ v) (fun _ _ _ ↦ (0 : ℝ))
        ({0, 1} : Set ℝ) t x (0 : StrongDual ℝ ℝ) = 0 := by
    intro t x; simp [banachMaximizedHamiltonian, banachHamiltonian]
  exact banach_clarke_arrow_sufficient_optimality (E := ℝ) (U := ℝ) (r := 0)
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ _ v ↦ v) (fun _ _ _ ↦ 0) (fun y : ℝ ↦ |y|) univ ({0, 1} : Set ℝ) 0
    Fin.elim0 Fin.elim0 (fun j ↦ j.elim0)
    (fun _ _ ↦ 0) (0 : Measure ℝ) (fun _ ↦ 0)
    (x_star := fun _ ↦ 0) (u_star := fun _ ↦ 0)
    rfl (fun _ _ ↦ by simp) integrableOn_zero integrableOn_zero continuousOn_const
    (Eventually.of_forall fun _ ↦ by simp) (by simp)
    (Eventually.of_forall fun _ ↦ by simp)
    hΦ_conv hΦ_lip 0 zero_mem_clarkeSubdiff_abs
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    (by simp) (by simp) aestronglyMeasurable_const (Mη := 0) (Eventually.of_forall fun _ ↦ by simp)
    (by simp)
    (A := fun _ ↦ 0) aestronglyMeasurable_const (by simp)
    (g := fun _ ↦ 0) integrableOn_zero
    (p := fun _ ↦ 0)
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ⟨0, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp⟩
    (Eventually.of_forall fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [banachHamiltonian]⟩)
    (Eventually.of_forall fun _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp [hHmax0]⟩)
    (Eventually.of_forall fun _ ↦ ⟨0, le_rfl, univ, Filter.univ_mem, fun _ _ _ _ ↦ by
      simp [hHmax0]⟩)
    (Eventually.of_forall fun t _ ↦ by
      have h0 : (fun y : ℝ ↦ -banachMaximizedHamiltonian (fun _ _ v ↦ v)
          (fun _ _ _ ↦ (0 : ℝ)) ({0, 1} : Set ℝ) t y (0 : StrongDual ℝ ℝ)) = fun _ ↦ 0 := by
        ext y; simp [hHmax0]
      rw [h0]
      simp [clarkeDirDeriv_def])
    (Eventually.of_forall fun _ _ _ ↦ by simp [banachHamiltonian])
    hx0 hxe hwi integrableOn_zero hxc (fun _ _ ↦ mem_univ _)
    hw_in (fun j ↦ j.elim0) (fun _ _ ↦ le_rfl) (by simp)

/-! ### Axiom Audit for All 14 Section 13 `@[main_result]` Declarations -/

#print axioms isMeasureAdjointCostate_zero_iff
#print axioms existsUnique_measure_adjoint_costate
#print axioms rightContinuous_of_isMeasureAdjointCostate
#print axioms boundedVariation_of_isMeasureAdjointCostate
#print axioms measure_adjoint_duality
#print axioms exists_radon_multiplier_fritz_john
#print axioms exists_radon_multiplier_slater
#print axioms state_constrained_convex_pmp
#print axioms free_terminal_time_pmp_autonomous
#print axioms endpoint_constrained_pmp_nonconvex
#print axioms clarke_mangasarian_sufficient_optimality
#print axioms clarke_arrow_sufficient_optimality
#print axioms clarke_free_terminal_time_sufficient
#print axioms banach_clarke_arrow_sufficient_optimality

end OptimizationDynamicsTest.Section13PMPChecked
