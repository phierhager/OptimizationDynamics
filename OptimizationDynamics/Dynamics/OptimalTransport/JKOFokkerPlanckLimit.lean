/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.FreeEnergyJKO
public import OptimizationDynamics.Dynamics.OptimalTransport.WassersteinGradientFlow
public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance

/-!
# Discrete-to-Continuous JKO → Fokker–Planck Limits and Action Bounds

Connects the existing Jordan–Kinderlehrer–Otto (JKO) modules (`FreeEnergyJKO.lean`,
`WassersteinGradientFlow.lean`, `Potential.lean`) to weak continuity / Fokker–Planck PDEs
(`MultidimContinuity.lean`), advancing `[jordan1998]` Theorem 5.1 and `[ambrosio2008]` Chapter 11:

1. **Pointwise proximal Euler–Lagrange identity (`potentialProxMap_sub_eq_neg_smul_grad`)**:
   For any `C¹` convex potential `V : E → ℝ` and `τ > 0`, the point prox map `y := prox_{τ V}(x)`
   obeys `y - x = -τ • ∇V(y)` and exact dissipation `‖y - x‖² ≤ 2 τ (V x - V y)`.
2. **Discrete weak continuity identity (`potential_jko_discrete_continuity`)**:
   For every `φ : BoundedC2Test E`, one `potentialJKOStep` obeys
   `|(∫ φ dμ') - (∫ φ dμ) + τ ∫ ⟪∇ φ, ∇ V⟫ dμ'| ≤`
   `(φ.bound₂ / 2) ∫ ‖T x - x‖² dμ ≤ φ.bound₂ τ (∫ V dμ - ∫ V dμ')`.
3. **Telescoping multi-step estimate (`potential_jko_telescoping_continuity`)**:
   Summing over `k = 0, …, N - 1` yields the explicit `O(τ)` weak continuity remainder
   `|(∫ φ dμ_N) - (∫ φ dμ₀) + τ ∑_{k=0}^{N-1} ∫ ⟪∇ φ, ∇ V⟫ dμ_{k+1}| ≤`
   `φ.bound₂ * τ * (∫ V dμ₀ - ∫ V dμ_N)`.
4. **Discrete-to-continuous weak continuity limit (`potential_jko_limit_weak_continuity`)**:
   Under `L`-Lipschitz gradient `∇V` and the `exists_wasserstein_potential_gradient_flow` continuum
   limit `U`, the telescoping JKO scheme converges directly to the weak continuity integral equation
   `(∫ φ d(U t)) - (∫ φ dμ₀) = -∫ s in Icc 0 t, ∫ ⟪∇ φ, ∇ V⟫ d(U s)` for every `t ≥ 0` and
   `φ : BoundedC2Test E` (`β = 0` JKO → continuity PDE limit).
5. **Free-energy JKO discrete action & Hölder `W₂` bounds (`free_energy_jko_action_bound`,
   `free_energy_jko_holder_w2_le`)**:
   Lifts `free_energy_jko_dissipation_sum` to the finite-horizon discrete Benamou–Brenier action
   bound `∑_{k=0}^{N-1} W₂²(μ_{k+2}, μ_{k+1}) / τ ≤ 2 (F(μ₁) - F(μ_{N+1}))` and uniform `1/2`-Hölder
   `W₂` equicontinuity for the De Giorgi piecewise-constant interpolation `jkoPiecewiseConst`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace OptimizationDynamics.JKOFokkerPlanckLimit

section PotentialJKOEulerLagrange

variable {d : ℕ}

/-- Pointwise Euler–Lagrange optimality condition for `potentialProxMap` on
`E = EuclideanSpace ℝ (Fin d)`: if `V` is `C¹` and convex with gradient `gradV`, then
`y := potentialProxMap hV_cont hconv hτ x` satisfies `y - x = -τ • gradV y`. -/
theorem potentialProxMap_sub_eq_neg_smul_grad
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hV_cont : Continuous V) (hconv : ConvexOn ℝ univ V) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) :
    potentialProxMap hV_cont hconv hτ x - x =
      (-τ) • gradV (potentialProxMap hV_cont hconv hτ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  set y : E := potentialProxMap hV_cont hconv hτ x with hy_def
  let J : E → ℝ := fun z ↦ V z + ‖z - x‖ ^ 2 / (2 * τ)
  have hmin : IsLocalMin J y := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    change V y + ‖y - x‖ ^ 2 / (2 * τ) ≤ V z + ‖z - x‖ ^ 2 / (2 * τ)
    simpa only [dist_eq_norm] using potentialProxMap_objective_le hV_cont hconv hτ x z
  have hq : HasFDerivAt (fun z : E ↦ ‖z - x‖ ^ 2 / (2 * τ))
      (innerSL ℝ (τ⁻¹ • (y - x))) y := by
    have h1 : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x
    have h2 : HasFDerivAt (fun z : E ↦ inner ℝ (z - x) (z - x))
        ((2 : ℝ) • innerSL ℝ (y - x)) y := by
      convert h1.inner ℝ h1 using 1
      ext v
      change (2 : ℝ) * inner ℝ (y - x) v = inner ℝ (y - x) v + inner ℝ v (y - x)
      rw [real_inner_comm v (y - x)]; ring
    have heq : (fun z : E ↦ ‖z - x‖ ^ 2 / (2 * τ)) =
        fun z : E ↦ (2 * τ)⁻¹ * inner ℝ (z - x) (z - x) := by
      funext z; rw [real_inner_self_eq_norm_sq, div_eq_inv_mul]
    rw [heq]
    convert h2.const_mul (2 * τ)⁻¹ using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    field_simp [hτ.ne']
  have hJ_fd : HasFDerivAt J (innerSL ℝ (gradV y + τ⁻¹ • (y - x))) y := by
    convert (hV y).add hq using 1
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_add_left]
  have hzero : innerSL ℝ (gradV y + τ⁻¹ • (y - x)) = 0 := hmin.hasFDerivAt_eq_zero hJ_fd
  have hvec : gradV y + τ⁻¹ • (y - x) = 0 := by
    apply ext_inner_right ℝ
    intro v
    have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hzero
    simpa only [innerSL_apply_apply, zero_apply, inner_zero_left] using hv
  have h1 : τ⁻¹ • (y - x) = -gradV y := eq_neg_of_add_eq_zero_right hvec
  have h2 := congrArg (fun w : E ↦ τ • w) h1
  simpa only [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_neg, neg_smul] using h2

/-- Second-order Taylor remainder bound for `BoundedC2Test`:
`|φ x - φ y - ⟪∇ φ y, x - y⟫| ≤ (φ.bound₂ / 2) * ‖x - y‖ ^ 2`. -/
lemma boundedC2Test_taylor_rem_le (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    |φ x - φ y - inner ℝ (gradient φ y) (x - y)| ≤ (φ.bound₂ / 2) * ‖x - y‖ ^ 2 := by
  let h : EuclideanSpace ℝ (Fin d) := x - y
  let f : ℝ → ℝ := fun s ↦ φ (y + s • h) - φ y - s * inner ℝ (gradient φ y) h
  let f' : ℝ → ℝ := fun s ↦ inner ℝ (gradient φ (y + s • h) - gradient φ y) h
  have hf_d : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • h) h s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const h).const_add y
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (y + t • h))
        (inner ℝ (gradient φ (y + s • h)) h) s := by
      have hd := (φ.differentiable (y + s • h)).hasFDerivAt.comp_hasDerivAt s hline
      rwa [← inner_gradient_eq_fderiv] at hd
    have hlin : HasDerivAt (fun t : ℝ ↦ t * inner ℝ (gradient φ y) h)
        (inner ℝ (gradient φ y) h) s := by
      simpa using (hasDerivAt_id s).mul_const (inner ℝ (gradient φ y) h)
    convert (hcomp.sub_const (φ y)).sub hlin using 1
    dsimp only [f']; rw [inner_sub_left]
  have hf'_bound : ∀ s ∈ Icc (0 : ℝ) 1, |f' s| ≤ φ.bound₂ * ‖h‖ ^ 2 * s := fun s hs ↦ by
    let g : ℝ → ℝ := fun t ↦ inner ℝ (gradient φ (y + t • h)) h
    have hg_d : ∀ t : ℝ, HasDerivAt g
        ((fderiv ℝ (fderiv ℝ φ) (y + t • h) h) h) t := fun t ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ y + r • h) h t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add y
      have heq : g = fun r ↦ (fderiv ℝ φ (y + r • h)) h := by
        funext r; dsimp only [g]; rw [inner_gradient_eq_fderiv]
      rw [heq]
      have hfd1 : HasFDerivAt (fun z ↦ fderiv ℝ φ z)
          (fderiv ℝ (fderiv ℝ φ) (y + t • h)) (y + t • h) :=
        (φ.differentiable_fderiv (y + t • h)).hasFDerivAt
      have hfd2 := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (y + t • h) hfd1
      exact hfd2.comp_hasDerivAt t hline
    have hg_b : ∀ t ∈ Ico (0 : ℝ) s,
        ‖(fderiv ℝ (fderiv ℝ φ) (y + t • h) h) h‖ ≤ φ.bound₂ * ‖h‖ ^ 2 := fun t _ ↦ by
      calc ‖(fderiv ℝ (fderiv ℝ φ) (y + t • h) h) h‖
          ≤ ‖fderiv ℝ (fderiv ℝ φ) (y + t • h) h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (y + t • h)‖ * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (φ.bound₂ * ‖h‖) * ‖h‖ := by gcongr; exact φ.le_bound₂ _
        _ = φ.bound₂ * ‖h‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ ↦ (hg_d t).hasDerivWithinAt) hg_b s ⟨hs.1, le_rfl⟩
    have hdiff : g s - g 0 = f' s := by
      simp only [g, f', zero_smul, add_zero, inner_sub_left]
    rw [hdiff, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt
  have h_upper : ∀ s ∈ Icc (0 : ℝ) 1, f s - (φ.bound₂ / 2) * ‖h‖ ^ 2 * s ^ 2 ≤ 0 := fun s hs ↦ by
    let p : ℝ → ℝ := fun t ↦ f t - (φ.bound₂ / 2) * ‖h‖ ^ 2 * t ^ 2
    have hp_d : ∀ t : ℝ, HasDerivAt p (f' t - φ.bound₂ * ‖h‖ ^ 2 * t) t := fun t ↦ by
      have hsq : HasDerivAt (fun r : ℝ ↦ (φ.bound₂ / 2) * ‖h‖ ^ 2 * r ^ 2)
          (φ.bound₂ * ‖h‖ ^ 2 * t) t := by
        have hd := (hasDerivAt_pow 2 t).const_mul ((φ.bound₂ / 2) * ‖h‖ ^ 2)
        convert hd using 1
        norm_num; ring
      exact (hf_d t).sub hsq
    have hanti : AntitoneOn p (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ ↦ (hp_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hp_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have hmem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
          rw [(hp_d t).deriv]
          linarith [(abs_le.mp (hf'_bound t hmem)).2])
    have hp0 : p 0 = 0 := by simp [p, f]
    rw [← hp0]
    exact hanti ⟨le_rfl, zero_le_one⟩ hs hs.1
  have h_lower : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s + (φ.bound₂ / 2) * ‖h‖ ^ 2 * s ^ 2 := fun s hs ↦ by
    let q : ℝ → ℝ := fun t ↦ f t + (φ.bound₂ / 2) * ‖h‖ ^ 2 * t ^ 2
    have hq_d : ∀ t : ℝ, HasDerivAt q (f' t + φ.bound₂ * ‖h‖ ^ 2 * t) t := fun t ↦ by
      have hsq : HasDerivAt (fun r : ℝ ↦ (φ.bound₂ / 2) * ‖h‖ ^ 2 * r ^ 2)
          (φ.bound₂ * ‖h‖ ^ 2 * t) t := by
        have hd := (hasDerivAt_pow 2 t).const_mul ((φ.bound₂ / 2) * ‖h‖ ^ 2)
        convert hd using 1
        norm_num; ring
      exact (hf_d t).add hsq
    have hmono : MonotoneOn q (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hq_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hq_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have hmem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
          rw [(hq_d t).deriv]
          linarith [(abs_le.mp (hf'_bound t hmem)).1])
    have hq0 : q 0 = 0 := by simp [q, f]
    rw [← hq0]
    exact hmono ⟨le_rfl, zero_le_one⟩ hs hs.1
  have hu := h_upper 1 ⟨zero_le_one, le_rfl⟩
  have hl := h_lower 1 ⟨zero_le_one, le_rfl⟩
  have hf1 : f 1 = φ x - φ y - inner ℝ (gradient φ y) (x - y) := by
    simp [f, h]
  rw [hf1] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Single-step discrete weak continuity estimate for `potentialJKOStep` (`β = 0`).**
For any `C¹` convex nonnegative potential `V` with quadratic upper bound, `τ > 0`, `μ ∈ P₂(E)`,
and `φ : BoundedC2Test E`, setting `μ' := potentialJKOStep hV_cont hconv hτ μ`:
`|(∫ φ dμ') - (∫ φ dμ) + τ * ∫ ⟪∇ φ, ∇ V⟫ dμ'| ≤ φ.bound₂ * τ * (∫ V dμ - ∫ V dμ')`.
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Discrete Euler-Lagrange continuity estimate)"
  (relation := adapted)]
theorem potential_jko_discrete_continuity
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hV_cont : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x 0 ^ 2))
    {τ : ℝ} (hτ : 0 < τ)
    (μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    let μ' := potentialJKOStep hV_cont hconv hτ μ
    |(∫ x, φ x ∂(μ'.toProbabilityMeasure : Measure _)) -
      (∫ x, φ x ∂(μ.toProbabilityMeasure : Measure _)) +
      τ * ∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ'.toProbabilityMeasure : Measure _)| ≤
      φ.bound₂ * τ *
        ((∫ x, V x ∂(μ.toProbabilityMeasure : Measure _)) -
          (∫ y, V y ∂(μ'.toProbabilityMeasure : Measure _))) := by
  intro μ'
  let E := EuclideanSpace ℝ (Fin d)
  let T : E → E := potentialProxMap hV_cont hconv hτ
  have hT_cont : Continuous T := (lipschitzWith_potentialProxMap hV_cont hconv hτ).continuous
  have hT_meas : Measurable T := hT_cont.measurable
  have hV_int_μ : Integrable V (μ.toProbabilityMeasure : Measure E) :=
    integrable_potential_of_quadratic_bound hV_cont hnonneg C hbound μ
  have hV_int_μ' : Integrable V (μ'.toProbabilityMeasure : Measure E) :=
    integrable_potentialJKOStep hV_cont hconv hnonneg hτ μ
  have hVT_int : Integrable (fun x ↦ V (T x)) (μ.toProbabilityMeasure : Measure E) :=
    (integrable_map_measure hV_cont.aestronglyMeasurable hT_meas.aemeasurable).mp hV_int_μ'
  have hdist_le : ∀ x : E, ‖T x - x‖ ^ 2 ≤ 2 * τ * (V x - V (T x)) := fun x ↦ by
    have hobj := potentialProxMap_objective_le hV_cont hconv hτ x x
    rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero, dist_eq_norm] at hobj
    have h1 : ‖T x - x‖ ^ 2 / (2 * τ) ≤ V x - V (T x) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * τ)
    field_simp [hτ.ne'] at h2
    linarith
  have hsq_int : Integrable (fun x : E ↦ ‖T x - x‖ ^ 2) (μ.toProbabilityMeasure : Measure E) := by
    refine ((hV_int_μ.sub hVT_int).const_mul (2 * τ)).mono'
      ((hT_cont.sub continuous_id).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdist_le x
  have hpt : ∀ x : E,
      |φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x))| ≤
      (φ.bound₂ / 2) * ‖T x - x‖ ^ 2 := fun x ↦ by
    have hel : T x - x = (-τ) • gradV (T x) :=
      potentialProxMap_sub_eq_neg_smul_grad hV hV_cont hconv hτ x
    have hsub : x - T x = τ • gradV (T x) := by
      rw [← neg_sub (T x) x, hel, neg_smul, neg_neg]
    have htay := boundedC2Test_taylor_rem_le φ x (T x)
    rw [norm_sub_rev x (T x), hsub, real_inner_smul_right] at htay
    have hneg : |φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x))| =
        |φ x - φ (T x) - τ * inner ℝ (gradient φ (T x)) (gradV (T x))| := by
      rw [← abs_neg]; ring_nf
    rw [hneg]
    exact htay
  have hφT_int : Integrable (fun x ↦ φ (T x)) (μ.toProbabilityMeasure : Measure E) :=
    (integrable_map_measure φ.continuous.aestronglyMeasurable hT_meas.aemeasurable).mp
      (φ.integrable_of_finiteMeasure _)
  have hφ_int : Integrable (fun x ↦ φ x) (μ.toProbabilityMeasure : Measure E) :=
    φ.integrable_of_finiteMeasure _
  have hgrad_int_μ' : Integrable (fun y ↦ inner ℝ (gradient φ y) (gradV y))
      (μ'.toProbabilityMeasure : Measure E) := by
    have hgrad_T_int : Integrable (fun x ↦ τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
        (μ.toProbabilityMeasure : Measure E) := by
      have hdom : Integrable (fun x ↦ (φ.bound₂ / 2) * ‖T x - x‖ ^ 2 + |φ (T x) - φ x|)
          (μ.toProbabilityMeasure : Measure E) :=
        (hsq_int.const_mul _).add (hφT_int.sub hφ_int).abs
      have hmeas : AEStronglyMeasurable (fun x ↦ τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
          (μ.toProbabilityMeasure : Measure E) := by
        have heq : (fun x ↦ τ * inner ℝ (gradient φ (T x)) (gradV (T x))) =
            fun x ↦ inner ℝ (gradient φ (T x)) (x - T x) := by
          funext x
          have hel := potentialProxMap_sub_eq_neg_smul_grad hV hV_cont hconv hτ x
          have hsub : x - T x = τ • gradV (T x) := by
            rw [← neg_sub (T x) x, hel, neg_smul, neg_neg]
          rw [hsub, real_inner_smul_right]
        rw [heq]
        exact (continuous_inner.comp (((continuous_gradient_of_boundedC2Test φ).comp hT_cont).prodMk
          (continuous_id.sub hT_cont))).aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := hpt x
      have htri := abs_sub (φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
        (φ (T x) - φ x)
      simp only [add_sub_cancel_left] at htri
      linarith
    have h_inner_T_int : Integrable (fun x ↦ inner ℝ (gradient φ (T x)) (gradV (T x)))
        (μ.toProbabilityMeasure : Measure E) := by
      simpa only [inv_mul_cancel_left₀ hτ.ne'] using hgrad_T_int.const_mul τ⁻¹
    have hmeas_y : AEStronglyMeasurable (fun y ↦ inner ℝ (gradient φ y) (gradV y))
        (μ'.toProbabilityMeasure : Measure E) := by
      refine AEStronglyMeasurable.congr ?_ (ae_of_all _ fun _ ↦ rfl)
      have hgradV_m : StronglyMeasurable gradV := by
        have : gradV = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y) := by
          funext y; rw [(hV y).fderiv]
          exact ((InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl).symm
        rw [this]
        exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
          (measurable_fderiv ℝ V) |>.stronglyMeasurable
      exact (continuous_inner.measurable.comp
        ((continuous_gradient_of_boundedC2Test φ).measurable.prodMk
          hgradV_m.measurable)).aestronglyMeasurable
    change Integrable _ ((μ.toProbabilityMeasure : Measure E).map T)
    exact (integrable_map_measure hmeas_y hT_meas.aemeasurable).mpr h_inner_T_int
  have hgrad_T_int : Integrable (fun x ↦ inner ℝ (gradient φ (T x)) (gradV (T x)))
      (μ.toProbabilityMeasure : Measure E) :=
    (integrable_map_measure hgrad_int_μ'.aestronglyMeasurable hT_meas.aemeasurable).mp hgrad_int_μ'
  have hlhs_eq : (∫ x, φ x ∂(μ'.toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(μ.toProbabilityMeasure : Measure E)) +
        τ * ∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ'.toProbabilityMeasure : Measure E) =
      ∫ x, (φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
        ∂(μ.toProbabilityMeasure : Measure E) := by
    have h1 : ∫ x, φ x ∂(μ'.toProbabilityMeasure : Measure E) =
        ∫ x, φ (T x) ∂(μ.toProbabilityMeasure : Measure E) :=
      integral_map hT_meas.aemeasurable φ.continuous.aestronglyMeasurable
    have h2 : ∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ'.toProbabilityMeasure : Measure E) =
        ∫ x, inner ℝ (gradient φ (T x)) (gradV (T x)) ∂(μ.toProbabilityMeasure : Measure E) :=
      integral_map hT_meas.aemeasurable hgrad_int_μ'.aestronglyMeasurable
    rw [h1, h2, ← integral_const_mul, ← integral_sub hφT_int hφ_int]
    exact (integral_add (hφT_int.sub hφ_int) (hgrad_T_int.const_mul τ)).symm
  rw [hlhs_eq]
  calc |∫ x, (φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
          ∂(μ.toProbabilityMeasure : Measure E)|
      ≤ ∫ x, |φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x))|
          ∂(μ.toProbabilityMeasure : Measure E) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun x ↦ φ (T x) - φ x + τ * inner ℝ (gradient φ (T x)) (gradV (T x)))
    _ ≤ ∫ x, (φ.bound₂ / 2) * ‖T x - x‖ ^ 2 ∂(μ.toProbabilityMeasure : Measure E) :=
        integral_mono ((hφT_int.sub hφ_int).add (hgrad_T_int.const_mul τ)).abs
          (hsq_int.const_mul _) hpt
    _ ≤ ∫ x, (φ.bound₂ / 2) * (2 * τ * (V x - V (T x))) ∂(μ.toProbabilityMeasure : Measure E) :=
        integral_mono (hsq_int.const_mul _) ((hV_int_μ.sub hVT_int).const_mul _ |>.const_mul _)
          fun x ↦ mul_le_mul_of_nonneg_left (hdist_le x) (by positivity [φ.nonneg₂])
    _ = φ.bound₂ * τ *
          ((∫ x, V x ∂(μ.toProbabilityMeasure : Measure E)) -
            (∫ y, V y ∂(μ'.toProbabilityMeasure : Measure E))) := by
        have hV_map : ∫ y, V y ∂(μ'.toProbabilityMeasure : Measure E) =
            ∫ x, V (T x) ∂(μ.toProbabilityMeasure : Measure E) :=
          integral_map hT_meas.aemeasurable hV_cont.aestronglyMeasurable
        rw [hV_map, integral_const_mul, integral_const_mul, integral_sub hV_int_μ hVT_int]
        ring

/-- **Telescoping multi-step discrete JKO continuity identity (`O(τ)` remainder).** -/
theorem potential_jko_telescoping_continuity
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hV_cont : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x 0 ^ 2))
    {τ : ℝ} (hτ : 0 < τ)
    (μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    let step := potentialJKOStep hV_cont hconv hτ
    |(∫ x, φ x ∂((step^[N] μ₀).toProbabilityMeasure : Measure _)) -
      (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure _)) +
      τ * ∑ k ∈ Finset.range N,
        ∫ y, inner ℝ (gradient φ y) (gradV y)
          ∂((step^[k + 1] μ₀).toProbabilityMeasure : Measure _)| ≤
      φ.bound₂ * τ *
        ((∫ x, V x ∂(μ₀.toProbabilityMeasure : Measure _)) -
          (∫ y, V y ∂((step^[N] μ₀).toProbabilityMeasure : Measure _))) := by
  intro step
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep_N := potential_jko_discrete_continuity hV hV_cont hconv hnonneg C hbound hτ
      (step^[N] μ₀) φ
    have hiter : step (step^[N] μ₀) = step^[N + 1] μ₀ :=
      (Function.iterate_succ_apply' step N μ₀).symm
    change |(∫ x, φ x ∂((step (step^[N] μ₀)).toProbabilityMeasure : Measure _)) -
      (∫ x, φ x ∂((step^[N] μ₀).toProbabilityMeasure : Measure _)) +
      τ * ∫ y, inner ℝ (gradient φ y) (gradV y)
        ∂((step (step^[N] μ₀)).toProbabilityMeasure : Measure _)| ≤
      φ.bound₂ * τ * ((∫ x, V x ∂((step^[N] μ₀).toProbabilityMeasure : Measure _)) -
        (∫ y, V y ∂((step (step^[N] μ₀)).toProbabilityMeasure : Measure _))) at hstep_N
    rw [hiter] at hstep_N
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : (∫ x, φ x ∂((step^[N + 1] μ₀).toProbabilityMeasure : Measure _)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure _)) +
        (τ * ∑ k ∈ Finset.range N,
          ∫ y, inner ℝ (gradient φ y) (gradV y)
            ∂((step^[k + 1] μ₀).toProbabilityMeasure : Measure _) +
        τ * ∫ y, inner ℝ (gradient φ y) (gradV y)
          ∂((step^[N + 1] μ₀).toProbabilityMeasure : Measure _)) =
      ((∫ x, φ x ∂((step^[N] μ₀).toProbabilityMeasure : Measure _)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure _)) +
        τ * ∑ k ∈ Finset.range N,
          ∫ y, inner ℝ (gradient φ y) (gradV y)
            ∂((step^[k + 1] μ₀).toProbabilityMeasure : Measure _)) +
      ((∫ x, φ x ∂((step^[N + 1] μ₀).toProbabilityMeasure : Measure _)) -
        (∫ x, φ x ∂((step^[N] μ₀).toProbabilityMeasure : Measure _)) +
        τ * ∫ y, inner ℝ (gradient φ y) (gradV y)
          ∂((step^[N + 1] μ₀).toProbabilityMeasure : Measure _)) := by
      ring
    rw [hsplit]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ih hstep_N
      _ = _ := by ring

end PotentialJKOEulerLagrange

section FreeEnergyJKOActionAndHolder

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X]
  [SecondCountableTopology X]

/-- De Giorgi / JKO piecewise-constant time interpolation `μ_τ(t) := seq ⌈t / τ⌉₊` (`t ≥ 0`). -/
def jkoPiecewiseConst {o : X} (τ : ℝ) (seq : ℕ → WassersteinTwoProbability o) (t : ℝ) :
    WassersteinTwoProbability o :=
  seq ⌈t / τ⌉₊

/-- **Finite-horizon discrete Benamou–Brenier action bound for `freeEnergyJKOIterate`**
(`[jordan1998]`). For any `N : ℕ`, the discrete kinetic action satisfies
`∑ k ∈ range N, W₂²(μ_{k+2}, μ_{k+1}) / τ ≤ 2 * (F(μ₁).toReal - F(μ_{N+1}).toReal)`.
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Discrete JKO action bound for free-energy iterates"
  (relation := adapted)]
theorem free_energy_jko_action_bound (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (μ₀ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞)
    (N : ℕ) :
    let F := extendedFreeEnergy V W (ref : Measure X) β
    let seq := freeEnergyJKOIterate o hV hW ref hβ0 hβtop hτ μ₀ σ hσ
    ∑ k ∈ Finset.range N,
      (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
        ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal / τ ≤
      2 * ((F ((seq 1).toProbabilityMeasure : Measure X)).toReal -
        (F ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal) := by
  intro F seq
  obtain ⟨_, hfin, hdiss, _, _⟩ :=
    free_energy_jko_dissipation_sum o hV hW ref hβ0 hβtop hτ μ₀ σ hσ
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := hdiss (N + 1)
    have hF1 : F ((seq (N + 1)).toProbabilityMeasure : Measure X) < ∞ := hfin N
    have hF2 : F ((seq (N + 2)).toProbabilityMeasure : Measure X) < ∞ := hfin (N + 1)
    have hcost_fin : wassersteinTwoCost ((seq (N + 2)).toProbabilityMeasure : Measure X)
        ((seq (N + 1)).toProbabilityMeasure : Measure X) < ∞ := by
      have hm := (lt_of_le_of_lt (le_add_of_nonneg_left zero_le |>.trans hstep) hF1)
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * τ)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact lt_top_iff_ne_top.mpr fun ht ↦ by
        rw [ht, ENNReal.mul_top hpos.ne'] at hm
        exact lt_irrefl ∞ hm
    have hreal : (F ((seq (N + 2)).toProbabilityMeasure : Measure X)).toReal +
        (1 / (2 * τ)) * (wassersteinTwoCost ((seq (N + 2)).toProbabilityMeasure : Measure X)
          ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal ≤
        (F ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal := by
      have := ENNReal.toReal_mono hF1.ne hstep
      rw [ENNReal.toReal_add hF2.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcost_fin.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      exact this
    have hstep_div : (wassersteinTwoCost ((seq (N + 2)).toProbabilityMeasure : Measure X)
        ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal / τ ≤
        2 * ((F ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal -
          (F ((seq (N + 2)).toProbabilityMeasure : Measure X)).toReal) := by
      have h1 : (1 / (2 * τ)) *
          (wassersteinTwoCost ((seq (N + 2)).toProbabilityMeasure : Measure X)
            ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal ≤
          (F ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal -
          (F ((seq (N + 2)).toProbabilityMeasure : Measure X)).toReal := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2)
      calc _ = 2 * ((1 / (2 * τ)) *
              (wassersteinTwoCost ((seq (N + 2)).toProbabilityMeasure : Measure X)
                ((seq (N + 1)).toProbabilityMeasure : Measure X)).toReal) := by
              field_simp [hτ.ne']
        _ ≤ _ := h2
    linarith

/-- **Uniform `1/2`-Hölder `W₂` equicontinuity estimate for `freeEnergyJKOIterate`**
(`[jordan1998]`). For any `m ≤ n`,
`dist (seq (n + 1)) (seq (m + 1)) ≤ √(2 * F(μ₁).toReal) * √((n - m) * τ)`.
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Discrete 1/2-Holder W2 equicontinuity of JKO iterates"
  (relation := adapted)]
theorem free_energy_jko_holder_w2_le (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (μ₀ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞)
    {m n : ℕ} (hmn : m ≤ n) :
    let F := extendedFreeEnergy V W (ref : Measure X) β
    let seq := freeEnergyJKOIterate o hV hW ref hβ0 hβtop hτ μ₀ σ hσ
    dist (seq (n + 1)) (seq (m + 1)) ≤
      Real.sqrt (2 * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal) *
        Real.sqrt (((n - m : ℕ) : ℝ) * τ) := by
  intro F seq
  have hsum_step : dist (seq (n + 1)) (seq (m + 1)) ≤
      ∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1)) := by
    induction hmn with
    | refl => simp
    | @step n' hmn' ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hmn', Finset.sum_insert (by simp)]
      calc dist (seq (n' + 2)) (seq (m + 1))
          ≤ dist (seq (n' + 2)) (seq (n' + 1)) + dist (seq (n' + 1)) (seq (m + 1)) :=
            dist_triangle _ _ _
        _ ≤ dist (seq (n' + 2)) (seq (n' + 1)) +
            ∑ k ∈ Finset.Ico m n', dist (seq (k + 2)) (seq (k + 1)) :=
            add_le_add le_rfl ih
  have hact := free_energy_jko_action_bound o hV hW ref hβ0 hβtop hτ μ₀ σ hσ n
  have hdist_sq : ∀ k : ℕ,
      dist (seq (k + 2)) (seq (k + 1)) ^ 2 =
      (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
        ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal := fun k ↦ by
    rw [dist_edist]
    change ((wassersteinTwoCost _ _ ^ (1 / 2 : ℝ)).toReal) ^ 2 = _
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hcs : (∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1))) ^ 2 ≤
      ((Finset.Ico m n).card : ℝ) *
        ∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m n) (fun _ ↦ (1 : ℝ))
      (fun k ↦ dist (seq (k + 2)) (seq (k + 1)))
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hsub_le : ∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 ≤
      2 * τ * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal := by
    have h1 : ∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        (fun _ _ _ ↦ sq_nonneg _)
    have h2 : ∑ k ∈ Finset.range n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 =
        τ * ∑ k ∈ Finset.range n,
          (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
            ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal / τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdist_sq k]; field_simp [hτ.ne']
    have h3 : (F ((seq (n + 1)).toProbabilityMeasure : Measure X)).toReal ≥ 0 :=
      ENNReal.toReal_nonneg
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ τ * (2 * ((F ((seq 1).toProbabilityMeasure : Measure X)).toReal -
            (F ((seq (n + 1)).toProbabilityMeasure : Measure X)).toReal)) :=
          mul_le_mul_of_nonneg_left hact hτ.le
      _ ≤ 2 * τ * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal := by nlinarith
  have hsq : dist (seq (n + 1)) (seq (m + 1)) ^ 2 ≤
      (2 * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal) * (((n - m : ℕ) : ℝ) * τ) := by
    calc dist (seq (n + 1)) (seq (m + 1)) ^ 2
        ≤ (∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1))) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hsum_step 2
      _ ≤ ((Finset.Ico m n).card : ℝ) *
          ∑ k ∈ Finset.Ico m n, dist (seq (k + 2)) (seq (k + 1)) ^ 2 := hcs
      _ ≤ ((n - m : ℕ) : ℝ) * (2 * τ * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal) := by
          rw [Nat.card_Ico]; exact mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
      _ = _ := by ring
  have hF1_nn : (0 : ℝ) ≤ 2 * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal := by
    positivity
  rw [← Real.sqrt_mul hF1_nn]
  exact Real.le_sqrt_of_sq_le hsq

end FreeEnergyJKOActionAndHolder

end OptimizationDynamics.JKOFokkerPlanckLimit
