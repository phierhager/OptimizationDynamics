/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.WithDensity
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OptimizationDynamics.DecisionProcess.General.OccupancyFlow

/-!
# General-state policy gradient theorem (`15.13`)

This module extends finite tabular discounted policy gradients to arbitrary measurable state spaces
`S`, arbitrary measurable action spaces `A`, and arbitrary real Banach parameter spaces `Θ`
(with no finite-state, finite-action, or continuity assumptions on the transition kernel or cost):

1. **Discounted Bellman resolvent on `BoundedMeasurable S`:** For any stationary Markov policy `κ`,
   the transition operator `P_κ : BoundedMeasurable S →L[ℝ] BoundedMeasurable S` has operator norm
   at most `1`, so `I - γ P_κ` is a unit in the Banach algebra of bounded linear operators. Its
   inverse satisfies exact occupation duality:
   `∫ (I - γ P_κ)⁻¹ g dμ = (1 - γ)⁻¹ ∫ g dν_S^κ`.
2. **Banach-space Fréchet density & score-function policy gradient (`[sutton1999]`):**
   For any dominated density family `π_θ(a | s) = p(θ, s, a) dλ(a)` that is uniformly `L¹(λ)`
   Fréchet differentiable at `θ₀` with derivative `Dp(s, a) : Θ →L[ℝ] ℝ`, differentiating the
   Bellman resolvent `v_θ = (I - γ P_θ)⁻¹ c_θ` yields the exact discounted policy-gradient
   identity `policy_gradient_general_density`, its score-function form
   `policy_gradient_general_score`, baseline/advantage invariance
   `policy_gradient_general_advantage_baseline`, and the Hilbert-space Bochner-integral
   representation `policy_gradient_general_bochner`.
3. **Average-cost Poisson differential policy gradient (`[marbach2001]`):**
   For a stationary Markov kernel with invariant probability measure `ρ₀` and invertible normalized
   Poisson operator `I - P_{κ₀} + 1 ⊗ ρ₀` on `BoundedMeasurable S`, solving the joint linear
   system `T(θ)(g(θ), h(θ)) = (0, c(θ))` simultaneously constructs the average cost `g(θ)`, the
   normalized relative-value (bias) function `h(θ)`, and their Fréchet derivatives at `θ₀`,
   proving `average_cost_policy_gradient_general` and `average_cost_policy_gradient_score`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Part 1: Discounted Bellman resolvent on `BoundedMeasurable S` -/

/-- The Markov transition operator `f ↦ (s ↦ ∫ f(s') ∂P_κ(s))` on `BoundedMeasurable S`. -/
noncomputable def policyTransitionCLM (κ : Kernel S A) [IsMarkovKernel κ] :
    BoundedMeasurable S →L[ℝ] BoundedMeasurable S :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun s ↦ ∫ s', f s' ∂M.policyTransition κ s
          measurable_toFun :=
            (f.stronglyMeasurable.comp_measurable
              (measurable_snd (α := S))).integral_kernel_prod_right'
                (κ := M.policyTransition κ) |>.measurable
          exists_bound := ⟨‖f‖, fun s ↦ f.abs_integral_le_norm (M.policyTransition κ s)⟩ }
      map_add' := fun f g ↦ by
        ext s
        exact integral_add (f.integrable _) (g.integrable _)
      map_smul' := fun c f ↦ by
        ext s
        exact integral_smul c (fun s' ↦ f s') }
    1 (fun f ↦ by
      rw [one_mul]
      exact (BoundedMeasurable.norm_le_iff (norm_nonneg f)).mpr
        (fun s ↦ f.abs_integral_le_norm (M.policyTransition κ s)))

@[simp]
theorem policyTransitionCLM_apply (κ : Kernel S A) [IsMarkovKernel κ]
    (f : BoundedMeasurable S) (s : S) :
    M.policyTransitionCLM κ f s = ∫ s', f s' ∂M.policyTransition κ s := rfl

theorem norm_policyTransitionCLM_le (κ : Kernel S A) [IsMarkovKernel κ] :
    ‖M.policyTransitionCLM κ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact (BoundedMeasurable.norm_le_iff (norm_nonneg f)).mpr
      (fun s ↦ f.abs_integral_le_norm (M.policyTransition κ s))

/-- Expected one-step cost of a stationary policy `κ` as a `BoundedMeasurable S`. -/
noncomputable def policyCostBM (κ : Kernel S A) [IsMarkovKernel κ] : BoundedMeasurable S where
  toFun s := ∫ a, M.cost s a ∂κ s
  measurable_toFun :=
    (M.measurable_cost.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  exists_bound := ⟨M.costBound, fun s ↦ by
    have hi : Integrable (fun a ↦ M.cost s a) (κ s) :=
      Integrable.of_bound (M.measurable_cost.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable M.costBound
        (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)
    calc |∫ a, M.cost s a ∂κ s|
        = ‖∫ a, M.cost s a ∂κ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖M.cost s a‖ ∂κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, M.costBound ∂κ s := integral_mono hi.norm (integrable_const _)
          (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)
      _ = M.costBound := by simp⟩

/-- The discounted Bellman resolvent operator `I - γ P_κ` on `BoundedMeasurable S`. -/
noncomputable def policyResolventArg (κ : Kernel S A) [IsMarkovKernel κ] :
    BoundedMeasurable S →L[ℝ] BoundedMeasurable S :=
  1 - (M.discount : ℝ) • M.policyTransitionCLM κ

/-- Strict discounting implies `I - γ P_κ` is invertible on `BoundedMeasurable S`. -/
theorem isUnit_policyResolventArg (κ : Kernel S A) [IsMarkovKernel κ] :
    IsUnit (M.policyResolventArg κ) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.discount_nonneg]
  exact (mul_le_mul_of_nonneg_left (M.norm_policyTransitionCLM_le κ)
    M.discount_nonneg).trans_lt (by simpa only [mul_one] using M.discount_lt_one_real)

theorem policyOperatorBM_eq_cost_add_transition (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) (s : S) :
    M.policyOperatorBM κ v s = M.policyCostBM κ s +
      (M.discount : ℝ) * M.policyTransitionCLM κ v s := by
  have hc_int : Integrable (fun a ↦ M.cost s a) (κ s) :=
    Integrable.of_bound (M.measurable_cost.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable M.costBound
      (Eventually.of_forall fun a ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)
  have ht_m : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have ht_int : Integrable (fun a ↦ ∫ s', v s' ∂M.transition (s, a)) (κ s) :=
    Integrable.of_bound (ht_m.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun a ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (s, a)))
  change ∫ a, (M.cost s a + (M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, a)) ∂κ s = _
  rw [integral_add hc_int (ht_int.const_mul _), integral_const_mul]
  congr 2
  rw [policyTransitionCLM_apply]
  let κs : Kernel A S :=
    { toFun := fun a ↦ M.transition (s, a)
      measurable' := M.transition.measurable.comp (measurable_const.prodMk measurable_id) }
  have : IsMarkovKernel κs :=
    ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (M.transition (s, a)))⟩
  have hcomp : M.policyTransition κ s = κs ∘ₘ κ s := by
    ext B hB
    rw [ControlledMarkovProcess.policyTransition_apply _ _ s hB,
      Measure.bind_apply hB κs.aemeasurable]
    rfl
  rw [hcomp]
  exact (integral_bind_kernel κs (κ s) (v.integrable _)).symm

/-- Solving `(I - γ P_κ) b = c_κ` recovers `M.policyValueBM κ`. -/
theorem policyResolvent_inv_cost_eq_policyValueBM (κ : Kernel S A) [IsMarkovKernel κ] :
    Ring.inverse (M.policyResolventArg κ) (M.policyCostBM κ) = M.policyValueBM κ := by
  let b := Ring.inverse (M.policyResolventArg κ) (M.policyCostBM κ)
  have hsolve : M.policyResolventArg κ b = M.policyCostBM κ := by
    change (M.policyResolventArg κ * Ring.inverse (M.policyResolventArg κ))
      (M.policyCostBM κ) = _
    rw [Ring.mul_inverse_cancel _ (M.isUnit_policyResolventArg κ), one_apply_eq_self]
  refine M.policyValueBM_unique κ ?_
  ext s
  rw [M.policyOperatorBM_eq_cost_add_transition κ b s]
  have hs := congrArg (fun u : BoundedMeasurable S ↦ u s) hsolve
  change b s - (M.discount : ℝ) * M.policyTransitionCLM κ b s = M.policyCostBM κ s at hs
  linarith

/-- **General resolvent-occupation duality:** for every `g : BoundedMeasurable S` and initial
probability law `μ`, `∫ (I - γ P_κ)⁻¹ g dμ = (1 - γ)⁻¹ ∫ g dν_S^κ`. -/
theorem integral_policyResolvent_inv_eq_occupation (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (g : BoundedMeasurable S) :
    ∫ s, Ring.inverse (M.policyResolventArg κ) g s ∂μ =
      (1 - (M.discount : ℝ))⁻¹ *
        ∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy κ) μ := by
  obtain ⟨C, _, hC⟩ := g.exists_nonneg_bound
  let N : GeneralMDP S A :=
    { M with
      cost := fun s _ ↦ g s
      measurable_cost := g.measurable.comp measurable_fst
      bounded_cost := ⟨C, fun s _ ↦ hC s⟩ }
  have hres : N.policyResolventArg κ = M.policyResolventArg κ := rfl
  have hcost : N.policyCostBM κ = g := by
    ext s; change ∫ _a, g s ∂κ s = g s; simp
  have hb : Ring.inverse (M.policyResolventArg κ) g = N.policyValueBM κ := by
    rw [← hres, ← hcost]
    exact N.policyResolvent_inv_cost_eq_policyValueBM κ
  rw [hb, ← N.discountedReturn_stationary_eq_integral_policyValueBM κ μ,
    N.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ) μ,
    N.occupationMeasure_stationary_disintegrate κ μ]
  have hstate : N.stateOccupationMeasure (stationaryPolicy κ) μ =
      M.stateOccupationMeasure (stationaryPolicy κ) μ := rfl
  rw [hstate]
  have hg_int : Integrable (fun p : S × A ↦ g p.1)
      (M.stateOccupationMeasure (stationaryPolicy κ) μ ⊗ₘ κ) :=
    Integrable.of_bound
      (g.measurable.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by
        change |g p.1| ≤ C; exact hC p.1)
  congr 1
  rw [Measure.integral_compProd hg_int]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ by simp)

/-! ### Part 2: Banach-space Fréchet density & score-function policy gradient (`15.13`) -/

/-- Uniformly `L¹(λ)` Fréchet-differentiable density parameterization of stationary Markov
kernels `π θ s = λ.withDensity (fun a ↦ ENNReal.ofReal (p θ s a))` at `θ₀` over an arbitrary
real normed space `Θ`. -/
structure DiffPolicyDensity {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ref : Measure A) [SigmaFinite ref] (θ₀ : Θ) where
  /-- Density `p(θ, s, a) ≥ 0` with respect to `ref`. -/
  p : Θ → S → A → ℝ
  /-- Measurability of `(s, a) ↦ p(θ, s, a)` for every parameter `θ`. -/
  measurable_p : ∀ θ, Measurable (fun q : S × A ↦ p θ q.1 q.2)
  /-- Nonnegativity of `p`. -/
  p_nonneg : ∀ θ s a, 0 ≤ p θ s a
  /-- Normalization `∫ a, p(θ, s, a) ∂ref = 1` for every `(θ, s)`. -/
  lintegral_p : ∀ θ s, ∫⁻ a, ENNReal.ofReal (p θ s a) ∂ref = 1
  /-- Fréchet derivative of the density at `θ₀`: `Dp s a : Θ →L[ℝ] ℝ`. -/
  Dp : S → A → (Θ →L[ℝ] ℝ)
  /-- Measurability of `(s, a) ↦ Dp s a h` for every direction `h : Θ`. -/
  measurable_Dp : ∀ h, Measurable (fun q : S × A ↦ Dp q.1 q.2 h)
  /-- Uniform `L¹(ref)` bound on `‖Dp s a‖`. -/
  dpBound : ℝ
  /-- Nonnegativity of `dpBound`. -/
  dpBound_nonneg : 0 ≤ dpBound
  /-- Uniform `L¹(ref)` integrability bound on `Dp` in every direction `h`. -/
  lintegral_Dp_le : ∀ s h, ∫⁻ a, ENNReal.ofReal |Dp s a h| ∂ref ≤
    ENNReal.ofReal (dpBound * ‖h‖)
  /-- Uniform `L¹(ref)` Fréchet remainder condition:
  `sup_s ∫ |p(θ, s, a) - p(θ₀, s, a) - Dp(s, a)(θ - θ₀)| dref(a) = o(‖θ - θ₀‖)`. -/
  l1_fderiv_remainder : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ s,
    ∫⁻ a, ENNReal.ofReal |p θ s a - p θ₀ s a - Dp s a (θ - θ₀)| ∂ref ≤
      ENNReal.ofReal (ε * ‖θ - θ₀‖)

namespace DiffPolicyDensity

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {ref : Measure A} [SigmaFinite ref] {θ₀ : Θ} (d : DiffPolicyDensity (S := S) ref θ₀)

/-- Proper measurable kernel construction via `Kernel.withDensity`. -/
noncomputable def toKernel (θ : Θ) : Kernel S A :=
  (Kernel.const S ref).withDensity (fun s a ↦ ENNReal.ofReal (d.p θ s a))

instance (θ : Θ) : IsMarkovKernel (d.toKernel θ) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [toKernel, Kernel.withDensity_apply _ (by
    exact ENNReal.measurable_ofReal.comp (d.measurable_p θ)),
    Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact d.lintegral_p θ s

omit [TopologicalSpace A] in
theorem integrable_Dp (s : S) (h : Θ) : Integrable (fun a ↦ d.Dp s a h) ref := by
  refine ⟨(d.measurable_Dp h |>.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    ?_⟩
  have hle : ∫⁻ a, ‖d.Dp s a h‖ₑ ∂ref ≤ ENNReal.ofReal (d.dpBound * ‖h‖) := by
    have heq : (fun a ↦ ‖d.Dp s a h‖ₑ) = fun a ↦ ENNReal.ofReal |d.Dp s a h| := by
      ext a; rw [← ofReal_norm, Real.norm_eq_abs]
    rw [heq]; exact d.lintegral_Dp_le s h
  exact hle.trans_lt ENNReal.ofReal_lt_top

omit [TopologicalSpace A] in
theorem integral_abs_Dp_le (s : S) (h : Θ) :
    ∫ a, |d.Dp s a h| ∂ref ≤ d.dpBound * ‖h‖ := by
  have hi := (d.integrable_Dp s h).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hi.aestronglyMeasurable]
  have hle := d.lintegral_Dp_le s h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg d.dpBound_nonneg (norm_nonneg h)))

omit [TopologicalSpace A] in
theorem integrable_p (θ : Θ) (s : S) : Integrable (fun a ↦ d.p θ s a) ref := by
  refine ⟨((d.measurable_p θ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    ?_⟩
  have hle : ∫⁻ a, ‖d.p θ s a‖ₑ ∂ref = 1 := by
    have heq : (fun a ↦ ‖d.p θ s a‖ₑ) = fun a ↦ ENNReal.ofReal (d.p θ s a) := by
      ext a; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (d.p_nonneg θ s a)]
    rw [heq]; exact d.lintegral_p θ s
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (d.p_nonneg θ s)), d.lintegral_p θ s]
  exact ENNReal.one_lt_top

omit [TopologicalSpace A] in
theorem integral_p_eq_one (θ : Θ) (s : S) : ∫ a, d.p θ s a ∂ref = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (d.p_nonneg θ s))
    ((d.measurable_p θ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    d.lintegral_p θ s, ENNReal.toReal_one]

omit [TopologicalSpace A] in
/-- The density derivative integrates to `0` at every state `s` and direction `h`. -/
theorem integral_Dp_eq_zero (s : S) (h : Θ) : ∫ a, d.Dp s a h ∂ref = 0 := by
  have hfd : HasFDerivAt (fun θ : Θ ↦ ∫ a, d.p θ s a ∂ref)
      (LinearMap.mkContinuous
        { toFun := fun u ↦ ∫ a, d.Dp s a u ∂ref
          map_add' := fun u v ↦ by
            simpa only [map_add] using integral_add (d.integrable_Dp s u) (d.integrable_Dp s v)
          map_smul' := fun c u ↦ by
            change ∫ a, d.Dp s a (c • u) ∂ref = c * ∫ a, d.Dp s a u ∂ref
            have hsm : (fun a ↦ d.Dp s a (c • u)) = fun a ↦ c * d.Dp s a u := by
              ext a; simp [map_smul]
            rw [hsm, integral_const_mul] }
        d.dpBound (fun u ↦ by
          calc |∫ a, d.Dp s a u ∂ref|
              = ‖∫ a, d.Dp s a u ∂ref‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ a, ‖d.Dp s a u‖ ∂ref := norm_integral_le_integral_norm _
            _ = ∫ a, |d.Dp s a u| ∂ref := by simp only [Real.norm_eq_abs]
            _ ≤ d.dpBound * ‖u‖ := d.integral_abs_Dp_le s u)) θ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hrem := d.l1_fderiv_remainder ε hε
    rw [Metric.eventually_nhds_iff] at hrem ⊢
    obtain ⟨δ, hδ, hball⟩ := hrem
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have hθ := hball (y := θ₀ + u)
      (by simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hu) s
    simp only [add_sub_cancel_left] at hθ
    have hsub_int : Integrable (fun a ↦ d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u) ref :=
      ((d.integrable_p (θ₀ + u) s).sub (d.integrable_p θ₀ s)).sub (d.integrable_Dp s u)
    change |(∫ a, d.p (θ₀ + u) s a ∂ref) - (∫ a, d.p θ₀ s a ∂ref) - ∫ a, d.Dp s a u ∂ref| ≤
      ε * ‖u‖
    rw [← integral_sub (d.integrable_p (θ₀ + u) s) (d.integrable_p θ₀ s)]
    rw [show (∫ a, (d.p (θ₀ + u) s a - d.p θ₀ s a) ∂ref) =
        ∫ a, ((fun a ↦ d.p (θ₀ + u) s a) - fun a ↦ d.p θ₀ s a) a ∂ref from rfl]
    rw [← integral_sub ((d.integrable_p (θ₀ + u) s).sub (d.integrable_p θ₀ s))
      (d.integrable_Dp s u)]
    calc |∫ a, (d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u) ∂ref|
        = ‖∫ a, (d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u) ∂ref‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u‖ ∂ref :=
          norm_integral_le_integral_norm _
      _ = ∫ a, |d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u| ∂ref := by
          simp only [Real.norm_eq_abs]
      _ = (∫⁻ a, ENNReal.ofReal |d.p (θ₀ + u) s a - d.p θ₀ s a - d.Dp s a u| ∂ref).toReal :=
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
            hsub_int.abs.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal (ε * ‖u‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ
      _ = ε * ‖u‖ := ENNReal.toReal_ofReal (mul_nonneg hε.le (norm_nonneg u))
  have hconst : HasFDerivAt (fun θ : Θ ↦ ∫ a, d.p θ s a ∂ref) (0 : Θ →L[ℝ] ℝ) θ₀ := by
    have : (fun θ : Θ ↦ ∫ a, d.p θ s a ∂ref) = fun _ ↦ (1 : ℝ) := funext fun θ ↦
      d.integral_p_eq_one θ s
    rw [this]; exact hasFDerivAt_const (1 : ℝ) θ₀
  exact congrArg (fun L : Θ →L[ℝ] ℝ ↦ L h) (hfd.unique hconst)

omit [TopologicalSpace A] in
theorem integral_toKernel (θ : Θ) (s : S) (f : A → ℝ) :
    ∫ a, f a ∂d.toKernel θ s = ∫ a, f a * d.p θ s a ∂ref := by
  have hmp : Measurable (Function.uncurry fun s a ↦ ENNReal.ofReal (d.p θ s a)) :=
    ENNReal.measurable_ofReal.comp (d.measurable_p θ)
  have hmps : Measurable (fun a ↦ ENNReal.ofReal (d.p θ s a)) :=
    ENNReal.measurable_ofReal.comp ((d.measurable_p θ).comp (measurable_const.prodMk measurable_id))
  rw [toKernel, Kernel.withDensity_apply _ hmp, Kernel.const_apply]
  rw [integral_withDensity_eq_integral_toReal_smul hmps
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (d.p_nonneg θ s a), smul_eq_mul, mul_comm]

omit [TopologicalSpace A] in
theorem integral_mul_abs_le (s : S) (h : Θ) {f : A → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ a, |f a| ≤ C) :
    |∫ a, f a * d.Dp s a h ∂ref| ≤ C * d.dpBound * ‖h‖ := by
  have hi : Integrable (fun a ↦ f a * d.Dp s a h) ref :=
    ((d.integrable_Dp s h).norm.const_mul C).mono'
      (hf.mul ((d.measurable_Dp h).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd a) (abs_nonneg _))
  calc |∫ a, f a * d.Dp s a h ∂ref|
      = ‖∫ a, f a * d.Dp s a h ∂ref‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖f a * d.Dp s a h‖ ∂ref := norm_integral_le_integral_norm _
    _ ≤ ∫ a, C * |d.Dp s a h| ∂ref := integral_mono hi.norm
        ((d.integrable_Dp s h).abs.const_mul C) (fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hbd a) (abs_nonneg _))
    _ = C * ∫ a, |d.Dp s a h| ∂ref := integral_const_mul _ _
    _ ≤ C * (d.dpBound * ‖h‖) := mul_le_mul_of_nonneg_left (d.integral_abs_Dp_le s h) hC
    _ = C * d.dpBound * ‖h‖ := by ring

omit [TopologicalSpace A] in
theorem integral_mul_rem_le (θ : Θ) (s : S) {f : A → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ a, |f a| ≤ C)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrem : ∫⁻ a, ENNReal.ofReal |d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)| ∂ref ≤
      ENNReal.ofReal (ε * ‖θ - θ₀‖)) :
    |(∫ a, f a * d.p θ s a ∂ref) - (∫ a, f a * d.p θ₀ s a ∂ref) -
      ∫ a, f a * d.Dp s a (θ - θ₀) ∂ref| ≤ C * ε * ‖θ - θ₀‖ := by
  have hip (θ' : Θ) : Integrable (fun a ↦ f a * d.p θ' s a) ref :=
    ((d.integrable_p θ' s).const_mul C).mono'
      (hf.mul ((d.measurable_p θ').comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.p_nonneg θ' s a)]
        exact mul_le_mul_of_nonneg_right (hbd a) (d.p_nonneg θ' s a))
  have hid : Integrable (fun a ↦ f a * d.Dp s a (θ - θ₀)) ref :=
    ((d.integrable_Dp s (θ - θ₀)).abs.const_mul C).mono'
      (hf.mul ((d.measurable_Dp (θ - θ₀)).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd a) (abs_nonneg _))
  have hdiff_int : Integrable
      (fun a ↦ d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)) ref :=
    ((d.integrable_p θ s).sub (d.integrable_p θ₀ s)).sub (d.integrable_Dp s (θ - θ₀))
  have hsub1 := (hip θ).sub (hip θ₀)
  rw [← integral_sub (hip θ) (hip θ₀)]
  rw [show (∫ a, (f a * d.p θ s a - f a * d.p θ₀ s a) ∂ref) =
      ∫ a, ((fun a ↦ f a * d.p θ s a) - fun a ↦ f a * d.p θ₀ s a) a ∂ref from rfl]
  rw [← integral_sub hsub1 hid]
  have hfac (a : A) :
      ((fun a ↦ f a * d.p θ s a) - fun a ↦ f a * d.p θ₀ s a) a - f a * d.Dp s a (θ - θ₀) =
        f a * (d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)) := by
    change f a * d.p θ s a - f a * d.p θ₀ s a - f a * d.Dp s a (θ - θ₀) = _
    ring
  rw [show (fun a ↦ ((fun a ↦ f a * d.p θ s a) - fun a ↦ f a * d.p θ₀ s a) a -
      f a * d.Dp s a (θ - θ₀)) =
      fun a ↦ f a * (d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)) from funext hfac]
  calc |∫ a, f a * (d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)) ∂ref|
      = ‖∫ a, f a * (d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)) ∂ref‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖f a * (d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀))‖ ∂ref :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ a, C * |d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)| ∂ref :=
          integral_mono (((hip θ).sub (hip θ₀)).sub hid |>.congr
            (Eventually.of_forall (fun a ↦ hfac a)) |>.norm)
            (hdiff_int.abs.const_mul C) (fun a ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hbd a) (abs_nonneg _))
    _ = C * ∫ a, |d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)| ∂ref :=
          integral_const_mul _ _
    _ = C * (∫⁻ a, ENNReal.ofReal |d.p θ s a - d.p θ₀ s a - d.Dp s a (θ - θ₀)| ∂ref).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
            hdiff_int.abs.aestronglyMeasurable]
    _ ≤ C * (ENNReal.ofReal (ε * ‖θ - θ₀‖)).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem) hC
    _ = C * ε * ‖θ - θ₀‖ := by
          rw [ENNReal.toReal_ofReal (mul_nonneg hε (norm_nonneg _))]; ring

omit [TopologicalSpace A] in
/-- Measurability of `s ↦ ∫ f(s, a) * Dp(s, a)(h) dref(a)` for jointly measurable `f`. -/
theorem measurable_integral_Dp_mul (h : Θ) {f : S × A → ℝ} (hf : Measurable f) :
    Measurable (fun s : S ↦ ∫ a, f (s, a) * d.Dp s a h ∂ref) :=
  ((hf.mul (d.measurable_Dp h)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.const S ref)).measurable

/-- Derivative of the expected stage cost map `θ ↦ M.policyCostBM (d.toKernel θ)`. -/
noncomputable def costDerivCLM : Θ →L[ℝ] BoundedMeasurable S :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        { toFun := fun s ↦ ∫ a, M.cost s a * d.Dp s a h ∂ref
          measurable_toFun := measurable_integral_Dp_mul d h M.measurable_cost
          exists_bound := ⟨M.costBound * d.dpBound * ‖h‖, fun s ↦
            d.integral_mul_abs_le s h (M.measurable_cost.comp
              (measurable_const.prodMk measurable_id)) M.costBound_nonneg
              (fun a ↦ M.abs_cost_le_costBound s a)⟩ }
      map_add' := fun h₁ h₂ ↦ by
        ext s
        have hi (h : Θ) : Integrable (fun a ↦ M.cost s a * d.Dp s a h) ref :=
          ((d.integrable_Dp s h).abs.const_mul M.costBound).mono'
            (((M.measurable_cost.comp (measurable_const.prodMk measurable_id)).mul
              ((d.measurable_Dp h).comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (Eventually.of_forall fun a ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (M.abs_cost_le_costBound s a) (abs_nonneg _))
        change ∫ a, M.cost s a * d.Dp s a (h₁ + h₂) ∂ref =
          (∫ a, M.cost s a * d.Dp s a h₁ ∂ref) + (∫ a, M.cost s a * d.Dp s a h₂ ∂ref)
        simp_rw [map_add, mul_add]
        exact integral_add (hi h₁) (hi h₂)
      map_smul' := fun c h ↦ by
        ext s
        change ∫ a, M.cost s a * d.Dp s a (c • h) ∂ref = c * ∫ a, M.cost s a * d.Dp s a h ∂ref
        have : (fun a ↦ M.cost s a * d.Dp s a (c • h)) =
            fun a ↦ c * (M.cost s a * d.Dp s a h) := by
          ext a; simp only [map_smul, smul_eq_mul]; ring
        rw [this, integral_const_mul] }
    (M.costBound * d.dpBound) (fun h ↦
      (BoundedMeasurable.norm_le_iff
        (mul_nonneg (mul_nonneg M.costBound_nonneg d.dpBound_nonneg) (norm_nonneg h))).mpr
        (fun s ↦ d.integral_mul_abs_le s h
          (M.measurable_cost.comp (measurable_const.prodMk measurable_id))
          M.costBound_nonneg (fun a ↦ M.abs_cost_le_costBound s a)))

/-- Derivative of the transition operator `θ ↦ M.policyTransitionCLM (d.toKernel θ)`. -/
noncomputable def transitionDerivCLM :
    Θ →L[ℝ] (BoundedMeasurable S →L[ℝ] BoundedMeasurable S) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        LinearMap.mkContinuous
          { toFun := fun v ↦
              { toFun := fun s ↦ ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h ∂ref
                measurable_toFun := measurable_integral_Dp_mul d h
                  ((v.stronglyMeasurable.comp_measurable
                    (measurable_snd (α := S × A))).integral_kernel_prod_right'
                      (κ := M.transition)).measurable
                exists_bound := ⟨‖v‖ * d.dpBound * ‖h‖, fun s ↦
                  d.integral_mul_abs_le s h
                    (((v.stronglyMeasurable.comp_measurable
                      (measurable_snd (α := S × A))).integral_kernel_prod_right'
                        (κ := M.transition)).measurable.comp
                          (measurable_const.prodMk measurable_id))
                    (norm_nonneg v) (fun a ↦ v.abs_integral_le_norm (M.transition (s, a)))⟩ }
            map_add' := fun v₁ v₂ ↦ by
              ext s
              have hi (v : BoundedMeasurable S) :
                  Integrable (fun a ↦ (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h) ref :=
                ((d.integrable_Dp s h).abs.const_mul ‖v‖).mono'
                  (((((v.stronglyMeasurable.comp_measurable
                    (measurable_snd (α := S × A))).integral_kernel_prod_right'
                      (κ := M.transition)).measurable.comp
                        (measurable_const.prodMk measurable_id)).mul
                    ((d.measurable_Dp h).comp
                      (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
                  (Eventually.of_forall fun a ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right
                      (v.abs_integral_le_norm (M.transition (s, a))) (abs_nonneg _))
              have hadd (a : A) :
                  (∫ s', (v₁ + v₂) s' ∂M.transition (s, a)) * d.Dp s a h =
                    (∫ s', v₁ s' ∂M.transition (s, a)) * d.Dp s a h +
                    (∫ s', v₂ s' ∂M.transition (s, a)) * d.Dp s a h := by
                rw [show (fun s' ↦ (v₁ + v₂) s') = fun s' ↦ v₁ s' + v₂ s' from rfl,
                  integral_add (v₁.integrable _) (v₂.integrable _), add_mul]
              change ∫ a, (∫ s', (v₁ + v₂) s' ∂M.transition (s, a)) * d.Dp s a h ∂ref = _
              simp_rw [hadd]
              exact integral_add (hi v₁) (hi v₂)
            map_smul' := fun c v ↦ by
              ext s
              have hsm (a : A) :
                  (∫ s', (c • v) s' ∂M.transition (s, a)) * d.Dp s a h =
                    c * ((∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h) := by
                rw [show (fun s' ↦ (c • v) s') = fun s' ↦ c * v s' from rfl,
                  integral_const_mul, mul_assoc]
              change ∫ a, (∫ s', (c • v) s' ∂M.transition (s, a)) * d.Dp s a h ∂ref = _
              simp_rw [hsm]
              exact integral_const_mul _ _ }
          (d.dpBound * ‖h‖) (fun v ↦
            (BoundedMeasurable.norm_le_iff
              (mul_nonneg (mul_nonneg d.dpBound_nonneg (norm_nonneg h)) (norm_nonneg v))).mpr
              (fun s ↦ by
                have hb := d.integral_mul_abs_le s h
                  (((v.stronglyMeasurable.comp_measurable
                    (measurable_snd (α := S × A))).integral_kernel_prod_right'
                      (κ := M.transition)).measurable.comp
                        (measurable_const.prodMk measurable_id))
                  (norm_nonneg v) (fun a ↦ v.abs_integral_le_norm (M.transition (s, a)))
                exact hb.trans_eq (by ring)))
      map_add' := fun h₁ h₂ ↦ by
        ext v s
        have hi (h : Θ) :
            Integrable (fun a ↦ (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h) ref :=
          ((d.integrable_Dp s h).abs.const_mul ‖v‖).mono'
            (((((v.stronglyMeasurable.comp_measurable
              (measurable_snd (α := S × A))).integral_kernel_prod_right'
                (κ := M.transition)).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
              ((d.measurable_Dp h).comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (Eventually.of_forall fun a ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (v.abs_integral_le_norm (M.transition (s, a))) (abs_nonneg _))
        change ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a (h₁ + h₂) ∂ref =
          (∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h₁ ∂ref) +
          (∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h₂ ∂ref)
        simp_rw [map_add, mul_add]
        exact integral_add (hi h₁) (hi h₂)
      map_smul' := fun c h ↦ by
        ext v s
        change ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a (c • h) ∂ref =
          c * ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h ∂ref
        have : (fun a ↦ (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a (c • h)) =
            fun a ↦ c * ((∫ s', v s' ∂M.transition (s, a)) * d.Dp s a h) := by
          ext a; simp only [map_smul, smul_eq_mul]; ring
        rw [this, integral_const_mul] }
    d.dpBound (fun h ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg d.dpBound_nonneg (norm_nonneg h)) (fun v ↦
        (BoundedMeasurable.norm_le_iff
          (mul_nonneg (mul_nonneg d.dpBound_nonneg (norm_nonneg h)) (norm_nonneg v))).mpr
          (fun s ↦ by
            have hb := d.integral_mul_abs_le s h
              (((v.stronglyMeasurable.comp_measurable
                (measurable_snd (α := S × A))).integral_kernel_prod_right'
                  (κ := M.transition)).measurable.comp
                    (measurable_const.prodMk measurable_id))
              (norm_nonneg v) (fun a ↦ v.abs_integral_le_norm (M.transition (s, a)))
            exact hb.trans_eq (by ring))))

theorem hasFDerivAt_policyCostBM :
    HasFDerivAt (fun θ ↦ M.policyCostBM (d.toKernel θ)) (costDerivCLM M d) θ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hC : M.costBound = 0
  · refine Eventually.of_forall fun u ↦ ?_
    have hz : M.cost = fun _ _ ↦ 0 := by
      ext s a
      exact abs_nonpos_iff.mp (hC ▸ M.abs_cost_le_costBound s a)
    have : ‖M.policyCostBM (d.toKernel (θ₀ + u)) - M.policyCostBM (d.toKernel θ₀) -
        costDerivCLM M d u‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      exact (BoundedMeasurable.norm_le_iff le_rfl).mpr fun s ↦ by
        simp [policyCostBM, costDerivCLM, hz]
    rw [this]; exact mul_nonneg hε.le (norm_nonneg u)
  · have hCpos : 0 < M.costBound := lt_of_le_of_ne M.costBound_nonneg (Ne.symm hC)
    have hrem := d.l1_fderiv_remainder (ε / M.costBound) (div_pos hε hCpos)
    rw [Metric.eventually_nhds_iff] at hrem ⊢
    obtain ⟨δ, hδ, hball⟩ := hrem
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have hθ := hball (y := θ₀ + u)
      (by simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hu)
    refine (BoundedMeasurable.norm_le_iff (mul_nonneg hε.le (norm_nonneg u))).mpr fun s ↦ ?_
    have hbd := d.integral_mul_rem_le (θ₀ + u) s
      (M.measurable_cost.comp (measurable_const.prodMk measurable_id))
      M.costBound_nonneg (fun a ↦ M.abs_cost_le_costBound s a)
      (div_pos hε hCpos).le (by simpa only [add_sub_cancel_left] using hθ s)
    simp only [add_sub_cancel_left] at hbd
    have heq (θ : Θ) : M.policyCostBM (d.toKernel θ) s = ∫ a, M.cost s a * d.p θ s a ∂ref :=
      d.integral_toKernel θ s (M.cost s)
    change |(M.policyCostBM (d.toKernel (θ₀ + u)) s - M.policyCostBM (d.toKernel θ₀) s) -
        ∫ a, M.cost s a * d.Dp s a u ∂ref| ≤ ε * ‖u‖
    rw [heq (θ₀ + u), heq θ₀]
    exact hbd.trans_eq (by field_simp [hCpos.ne'])

theorem hasFDerivAt_policyTransitionCLM :
    HasFDerivAt (fun θ ↦ M.policyTransitionCLM (d.toKernel θ)) (transitionDerivCLM M d) θ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hrem := d.l1_fderiv_remainder ε hε
  rw [Metric.eventually_nhds_iff] at hrem ⊢
  obtain ⟨δ, hδ, hball⟩ := hrem
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hθ := hball (y := θ₀ + u)
    (by simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hu)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg u)) fun v ↦ ?_
  refine (BoundedMeasurable.norm_le_iff
    (mul_nonneg (mul_nonneg hε.le (norm_nonneg u)) (norm_nonneg v))).mpr fun s ↦ ?_
  have hf_m : Measurable (fun a : A ↦ ∫ s', v s' ∂M.transition (s, a)) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
  have hbd := d.integral_mul_rem_le (θ₀ + u) s hf_m (norm_nonneg v)
    (fun a ↦ v.abs_integral_le_norm (M.transition (s, a)))
    hε.le (by simpa only [add_sub_cancel_left] using hθ s)
  simp only [add_sub_cancel_left] at hbd
  have heq (θ : Θ) :
      M.policyTransitionCLM (d.toKernel θ) v s =
        ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.p θ s a ∂ref := by
    let κs : Kernel A S :=
      { toFun := fun a ↦ M.transition (s, a)
        measurable' := M.transition.measurable.comp (measurable_const.prodMk measurable_id) }
    have : IsMarkovKernel κs :=
      ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (M.transition (s, a)))⟩
    have hcomp : M.policyTransition (d.toKernel θ) s = κs ∘ₘ d.toKernel θ s := by
      ext B hB
      rw [ControlledMarkovProcess.policyTransition_apply _ _ s hB,
        Measure.bind_apply hB κs.aemeasurable]
      rfl
    rw [policyTransitionCLM_apply, hcomp, integral_bind_kernel κs (d.toKernel θ s) (v.integrable _)]
    exact d.integral_toKernel θ s (fun a ↦ ∫ s', v s' ∂M.transition (s, a))
  change |(M.policyTransitionCLM (d.toKernel (θ₀ + u)) v s -
      M.policyTransitionCLM (d.toKernel θ₀) v s) -
      ∫ a, (∫ s', v s' ∂M.transition (s, a)) * d.Dp s a u ∂ref| ≤ ε * ‖u‖ * ‖v‖
  rw [heq (θ₀ + u), heq θ₀]
  exact hbd.trans_eq (by ring)

/-- Derivative of the discounted value function `θ ↦ M.policyValueBM (d.toKernel θ)` at `θ₀`. -/
noncomputable def valueDerivCLM : Θ →L[ℝ] BoundedMeasurable S :=
  Ring.inverse (M.policyResolventArg (d.toKernel θ₀)) ∘L
    (costDerivCLM M d + (M.discount : ℝ) •
      ((transitionDerivCLM M d).flip (M.policyValueBM (d.toKernel θ₀))))

/-- **Banach-space Fréchet differentiability of the discounted value function** via Banach-algebra
resolvent differentiation. -/
theorem hasFDerivAt_policyValueBM :
    HasFDerivAt (fun θ ↦ M.policyValueBM (d.toKernel θ)) (valueDerivCLM M d) θ₀ := by
  let κ₀ := d.toKernel θ₀
  obtain ⟨u, hu⟩ := M.isUnit_policyResolventArg κ₀
  have hA : HasFDerivAt (fun θ ↦ M.policyResolventArg (d.toKernel θ))
      (-((M.discount : ℝ) • transitionDerivCLM M d)) θ₀ :=
    ((d.hasFDerivAt_policyTransitionCLM M).const_smul (M.discount : ℝ)).const_sub 1
  have hI : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (BoundedMeasurable S →L[ℝ] BoundedMeasurable S)
        (↑u⁻¹) (↑u⁻¹)) (M.policyResolventArg κ₀) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hv := (hI.comp θ₀ hA).clm_apply (d.hasFDerivAt_policyCostBM M)
  have heq : (fun θ ↦ M.policyValueBM (d.toKernel θ)) =
      fun θ ↦ Ring.inverse (M.policyResolventArg (d.toKernel θ)) (M.policyCostBM (d.toKernel θ)) :=
    funext fun θ ↦ (M.policyResolvent_inv_cost_eq_policyValueBM (d.toKernel θ)).symm
  rw [heq]
  apply hv.congr_fderiv
  have hri : Ring.inverse (M.policyResolventArg κ₀) =
      (↑u⁻¹ : BoundedMeasurable S →L[ℝ] BoundedMeasurable S) := by
    rw [← hu, Ring.inverse_unit]
  have hval : (↑u⁻¹ : BoundedMeasurable S →L[ℝ] BoundedMeasurable S) (M.policyCostBM κ₀) =
      M.policyValueBM κ₀ := by
    rw [← hri]
    exact M.policyResolvent_inv_cost_eq_policyValueBM κ₀
  ext h s
  simp [valueDerivCLM, κ₀, hri, hval, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]

/-- **General-state discounted policy-gradient theorem (density form, `[sutton1999]`).**
On arbitrary measurable spaces `S, A` and any real normed parameter space `Θ`, for every initial
probability law `μ`, the return `θ ↦ V^{π_θ}(μ)` is Fréchet differentiable at `θ₀` with derivative
`h ↦ (1 - γ)⁻¹ ∫_S (∫_A Q^{κ₀}(s, a) Dp(s, a)(h) dref(a)) dν_S^{κ₀}(s)`. This differs from
[sutton1999] by proving Fréchet differentiability in Banach operator norm over arbitrary measurable
state/action spaces using a dominated density derivative rather than finite-state sums. -/
@[main_result, cite sutton1999 "Theorem 1, policy gradient theorem" (relation := adapted)]
theorem policy_gradient_general_density (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ G : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ M.discountedReturn (stationaryPolicy (d.toKernel θ)) μ) G θ₀ ∧
      ∀ h : Θ, G h = (1 - (M.discount : ℝ))⁻¹ *
        ∫ s, (∫ a, M.actionValue (M.policyValueBM (d.toKernel θ₀)) s a * d.Dp s a h ∂ref)
          ∂M.stateOccupationMeasure (stationaryPolicy (d.toKernel θ₀)) μ := by
  let κ₀ := d.toKernel θ₀
  let v₀ := M.policyValueBM κ₀
  let intBM : BoundedMeasurable S →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ s, f s ∂μ
        map_add' := fun f g ↦ integral_add (f.integrable _) (g.integrable _)
        map_smul' := fun c f ↦ integral_smul c (fun s ↦ f s) }
      1 (fun f ↦ by
        change |∫ s, f s ∂μ| ≤ 1 * ‖f‖
        rw [one_mul]; exact f.abs_integral_le_norm μ)
  refine ⟨intBM ∘L valueDerivCLM M d, ?_, fun h ↦ ?_⟩
  · have hcomp := intBM.hasFDerivAt.comp θ₀ (d.hasFDerivAt_policyValueBM M)
    have heq : (fun θ ↦ M.discountedReturn (stationaryPolicy (d.toKernel θ)) μ) =
        fun θ ↦ intBM (M.policyValueBM (d.toKernel θ)) :=
      funext fun θ ↦ M.discountedReturn_stationary_eq_integral_policyValueBM (d.toKernel θ) μ
    rw [heq]; exact hcomp
  · change ∫ s, Ring.inverse (M.policyResolventArg κ₀)
        (costDerivCLM M d h + (M.discount : ℝ) • transitionDerivCLM M d h v₀) s ∂μ = _
    rw [M.integral_policyResolvent_inv_eq_occupation κ₀ μ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hc_int : Integrable (fun a ↦ M.cost s a * d.Dp s a h) ref :=
      ((d.integrable_Dp s h).abs.const_mul M.costBound).mono'
        (((M.measurable_cost.comp (measurable_const.prodMk measurable_id)).mul
          ((d.measurable_Dp h).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (M.abs_cost_le_costBound s a) (abs_nonneg _))
    have ht_m : Measurable (fun a : A ↦ ∫ s', v₀ s' ∂M.transition (s, a)) :=
      ((v₀.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
    have ht_int : Integrable (fun a ↦ (∫ s', v₀ s' ∂M.transition (s, a)) * d.Dp s a h) ref :=
      ((d.integrable_Dp s h).abs.const_mul ‖v₀‖).mono'
        (ht_m.mul ((d.measurable_Dp h).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (v₀.abs_integral_le_norm (M.transition (s, a))) (abs_nonneg _))
    change (∫ a, M.cost s a * d.Dp s a h ∂ref) +
        (M.discount : ℝ) * (∫ a, (∫ s', v₀ s' ∂M.transition (s, a)) * d.Dp s a h ∂ref) =
      ∫ a, (M.cost s a + (M.discount : ℝ) * ∫ s', v₀ s' ∂M.transition (s, a)) * d.Dp s a h ∂ref
    rw [← integral_const_mul, ← integral_add hc_int (ht_int.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ by ring)

/-- **General-state score-function policy-gradient theorem (`[sutton1999]`).**
When `Dp(s, a)(h) = p(θ₀, s, a) * score(s, a)(h)` (i.e., `score = ∇_θ log π_{θ₀}(a | s)`), the
Fréchet derivative is the discounted-occupation expectation of `Q^{κ₀}(s, a) * score(s, a)(h)`.
This differs from [sutton1999] by covering arbitrary measurable state/action spaces and Banach
parameter spaces via dominated densities. -/
@[main_result, cite sutton1999 "Theorem 1, score-function policy gradient" (relation := adapted)]
theorem policy_gradient_general_score (μ : Measure S) [IsProbabilityMeasure μ]
    (score : S → A → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h) :
    ∃ G : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ M.discountedReturn (stationaryPolicy (d.toKernel θ)) μ) G θ₀ ∧
      ∀ h : Θ, G h = (1 - (M.discount : ℝ))⁻¹ *
        ∫ q, M.actionValue (M.policyValueBM (d.toKernel θ₀)) q.1 q.2 * score q.1 q.2 h
          ∂M.occupationMeasure (stationaryPolicy (d.toKernel θ₀)) μ := by
  obtain ⟨G, hfd, hG⟩ := d.policy_gradient_general_density M μ
  refine ⟨G, hfd, fun h ↦ ?_⟩
  rw [hG h, M.occupationMeasure_stationary_disintegrate (d.toKernel θ₀) μ]
  obtain ⟨B, hB⟩ := hscore_bd h
  set v₀ := M.policyValueBM (d.toKernel θ₀)
  have hQ_m : Measurable (fun q : S × A ↦ M.actionValue v₀ q.1 q.2) :=
    M.measurable_cost.add (((v₀.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.const_mul _)
  have hint_cp : Integrable (fun q : S × A ↦ M.actionValue v₀ q.1 q.2 * score q.1 q.2 h)
      (M.stateOccupationMeasure (stationaryPolicy (d.toKernel θ₀)) μ ⊗ₘ d.toKernel θ₀) :=
    Integrable.of_bound (hQ_m.mul (hscore_m h)).aestronglyMeasurable
      ((M.costBound + (M.discount : ℝ) * ‖v₀‖) * max B 0)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (M.abs_actionValue_le v₀ q.1 q.2)
          ((hB q.1 q.2).trans (le_max_left _ _)) (abs_nonneg _)
          (add_nonneg M.costBound_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))))
  rw [Measure.integral_compProd hint_cp]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hsub := d.integral_toKernel θ₀ s (fun a ↦ M.actionValue v₀ s a * score s a h)
  rw [hsub]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [hDp_eq s a h]; ring

/-- **Baseline invariance & advantage policy-gradient theorem (`[sutton1999]`).**
Subtracting any bounded measurable state-dependent baseline `b : S → ℝ` (in particular
`b = v^{κ₀}`, yielding the policy advantage `A^{κ₀}`) leaves the score-function gradient
unchanged. This differs from [sutton1999] by proving invariance on arbitrary measurable state
and action spaces. -/
@[main_result, cite sutton1999 "Theorem 1, baseline invariance" (relation := adapted)]
theorem policy_gradient_general_advantage_baseline (μ : Measure S) [IsProbabilityMeasure μ]
    (score : S → A → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h)
    (b : BoundedMeasurable S) :
    ∃ G : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ M.discountedReturn (stationaryPolicy (d.toKernel θ)) μ) G θ₀ ∧
      ∀ h : Θ, G h = (1 - (M.discount : ℝ))⁻¹ *
        ∫ q, (M.actionValue (M.policyValueBM (d.toKernel θ₀)) q.1 q.2 - b q.1) *
          score q.1 q.2 h
          ∂M.occupationMeasure (stationaryPolicy (d.toKernel θ₀)) μ := by
  obtain ⟨G, hfd, hG⟩ := d.policy_gradient_general_score M μ score hscore_m hscore_bd hDp_eq
  refine ⟨G, hfd, fun h ↦ ?_⟩
  rw [hG h]
  congr 1
  obtain ⟨B, hB⟩ := hscore_bd h
  let κ₀ := d.toKernel θ₀
  set v₀ := M.policyValueBM κ₀
  have hQ_m : Measurable (fun q : S × A ↦ M.actionValue v₀ q.1 q.2) :=
    M.measurable_cost.add (((v₀.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.const_mul _)
  have hQ_int : Integrable (fun q : S × A ↦ M.actionValue v₀ q.1 q.2 * score q.1 q.2 h)
      (M.occupationMeasure (stationaryPolicy κ₀) μ) :=
    Integrable.of_bound (hQ_m.mul (hscore_m h)).aestronglyMeasurable
      ((M.costBound + (M.discount : ℝ) * ‖v₀‖) * max B 0)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (M.abs_actionValue_le v₀ q.1 q.2)
          ((hB q.1 q.2).trans (le_max_left _ _)) (abs_nonneg _)
          (add_nonneg M.costBound_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))))
  have hb_int : Integrable (fun q : S × A ↦ b q.1 * score q.1 q.2 h)
      (M.occupationMeasure (stationaryPolicy κ₀) μ) :=
    Integrable.of_bound ((b.measurable.comp measurable_fst).mul (hscore_m h)).aestronglyMeasurable
      (‖b‖ * max B 0)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (b.abs_apply_le_norm q.1)
          ((hB q.1 q.2).trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _))
  have hzero : ∫ q, b q.1 * score q.1 q.2 h ∂M.occupationMeasure (stationaryPolicy κ₀) μ = 0 := by
    rw [M.occupationMeasure_stationary_disintegrate κ₀ μ]
    have hb_cp : Integrable (fun q : S × A ↦ b q.1 * score q.1 q.2 h)
        (M.stateOccupationMeasure (stationaryPolicy κ₀) μ ⊗ₘ κ₀) := by
      rwa [← M.occupationMeasure_stationary_disintegrate κ₀ μ]
    rw [Measure.integral_compProd hb_cp]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    have hs0 : ∫ a, score s a h ∂κ₀ s = 0 := by
      have hsub := d.integral_toKernel θ₀ s (fun a ↦ score s a h)
      change ∫ a, score s a h ∂d.toKernel θ₀ s = 0
      rw [hsub]
      have : (fun a ↦ score s a h * d.p θ₀ s a) = fun a ↦ d.Dp s a h := by
        ext a; rw [hDp_eq s a h, mul_comm]
      rw [this]
      exact d.integral_Dp_eq_zero s h
    rw [hs0, mul_zero]
    rfl
  have hsub_eq : (fun q : S × A ↦ (M.actionValue v₀ q.1 q.2 - b q.1) * score q.1 q.2 h) =
      fun q ↦ M.actionValue v₀ q.1 q.2 * score q.1 q.2 h - b q.1 * score q.1 q.2 h := by
    ext q; ring
  rw [hsub_eq, integral_sub hQ_int hb_int, hzero, sub_zero]

/-- **Hilbert-space Bochner-integral policy gradient (`[sutton1999]`).**
When the parameter space is a real Hilbert space `H` and the score is represented by a bounded
strongly measurable map `scoreVec : S × A → H` with `Dp(s, a)(h) = p(θ₀, s, a) * ⟪scoreVec (s, a),
h⟫`, the discounted return gradient is the exact Bochner integral
`(1 - γ)⁻¹ • ∫ (Q^{κ₀}(s, a) - b(s)) • scoreVec(s, a) ∂ν^{κ₀}(s, a)`. This differs from
[sutton1999] by operating on arbitrary real Hilbert parameter spaces and measurable state/action
spaces via Bochner integration. -/
@[main_result, cite sutton1999 "Theorem 1, policy gradient vector" (relation := adapted)]
theorem policy_gradient_general_bochner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {θ₀H : H} (d' : DiffPolicyDensity (S := S) (Θ := H) ref θ₀H)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (scoreVec : S × A → H) (hsm : StronglyMeasurable scoreVec)
    {B : ℝ} (hB : ∀ q, ‖scoreVec q‖ ≤ B)
    (hDp_eq : ∀ s a h, d'.Dp s a h = d'.p θ₀H s a * ⟪scoreVec (s, a), h⟫)
    (b : BoundedMeasurable S) :
    let grad : H := (1 - (M.discount : ℝ))⁻¹ •
      ∫ q, (M.actionValue (M.policyValueBM (d'.toKernel θ₀H)) q.1 q.2 - b q.1) • scoreVec q
        ∂M.occupationMeasure (stationaryPolicy (d'.toKernel θ₀H)) μ
    HasFDerivAt (fun θ ↦ M.discountedReturn (stationaryPolicy (d'.toKernel θ)) μ)
      (innerSL ℝ grad) θ₀H := by
  let score : S → A → (H →L[ℝ] ℝ) := fun s a ↦ innerSL ℝ (scoreVec (s, a))
  have hscore_m (h : H) : Measurable (fun q : S × A ↦ score q.1 q.2 h) :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hsm.measurable
  have hscore_bd (h : H) : ∃ B' : ℝ, ∀ s a, |score s a h| ≤ B' :=
    ⟨B * ‖h‖, fun s a ↦ by
      calc |⟪scoreVec (s, a), h⟫|
          ≤ ‖scoreVec (s, a)‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ B * ‖h‖ := mul_le_mul_of_nonneg_right (hB (s, a)) (norm_nonneg h)⟩
  obtain ⟨G, hfd, hG⟩ := d'.policy_gradient_general_advantage_baseline M μ score hscore_m
    hscore_bd hDp_eq b
  refine hfd.congr_fderiv ?_
  ext h
  rw [hG h]
  simp only [innerSL_apply_apply, real_inner_smul_left]
  congr 1
  let κ₀ := d'.toKernel θ₀H
  set v₀ := M.policyValueBM κ₀
  have hQ_m : Measurable (fun q : S × A ↦ M.actionValue v₀ q.1 q.2) :=
    M.measurable_cost.add (((v₀.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.const_mul _)
  have hvec_int : Integrable (fun q : S × A ↦ (M.actionValue v₀ q.1 q.2 - b q.1) • scoreVec q)
      (M.occupationMeasure (stationaryPolicy κ₀) μ) :=
    Integrable.of_bound
      ((hQ_m.sub (b.measurable.comp measurable_fst)).stronglyMeasurable.smul
        hsm).aestronglyMeasurable
      (((M.costBound + (M.discount : ℝ) * ‖v₀‖) + ‖b‖) * max B 0)
      (Eventually.of_forall fun q ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul
          ((abs_sub _ _).trans (add_le_add (M.abs_actionValue_le v₀ q.1 q.2)
            (b.abs_apply_le_norm q.1)))
          ((hB q).trans (le_max_left _ _)) (norm_nonneg _)
          (add_nonneg (add_nonneg M.costBound_nonneg
            (mul_nonneg M.discount_nonneg (norm_nonneg _))) (norm_nonneg _)))
  rw [show ⟪∫ q, (M.actionValue v₀ q.1 q.2 - b q.1) • scoreVec q
        ∂M.occupationMeasure (stationaryPolicy κ₀) μ, h⟫ =
      (innerSL ℝ h) (∫ q, (M.actionValue v₀ q.1 q.2 - b q.1) • scoreVec q
        ∂M.occupationMeasure (stationaryPolicy κ₀) μ) by
      simp [real_inner_comm]]
  rw [← (innerSL ℝ h).integral_comp_comm hvec_int]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp [score, real_inner_comm]

end DiffPolicyDensity

/-! ### Part 3: Average-cost Poisson differential policy gradient (`15.13`, `[marbach2001]`) -/

/-- The rank-one invariant-expectation operator `f ↦ const (∫ f dρ₀)` on `BoundedMeasurable S`. -/
noncomputable def invariantRankOneCLM (ρ₀ : Measure S) [IsProbabilityMeasure ρ₀] :
    BoundedMeasurable S →L[ℝ] BoundedMeasurable S :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedMeasurable.const S (∫ s, f s ∂ρ₀)
      map_add' := fun f g ↦ by ext s; exact integral_add (f.integrable _) (g.integrable _)
      map_smul' := fun c f ↦ by ext s; exact integral_smul c (fun s' ↦ f s') }
    1 (fun f ↦ by
      rw [one_mul]
      exact (BoundedMeasurable.norm_le_iff (norm_nonneg f)).mpr
        (fun _ ↦ f.abs_integral_le_norm ρ₀))

/-- The joint Poisson linear system operator `(g, h) ↦ (∫ h dρ₀, g · 1 + (I - P_κ) h)` on
`ℝ × BoundedMeasurable S`. -/
noncomputable def poissonSystemOp (ρ₀ : Measure S) [IsProbabilityMeasure ρ₀]
    (κ : Kernel S A) [IsMarkovKernel κ] :
    (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (∫ s, x.2 s ∂ρ₀, BoundedMeasurable.const S x.1 + (x.2 - M.policyTransitionCLM κ x.2))
      map_add' := fun x y ↦ by
        refine Prod.ext (integral_add (x.2.integrable _) (y.2.integrable _)) ?_
        ext s
        change (x.1 + y.1) + ((x.2 s + y.2 s) - M.policyTransitionCLM κ (x.2 + y.2) s) = _
        rw [map_add]
        change (x.1 + y.1) + ((x.2 s + y.2 s) -
          (M.policyTransitionCLM κ x.2 s + M.policyTransitionCLM κ y.2 s)) =
          (x.1 + (x.2 s - M.policyTransitionCLM κ x.2 s)) +
          (y.1 + (y.2 s - M.policyTransitionCLM κ y.2 s))
        ring
      map_smul' := fun c x ↦ by
        refine Prod.ext (integral_smul c (fun s ↦ x.2 s)) ?_
        ext s
        change (c * x.1) + (c * x.2 s - M.policyTransitionCLM κ (c • x.2) s) = _
        rw [map_smul]
        change (c * x.1) + (c * x.2 s - c * M.policyTransitionCLM κ x.2 s) =
          c * (x.1 + (x.2 s - M.policyTransitionCLM κ x.2 s))
        ring }
    3 (fun x ↦ by
      refine max_le ?_ ?_
      · calc |∫ s, x.2 s ∂ρ₀|
            ≤ ‖x.2‖ := x.2.abs_integral_le_norm ρ₀
          _ ≤ ‖x‖ := norm_snd_le x
          _ ≤ 3 * ‖x‖ := by linarith [norm_nonneg x]
      · refine (BoundedMeasurable.norm_le_iff (by linarith [norm_nonneg x])).mpr fun s ↦ ?_
        have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
        have h2 : |x.2 s| ≤ ‖x‖ := (x.2.abs_apply_le_norm s).trans (norm_snd_le x)
        have h3 : |M.policyTransitionCLM κ x.2 s| ≤ ‖x‖ :=
          (x.2.abs_integral_le_norm (M.policyTransition κ s)).trans (norm_snd_le x)
        change |x.1 + (x.2 s - M.policyTransitionCLM κ x.2 s)| ≤ 3 * ‖x‖
        linarith [abs_add_le x.1 (x.2 s - M.policyTransitionCLM κ x.2 s),
          abs_sub (x.2 s) (M.policyTransitionCLM κ x.2 s)])

/-- If `I - P_{κ₀} + 1 ⊗ ρ₀` is invertible on `BoundedMeasurable S` and `ρ₀` is `P_{κ₀}`-invariant,
then the joint Poisson system operator `poissonSystemOp ρ₀ κ₀` is invertible. -/
theorem isUnit_poissonSystemOp (ρ₀ : Measure S) [IsProbabilityMeasure ρ₀]
    (κ₀ : Kernel S A) [IsMarkovKernel κ₀]
    (hinv : ρ₀.bind (M.policyTransition κ₀) = ρ₀)
    (hunit : IsUnit (1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀)) :
    IsUnit (M.poissonSystemOp ρ₀ κ₀) := by
  obtain ⟨u, hu⟩ := hunit
  let R : BoundedMeasurable S →L[ℝ] BoundedMeasurable S := ↑u⁻¹
  have hL : R * (1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀) = 1 := by
    rw [← hu]; exact u.inv_mul
  have hRr : (1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀) * R = 1 := by
    rw [← hu]; exact u.mul_inv
  have hmean_zero (f : BoundedMeasurable S) :
      ∫ s, (f s - M.policyTransitionCLM κ₀ f s) ∂ρ₀ = 0 := by
    rw [integral_sub (f.integrable _) ((M.policyTransitionCLM κ₀ f).integrable _)]
    have hbind : ∫ s, (∫ s', f s' ∂M.policyTransition κ₀ s) ∂ρ₀ = ∫ s, f s ∂ρ₀ := by
      have h1 := integral_bind_kernel (M.policyTransition κ₀) ρ₀
        (by rw [hinv]; exact f.integrable _)
      rw [hinv] at h1
      exact h1.symm
    change (∫ s, f s ∂ρ₀) - ∫ s, (∫ s', f s' ∂M.policyTransition κ₀ s) ∂ρ₀ = 0
    linarith
  have hmean_R (f : BoundedMeasurable S) : ∫ s, R f s ∂ρ₀ = ∫ s, f s ∂ρ₀ := by
    have h := congrArg (fun g : BoundedMeasurable S ↦ ∫ s, g s ∂ρ₀)
      (congrArg (fun L : BoundedMeasurable S →L[ℝ] BoundedMeasurable S ↦ L f) hRr)
    have hrew : (fun s ↦ ((1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀) * R) f s) =
        fun s ↦ (R f - M.policyTransitionCLM κ₀ (R f)) s + ∫ t, R f t ∂ρ₀ := rfl
    change ∫ s, ((1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀) * R) f s ∂ρ₀ =
      ∫ s, f s ∂ρ₀ at h
    rw [hrew, integral_add ((R f - M.policyTransitionCLM κ₀ (R f)).integrable _)
      (integrable_const _)] at h
    have h0 := hmean_zero (R f)
    have h0' : ∫ s, (R f - M.policyTransitionCLM κ₀ (R f)) s ∂ρ₀ = 0 := h0
    rw [h0', zero_add, integral_const] at h
    simpa only [probReal_univ, one_smul] using h
  let invOp : (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦
          (∫ s, y.2 s ∂ρ₀,
            R (y.2 - BoundedMeasurable.const S (∫ s, y.2 s ∂ρ₀) +
              BoundedMeasurable.const S y.1))
        map_add' := fun y z ↦ by
          refine Prod.ext (integral_add (y.2.integrable _) (z.2.integrable _)) ?_
          change R ((y.2 + z.2) - BoundedMeasurable.const S (∫ t, (y.2 + z.2) t ∂ρ₀) +
              BoundedMeasurable.const S (y.1 + z.1)) =
            R (y.2 - BoundedMeasurable.const S (∫ s, y.2 s ∂ρ₀) + BoundedMeasurable.const S y.1) +
            R (z.2 - BoundedMeasurable.const S (∫ s, z.2 s ∂ρ₀) + BoundedMeasurable.const S z.1)
          rw [← map_add]; congr 1; ext s
          change (y.2 s + z.2 s) - (∫ t, (y.2 + z.2) t ∂ρ₀) + (y.1 + z.1) =
            (y.2 s - ∫ t, y.2 t ∂ρ₀ + y.1) + (z.2 s - ∫ t, z.2 t ∂ρ₀ + z.1)
          rw [show (fun t ↦ (y.2 + z.2) t) = fun t ↦ y.2 t + z.2 t from rfl,
            integral_add (y.2.integrable _) (z.2.integrable _)]
          ring
        map_smul' := fun c y ↦ by
          refine Prod.ext (integral_smul c (fun s ↦ y.2 s)) ?_
          change R ((c • y.2) - BoundedMeasurable.const S (∫ t, (c • y.2) t ∂ρ₀) +
              BoundedMeasurable.const S (c * y.1)) =
            c • R (y.2 - BoundedMeasurable.const S (∫ s, y.2 s ∂ρ₀) + BoundedMeasurable.const S y.1)
          rw [← map_smul]; congr 1; ext s
          change c * y.2 s - (∫ t, (c • y.2) t ∂ρ₀) + c * y.1 =
            c * (y.2 s - ∫ t, y.2 t ∂ρ₀ + y.1)
          rw [show (fun t ↦ (c • y.2) t) = fun t ↦ c * y.2 t from rfl, integral_const_mul]
          ring }
      (1 + ‖R‖ * 3) (fun y ↦ by
        refine max_le ?_ ?_
        · calc |∫ s, y.2 s ∂ρ₀|
              ≤ ‖y.2‖ := y.2.abs_integral_le_norm ρ₀
            _ ≤ ‖y‖ := norm_snd_le y
            _ ≤ (1 + ‖R‖ * 3) * ‖y‖ := by
                nlinarith [norm_nonneg R, norm_nonneg y]
        · calc ‖R (y.2 - BoundedMeasurable.const S (∫ s, y.2 s ∂ρ₀) +
                  BoundedMeasurable.const S y.1)‖
              ≤ ‖R‖ * ‖y.2 - BoundedMeasurable.const S (∫ s, y.2 s ∂ρ₀) +
                  BoundedMeasurable.const S y.1‖ := R.le_opNorm _
            _ ≤ ‖R‖ * (3 * ‖y‖) := mul_le_mul_of_nonneg_left
                ((BoundedMeasurable.norm_le_iff (by linarith [norm_nonneg y])).mpr fun s ↦ by
                  have h1 : |y.1| ≤ ‖y‖ := norm_fst_le y
                  have h2 : |y.2 s| ≤ ‖y‖ := (y.2.abs_apply_le_norm s).trans (norm_snd_le y)
                  have h3 : |∫ t, y.2 t ∂ρ₀| ≤ ‖y‖ :=
                    (y.2.abs_integral_le_norm ρ₀).trans (norm_snd_le y)
                  change |y.2 s - (∫ t, y.2 t ∂ρ₀) + y.1| ≤ 3 * ‖y‖
                  linarith [abs_add_le (y.2 s - ∫ t, y.2 t ∂ρ₀) y.1,
                    abs_sub (y.2 s) (∫ t, y.2 t ∂ρ₀)]) (norm_nonneg R)
            _ ≤ (1 + ‖R‖ * 3) * ‖y‖ := by nlinarith [norm_nonneg y])
  refine ⟨⟨M.poissonSystemOp ρ₀ κ₀, invOp, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext; intro y; apply Prod.ext
    · change ∫ s, R (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀) +
          BoundedMeasurable.const S y.1) s ∂ρ₀ = y.1
      rw [hmean_R]
      rw [show (fun s ↦ (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀) +
            BoundedMeasurable.const S y.1) s) =
          fun s ↦ (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀)) s + y.1 from rfl,
        integral_add ((y.2 - BoundedMeasurable.const S _).integrable _) (integrable_const _)]
      rw [show (fun s ↦ (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀)) s) =
          fun s ↦ y.2 s - ∫ t, y.2 t ∂ρ₀ from rfl,
        integral_sub (y.2.integrable _) (integrable_const _)]
      simp [integral_const]
    · set z := y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀) + BoundedMeasurable.const S y.1
      have hRz : (R z - M.policyTransitionCLM κ₀ (R z)) +
          BoundedMeasurable.const S (∫ t, R z t ∂ρ₀) = z := by
        have := congrArg (fun L : BoundedMeasurable S →L[ℝ] BoundedMeasurable S ↦ L z) hRr
        exact this
      have hmz : ∫ t, R z t ∂ρ₀ = y.1 := by
        rw [hmean_R]
        rw [show (fun s ↦ z s) =
            fun s ↦ (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀)) s + y.1 from rfl,
          integral_add ((y.2 - BoundedMeasurable.const S _).integrable _) (integrable_const _)]
        rw [show (fun s ↦ (y.2 - BoundedMeasurable.const S (∫ t, y.2 t ∂ρ₀)) s) =
            fun s ↦ y.2 s - ∫ t, y.2 t ∂ρ₀ from rfl,
          integral_sub (y.2.integrable _) (integrable_const _)]
        simp [integral_const]
      rw [hmz] at hRz
      ext s
      have hs := congrArg (fun g : BoundedMeasurable S ↦ g s) hRz
      change (R z s - M.policyTransitionCLM κ₀ (R z) s) + y.1 =
        (y.2 s - ∫ t, y.2 t ∂ρ₀) + y.1 at hs
      change (∫ t, y.2 t ∂ρ₀) + (R z s - M.policyTransitionCLM κ₀ (R z) s) = y.2 s
      linarith
  · apply ContinuousLinearMap.ext; intro x; apply Prod.ext
    · have h0' : ∫ s, (x.2 - M.policyTransitionCLM κ₀ x.2) s ∂ρ₀ = 0 := hmean_zero x.2
      change ∫ s, (x.1 + (x.2 - M.policyTransitionCLM κ₀ x.2) s) ∂ρ₀ = x.1
      rw [integral_add (integrable_const _) ((x.2 - M.policyTransitionCLM κ₀ x.2).integrable _),
        h0']
      simp [integral_const]
    · have h0' : ∫ s, (x.2 - M.policyTransitionCLM κ₀ x.2) s ∂ρ₀ = 0 := hmean_zero x.2
      have hm : ∫ s, (x.1 + (x.2 - M.policyTransitionCLM κ₀ x.2) s) ∂ρ₀ = x.1 := by
        rw [integral_add (integrable_const _) ((x.2 - M.policyTransitionCLM κ₀ x.2).integrable _),
          h0']
        simp [integral_const]
      have hsimp : (BoundedMeasurable.const S x.1 + (x.2 - M.policyTransitionCLM κ₀ x.2)) -
          BoundedMeasurable.const S (∫ s, (x.1 + (x.2 s - M.policyTransitionCLM κ₀ x.2 s)) ∂ρ₀) +
          BoundedMeasurable.const S (∫ s, x.2 s ∂ρ₀) =
          (1 - M.policyTransitionCLM κ₀ + invariantRankOneCLM ρ₀) x.2 := by
        have hm' : ∫ s, (x.1 + (x.2 s - M.policyTransitionCLM κ₀ x.2 s)) ∂ρ₀ = x.1 := hm
        rw [hm']; ext s
        change (x.1 + (x.2 s - M.policyTransitionCLM κ₀ x.2 s)) - x.1 + (∫ t, x.2 t ∂ρ₀) =
          (x.2 s - M.policyTransitionCLM κ₀ x.2 s) + (∫ t, x.2 t ∂ρ₀)
        ring
      change R ((BoundedMeasurable.const S x.1 + (x.2 - M.policyTransitionCLM κ₀ x.2)) -
          BoundedMeasurable.const S (∫ s, (x.1 + (x.2 s - M.policyTransitionCLM κ₀ x.2 s)) ∂ρ₀) +
          BoundedMeasurable.const S (∫ s, x.2 s ∂ρ₀)) = x.2
      rw [hsimp]
      exact congrArg (fun L : BoundedMeasurable S →L[ℝ] BoundedMeasurable S ↦ L x.2) hL

/-- **Average-cost differential policy-gradient theorem (`[marbach2001]`).**
Given a uniformly `L¹(ref)` Fréchet-differentiable density family `d`, an invariant probability
measure `ρ₀` for `κ₀ = d.toKernel θ₀`, and invertibility of `I - P_{κ₀} + 1 ⊗ ρ₀` on
`BoundedMeasurable S`, the Poisson system `g(θ) · 1 + h(θ) = c(θ) + P(θ) h(θ)`, `∫ h(θ) dρ₀ = 0`
defines the average cost `g(θ)` and normalized bias `h(θ)` near `θ₀`, both Fréchet differentiable
at `θ₀`, with exact differential policy gradient
`Dg u = ∫ s, (∫ a, (c(s, a) + ∫ h₀(s') dP(s, a)(s')) Dp(s, a)(u) dref(a)) dρ₀(s)`.
This differs from [marbach2001] by working on arbitrary measurable state/action spaces and Banach
parameter spaces via the Poisson resolvent rather than finite-state regenerative chains. -/
@[main_result, cite marbach2001 "Proposition 1, average-cost policy gradient" (relation := adapted)]
theorem average_cost_policy_gradient_general
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ref : Measure A} [SigmaFinite ref] {θ₀ : Θ}
    (d : DiffPolicyDensity (S := S) ref θ₀)
    (ρ₀ : Measure S) [IsProbabilityMeasure ρ₀]
    (hinv : ρ₀.bind (M.policyTransition (d.toKernel θ₀)) = ρ₀)
    (hunit : IsUnit (1 - M.policyTransitionCLM (d.toKernel θ₀) + invariantRankOneCLM ρ₀)) :
    let sol : Θ → ℝ × BoundedMeasurable S := fun θ ↦
      Ring.inverse (M.poissonSystemOp ρ₀ (d.toKernel θ)) (0, M.policyCostBM (d.toKernel θ))
    let g : Θ → ℝ := fun θ ↦ (sol θ).1
    let h₀ : BoundedMeasurable S := (sol θ₀).2
    (∀ s, g θ₀ + h₀ s =
      M.policyCostBM (d.toKernel θ₀) s + M.policyTransitionCLM (d.toKernel θ₀) h₀ s) ∧
    (∃ Dg : Θ →L[ℝ] ℝ, HasFDerivAt g Dg θ₀ ∧
      ∀ u : Θ, Dg u = ∫ s, (∫ a, (M.cost s a + ∫ s', h₀ s' ∂M.transition (s, a)) *
        d.Dp s a u ∂ref) ∂ρ₀) := by
  let κ₀ := d.toKernel θ₀
  let sol : Θ → ℝ × BoundedMeasurable S := fun θ ↦
    Ring.inverse (M.poissonSystemOp ρ₀ (d.toKernel θ)) (0, M.policyCostBM (d.toKernel θ))
  let h₀ : BoundedMeasurable S := (sol θ₀).2
  obtain ⟨U, hU⟩ := M.isUnit_poissonSystemOp ρ₀ κ₀ hinv hunit
  have hsolve₀ : M.poissonSystemOp ρ₀ κ₀ (sol θ₀) = (0, M.policyCostBM κ₀) := by
    change (M.poissonSystemOp ρ₀ κ₀ * Ring.inverse (M.poissonSystemOp ρ₀ κ₀))
      (0, M.policyCostBM κ₀) = _
    rw [Ring.mul_inverse_cancel _ ⟨U, hU⟩, one_apply_eq_self]
  have hpois (s : S) : (sol θ₀).1 + h₀ s = M.policyCostBM κ₀ s + M.policyTransitionCLM κ₀ h₀ s := by
    have hs := congrArg (fun p : ℝ × BoundedMeasurable S ↦ p.2 s) hsolve₀
    change (sol θ₀).1 + (h₀ s - M.policyTransitionCLM κ₀ h₀ s) = M.policyCostBM κ₀ s at hs
    linarith
  let dT : Θ →L[ℝ] ((ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S)) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦
          LinearMap.mkContinuous
            { toFun := fun x ↦ (0, -(DiffPolicyDensity.transitionDerivCLM M d u x.2))
              map_add' := fun x y ↦ by
                refine Prod.ext (by simp) ?_
                simp only [Prod.snd_add, map_add]; abel
              map_smul' := fun c x ↦ by
                refine Prod.ext (by simp) ?_
                simp [map_smul] }
            ‖DiffPolicyDensity.transitionDerivCLM M d u‖ (fun x ↦ by
              refine max_le (by
                change ‖(0 : ℝ)‖ ≤ ‖DiffPolicyDensity.transitionDerivCLM M d u‖ * ‖x‖
                rw [norm_zero]
                exact mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
              change ‖-(DiffPolicyDensity.transitionDerivCLM M d u x.2)‖ ≤ _
              rw [norm_neg]
              exact ((DiffPolicyDensity.transitionDerivCLM M d u).le_opNorm x.2).trans
                (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)))
        map_add' := fun u v ↦ by
          apply ContinuousLinearMap.ext; intro x; apply Prod.ext
          · simp
          · change -(DiffPolicyDensity.transitionDerivCLM M d (u + v) x.2) =
              -(DiffPolicyDensity.transitionDerivCLM M d u x.2) +
              -(DiffPolicyDensity.transitionDerivCLM M d v x.2)
            rw [map_add, add_apply]; abel
        map_smul' := fun c u ↦ by
          apply ContinuousLinearMap.ext; intro x; apply Prod.ext
          · change (0 : ℝ) = c * 0; ring
          · change -(DiffPolicyDensity.transitionDerivCLM M d (c • u) x.2) =
              c • -(DiffPolicyDensity.transitionDerivCLM M d u x.2)
            rw [map_smul, smul_apply, smul_neg] }
      ‖DiffPolicyDensity.transitionDerivCLM M d‖ (fun u ↦
        ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x ↦ by
          refine max_le (by
            change ‖(0 : ℝ)‖ ≤ ‖DiffPolicyDensity.transitionDerivCLM M d‖ * ‖u‖ * ‖x‖
            rw [norm_zero]
            exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) ?_
          change ‖-(DiffPolicyDensity.transitionDerivCLM M d u x.2)‖ ≤ _
          rw [norm_neg]
          exact ((DiffPolicyDensity.transitionDerivCLM M d u).le_opNorm x.2).trans
            (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))
          |>.trans (mul_le_mul_of_nonneg_right
            ((DiffPolicyDensity.transitionDerivCLM M d).le_opNorm u) (norm_nonneg x))))
  have hT_deriv : HasFDerivAt (fun θ ↦ M.poissonSystemOp ρ₀ (d.toKernel θ)) dT θ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ht := (hasFDerivAt_iff_isLittleO_nhds_zero).mp (d.hasFDerivAt_policyTransitionCLM M)
    refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl _ _)
    rw [Asymptotics.isLittleO_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht hε] with u hu
    refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg u)) fun x ↦ ?_)
    refine max_le (by
      change |(∫ s, x.2 s ∂ρ₀) - ∫ s, x.2 s ∂ρ₀ - 0| ≤ ε * ‖u‖ * ‖x‖
      rw [sub_self, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hε.le (norm_nonneg u)) (norm_nonneg x)) ?_
    have heq_snd :
        ((M.poissonSystemOp ρ₀ (d.toKernel (θ₀ + u)) - M.poissonSystemOp ρ₀ (d.toKernel θ₀) -
            dT u) x).2 =
        -(M.policyTransitionCLM (d.toKernel (θ₀ + u)) x.2 -
          M.policyTransitionCLM (d.toKernel θ₀) x.2 -
          DiffPolicyDensity.transitionDerivCLM M d u x.2) := by
      ext s
      change (x.1 + (x.2 s - M.policyTransitionCLM (d.toKernel (θ₀ + u)) x.2 s)) -
          (x.1 + (x.2 s - M.policyTransitionCLM (d.toKernel θ₀) x.2 s)) -
          -(DiffPolicyDensity.transitionDerivCLM M d u x.2 s) =
        -(M.policyTransitionCLM (d.toKernel (θ₀ + u)) x.2 s -
          M.policyTransitionCLM (d.toKernel θ₀) x.2 s -
          DiffPolicyDensity.transitionDerivCLM M d u x.2 s)
      ring
    rw [heq_snd, norm_neg]
    exact ((M.policyTransitionCLM (d.toKernel (θ₀ + u)) -
        M.policyTransitionCLM (d.toKernel θ₀) -
        DiffPolicyDensity.transitionDerivCLM M d u).le_opNorm x.2).trans
      (mul_le_mul hu (norm_snd_le x) (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg u)))
  have hI : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ
        ((ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S)) (↑U⁻¹) (↑U⁻¹))
      (M.poissonSystemOp ρ₀ κ₀) := by
    rw [← hU]; exact hasFDerivAt_ringInverse U
  have hcost_pair : HasFDerivAt (fun θ ↦ ((0 : ℝ), M.policyCostBM (d.toKernel θ)))
      ((ContinuousLinearMap.inr ℝ ℝ (BoundedMeasurable S)).comp
        (DiffPolicyDensity.costDerivCLM M d)) θ₀ :=
    (ContinuousLinearMap.inr ℝ ℝ (BoundedMeasurable S)).hasFDerivAt.comp θ₀
      (d.hasFDerivAt_policyCostBM M)
  have hsol_fd := (hI.comp θ₀ hT_deriv).clm_apply hcost_pair
  have hg_fd := (ContinuousLinearMap.fst ℝ ℝ (BoundedMeasurable S)).hasFDerivAt.comp θ₀ hsol_fd
  refine ⟨hpois, _, hg_fd, fun u ↦ ?_⟩
  have hri : Ring.inverse (M.poissonSystemOp ρ₀ κ₀) = (↑U⁻¹ : _ →L[ℝ] _) := by
    rw [← hU, Ring.inverse_unit]
  have hmean_zero (f : BoundedMeasurable S) :
      ∫ s, (f s - M.policyTransitionCLM κ₀ f s) ∂ρ₀ = 0 := by
    rw [integral_sub (f.integrable _) ((M.policyTransitionCLM κ₀ f).integrable _)]
    have hbind : ∫ s, (∫ s', f s' ∂M.policyTransition κ₀ s) ∂ρ₀ = ∫ s, f s ∂ρ₀ := by
      have h1 := integral_bind_kernel (M.policyTransition κ₀) ρ₀
        (by rw [hinv]; exact f.integrable _)
      rw [hinv] at h1
      exact h1.symm
    change (∫ s, f s ∂ρ₀) - ∫ s, (∫ s', f s' ∂M.policyTransition κ₀ s) ∂ρ₀ = 0
    linarith
  have hfst_inv (w : BoundedMeasurable S) :
      ((↑U⁻¹ : (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S)) ((0 : ℝ), w)).1 =
        ∫ s, w s ∂ρ₀ := by
    let Uinv : (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S) := ↑U⁻¹
    have h := congrArg (fun p : ℝ × BoundedMeasurable S ↦ ∫ s, p.2 s ∂ρ₀)
      (show M.poissonSystemOp ρ₀ κ₀ (Uinv ((0 : ℝ), w)) = ((0 : ℝ), w) by
        change (M.poissonSystemOp ρ₀ κ₀ * Uinv) ((0 : ℝ), w) = ((0 : ℝ), w)
        rw [← hU, U.mul_inv, one_apply_eq_self])
    set x := Uinv ((0 : ℝ), w)
    have h0' : ∫ s, (x.2 - M.policyTransitionCLM κ₀ x.2) s ∂ρ₀ = 0 := hmean_zero x.2
    change ∫ s, (x.1 + (x.2 - M.policyTransitionCLM κ₀ x.2) s) ∂ρ₀ = ∫ s, w s ∂ρ₀ at h
    rw [integral_add (integrable_const _) ((x.2 - M.policyTransitionCLM κ₀ x.2).integrable _),
      h0'] at h
    simpa [integral_const] using h
  let Uinv : (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S) := ↑U⁻¹
  have hval_sol : Uinv ((0 : ℝ), M.policyCostBM κ₀) = sol θ₀ := by
    change (↑U⁻¹ : (ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S))
        ((0 : ℝ), M.policyCostBM κ₀) = _
    rw [← hri]
  have hlhs_eq :
      (ContinuousLinearMap.fst ℝ ℝ (BoundedMeasurable S) ∘L
        ((Ring.inverse (M.poissonSystemOp ρ₀ κ₀)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ (BoundedMeasurable S) ∘L
              DiffPolicyDensity.costDerivCLM M d) +
          ((-ContinuousLinearMap.mulLeftRight ℝ
                ((ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S)) ↑U⁻¹ ↑U⁻¹) ∘L
              dT).flip (0, M.policyCostBM κ₀))) u =
      (Uinv ((0 : ℝ), DiffPolicyDensity.costDerivCLM M d u) +
        (-Uinv ((0 : ℝ), -(DiffPolicyDensity.transitionDerivCLM M d u
          (Uinv ((0 : ℝ), M.policyCostBM κ₀)).2)))).1 := by
    rw [hri]
    rfl
  change (ContinuousLinearMap.fst ℝ ℝ (BoundedMeasurable S) ∘L
        ((Ring.inverse (M.poissonSystemOp ρ₀ κ₀)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ (BoundedMeasurable S) ∘L
              DiffPolicyDensity.costDerivCLM M d) +
          ((-ContinuousLinearMap.mulLeftRight ℝ
                ((ℝ × BoundedMeasurable S) →L[ℝ] (ℝ × BoundedMeasurable S)) ↑U⁻¹ ↑U⁻¹) ∘L
              dT).flip (0, M.policyCostBM κ₀))) u = _
  rw [hlhs_eq, hval_sol,
    show -Uinv ((0 : ℝ), -(DiffPolicyDensity.transitionDerivCLM M d u h₀)) =
      Uinv ((0 : ℝ), DiffPolicyDensity.transitionDerivCLM M d u h₀) by
      rw [← map_neg]; congr 1; simp,
    show Uinv ((0 : ℝ), DiffPolicyDensity.costDerivCLM M d u) +
        Uinv ((0 : ℝ), DiffPolicyDensity.transitionDerivCLM M d u h₀) =
      Uinv ((0 : ℝ), DiffPolicyDensity.costDerivCLM M d u +
        DiffPolicyDensity.transitionDerivCLM M d u h₀) by
      rw [← map_add]; congr 1; simp,
    hfst_inv]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  have hc_int : Integrable (fun a ↦ M.cost s a * d.Dp s a u) ref :=
    ((d.integrable_Dp s u).abs.const_mul M.costBound).mono'
      (((M.measurable_cost.comp (measurable_const.prodMk measurable_id)).mul
        ((d.measurable_Dp u).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (M.abs_cost_le_costBound s a) (abs_nonneg _))
  have ht_m : Measurable (fun a : A ↦ ∫ s', h₀ s' ∂M.transition (s, a)) :=
    ((h₀.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
  have ht_int : Integrable (fun a ↦ (∫ s', h₀ s' ∂M.transition (s, a)) * d.Dp s a u) ref :=
    ((d.integrable_Dp s u).abs.const_mul ‖h₀‖).mono'
      (ht_m.mul ((d.measurable_Dp u).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (h₀.abs_integral_le_norm (M.transition (s, a))) (abs_nonneg _))
  change (∫ a, M.cost s a * d.Dp s a u ∂ref) +
      (∫ a, (∫ s', h₀ s' ∂M.transition (s, a)) * d.Dp s a u ∂ref) =
    ∫ a, (M.cost s a + ∫ s', h₀ s' ∂M.transition (s, a)) * d.Dp s a u ∂ref
  rw [← integral_add hc_int ht_int]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ by ring)

end OptimizationDynamics.GeneralMDP
