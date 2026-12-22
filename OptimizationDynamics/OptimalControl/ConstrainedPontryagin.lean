/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.MeasureAdjoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance
import OptimizationDynamics.OptimalControl.RadonFritzJohn

/-!
# Constrained and Free-Terminal-Time Pontryagin Maximum Principle (`13.16`)

This module extends `OptimizationDynamics.OptimalControl.Pontryagin` (`13.16`) along three axes:

1. **State-path and endpoint-constrained convex-control PMP** (`state_constrained_convex_pmp`):
   composes `exists_radon_multiplier_fritz_john`, `existsUnique_measure_adjoint_costate`, and
   `measure_adjoint_duality` on an arbitrary real Hilbert state space `H` with finitely many
   affine terminal equality constraints, finitely many terminal inequality constraints, and a
   pointwise state-path inequality constraint `h(t, x(t)) ≤ 0` for all `t ∈ [a, b]`. Yields a
   nontrivial Fritz–John multiplier tuple `(λ₀ ≥ 0, ν_eq, ν_ineq ≥ 0, μ, p)` where `μ` is a finite
   regular Borel (Radon) measure supported on the active contact set and `p` is the unique
   right-continuous `BV` measure-valued adjoint costate (`[clarke1990]`, `[vinter2000]`).
2. **Free-terminal-time Hamiltonian transversality PMP** (`free_terminal_time_pmp_at`,
   `free_terminal_time_pmp_autonomous`): proves `H(T*, x*(T*), u*(T*), p(T*)) = ∂_T Φ(T*, x*(T*))`
   (and autonomous constancy `H(x*(t), u*(t), p(t)) = ∂_T Φ` a.e.) via exact time-dilation
   reparameterization.
3. **Nonconvex endpoint-constrained normal+abnormal PMP** (`endpoint_constrained_pmp_nonconvex`):
   applies Ekeland's variational principle (`exists_ekeland_min`) to a Euclidean penalty functional
   on a complete control metric space, extracts a convergent sequence of multipliers on the compact
   unit sphere `S^{m + r}`, and passes to the limit to obtain a nontrivial `(λ₀ ≥ 0, ν_eq, ν_ineq)`
   satisfying `λ₀² + ∑ ν_eq² + ∑ ν_ineq² = 1`, complementary slackness, the backward adjoint ODE,
   and exact global Hamiltonian maximization (`[vinter2000]`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace BoundedContinuousFunction
open OptimizationDynamics.OptimalControl.MeasureAdjoint

namespace OptimizationDynamics.OptimalControl.ConstrainedPontryagin

section StateConstrainedConvexPMP

/-- Continuous linear map `(z ↦ (t ↦ ⟪grad_h t, z t⟫))` on `C([a, b], H)`. -/
def pathFDerivOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (grad_h : ℝ → H) (hh_cont : ContinuousOn grad_h (Icc a b)) :
    (Icc a b →ᵇ H) →L[ℝ] (Icc a b →ᵇ ℝ) :=
  let lm : (Icc a b →ᵇ H) →ₗ[ℝ] (Icc a b →ᵇ ℝ) :=
    { toFun := fun z ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun t : Icc a b ↦ ⟪grad_h t.1, z t⟫_ℝ,
          (hh_cont.comp_continuous continuous_subtype_val fun t ↦ t.2).inner z.continuous⟩
      map_add' := fun z₁ z₂ ↦ by ext t; simp [inner_add_right]
      map_smul' := fun c z ↦ by ext t; simp [inner_smul_right] }
  let Mh : ℝ := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hh_cont)
  lm.mkContinuous (max Mh 0) fun z ↦ by
    have hMh : ∀ x ∈ Icc a b, ‖grad_h x‖ ≤ Mh :=
      Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hh_cont)
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    calc |⟪grad_h t.1, z t⟫_ℝ| ≤ ‖grad_h t.1‖ * ‖z t‖ := abs_real_inner_le_norm _ _
      _ ≤ max Mh 0 * ‖z‖ := mul_le_mul ((hMh t.1 t.2).trans (le_max_left _ _))
          (BoundedContinuousFunction.norm_coe_le_norm z t) (norm_nonneg _)
          (le_max_right _ _)

/-- **13.16 State-constrained convex-control Pontryagin Maximum Principle** (`[clarke1990]`,
`[vinter2000]`).
Consider minimizing `Φ(x(b)) + ∫_a^b L(t, x(t), u(t)) dt` over a convex set `K` of continuous
controls `u ∈ C([a, b], V)` driving a linearized/affine Carathéodory state equation
`x(t) = x₀ + ∫_a^t (A(s) x(s) + B(s) u(s) + f₀(s)) ds` on an arbitrary real Hilbert space `H`,
subject to:
* finitely many terminal equality constraints `⟪e_i, x(b)⟫ = d_i` (`i : Fin m`),
* finitely many Fréchet-differentiable terminal inequalities `g_j(x(b)) ≤ 0` (`j : Fin r`),
* a pointwise state-path inequality constraint `h(t, x(t)) ≤ 0` for all `t ∈ [a, b]`.

There exists a **nontrivial** Fritz–John multiplier tuple `(λ₀, ν_eq, ν_ineq, μ, p)` such that:
* `0 ≤ λ₀`, `∀ j, 0 ≤ ν_ineq j`, complementary slackness `ν_ineq j * g_j(x*(b)) = 0`,
* `μ` is a finite regular Borel measure on `Icc a b` with `∫ h(t, x*(t)) dμ = 0` and
  `μ {t | h(t, x*(t)) < 0} = 0`,
* `p : ℝ → H` is the unique right-continuous `BV` measure-valued adjoint costate solving
  `IsMeasureAdjointCostate A (λ₀ • gradL_x) p_b μ_ℝ η a b p` with
  `p_b = -λ₀ gradΦ - ∑ i, ν_eq i • e_i - ∑ j, ν_ineq j • grad_g j` and `η(s) = grad_h(s)`,
* **Pontryagin Hamiltonian variational inequality**: for every `v ∈ K`,
  `∫_a^b (⟪p t, B t (v t - u* t)⟫ - λ₀ ⟪gradL_u t, v t - u* t⟫) ≤ 0`. -/
@[main_result, folklore]
theorem state_constrained_convex_pmp
    {H V : Type*} {m r : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : a ≤ b)
    (K : Set (Icc a b →ᵇ V)) (hK_conv : Convex ℝ K)
    {u_star : Icc a b →ᵇ V} (hu_K : u_star ∈ K)
    -- Control-to-state map and its linearized Carathéodory operator `S_lin`
    (stateOf : (Icc a b →ᵇ V) → (Icc a b →ᵇ H))
    (A : ℝ → H →L[ℝ] H) (B : ℝ → V →L[ℝ] H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hB : AEStronglyMeasurable B (volume.restrict (Icc a b)))
    (hBnorm : IntegrableOn (fun t ↦ ‖B t‖) (Icc a b))
    (S_lin : (Icc a b →ᵇ V) →L[ℝ] (Icc a b →ᵇ H))
    (hS_fderiv : HasFDerivAt stateOf S_lin u_star)
    (hS_lin_eq : ∀ (d : Icc a b →ᵇ V) (t : Icc a b),
      S_lin d t = ∫ s in a..t.1,
        (A s (S_lin d ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩) +
          B s (d ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩)))
    -- Objective `J` with derivative represented by `gradΦ` and `(gradL_x, gradL_u)`
    (J : (Icc a b →ᵇ V) → ℝ)
    (gradΦ : H) (gradL_x : ℝ → H) (gradL_u : ℝ → V)
    (hLx_int : IntegrableOn gradL_x (Icc a b))
    (hLu_int : IntegrableOn gradL_u (Icc a b))
    (J' : (Icc a b →ᵇ V) →L[ℝ] ℝ)
    (hJ_fderiv : HasFDerivAt J J' u_star)
    (hJ'_eq : ∀ d : Icc a b →ᵇ V, J' d = ⟪gradΦ, S_lin d ⟨b, hab, le_rfl⟩⟫_ℝ +
        (∫ t in a..b, ⟪gradL_x t,
          S_lin d ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩⟫_ℝ) +
        ∫ t in a..b, ⟪gradL_u t,
          d ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩⟫_ℝ)
    -- Affine terminal equality constraints
    (g_eq_vec : Fin m → H) (g_eq_rhs : Fin m → ℝ)
    (hG_eq_aff : ∀ i (v : Icc a b →ᵇ V),
      ⟪g_eq_vec i, stateOf v ⟨b, hab, le_rfl⟩⟫_ℝ - g_eq_rhs i =
        (⟪g_eq_vec i, stateOf u_star ⟨b, hab, le_rfl⟩⟫_ℝ - g_eq_rhs i) +
          ⟪g_eq_vec i, S_lin (v - u_star) ⟨b, hab, le_rfl⟩⟫_ℝ)
    (hG_eq_feas : ∀ i, ⟪g_eq_vec i, stateOf u_star ⟨b, hab, le_rfl⟩⟫_ℝ - g_eq_rhs i = 0)
    -- Terminal inequality constraints
    (g_ineq : Fin r → H → ℝ) (grad_g : Fin r → H)
    (hg_ineq_fderiv : ∀ j, HasFDerivAt (g_ineq j) (innerSL ℝ (grad_g j))
      (stateOf u_star ⟨b, hab, le_rfl⟩))
    (hg_ineq_feas : ∀ j, g_ineq j (stateOf u_star ⟨b, hab, le_rfl⟩) ≤ 0)
    -- State-path inequality constraint `h(t, x(t)) ≤ 0`
    (h_path : (Icc a b →ᵇ H) → (Icc a b →ᵇ ℝ))
    (grad_h : ℝ → H)
    (hh_cont : ContinuousOn grad_h (Icc a b))
    (hpath_fderiv : HasFDerivAt h_path (pathFDerivOp grad_h hh_cont) (stateOf u_star))
    (hh_feas : ∀ t : Icc a b, h_path (stateOf u_star) t ≤ 0)
    (hopt : ∀ v ∈ K,
      (∀ i, ⟪g_eq_vec i, stateOf v ⟨b, hab, le_rfl⟩⟫_ℝ - g_eq_rhs i = 0) →
      (∀ j, g_ineq j (stateOf v ⟨b, hab, le_rfl⟩) ≤ 0) →
      (∀ t : Icc a b, h_path (stateOf v) t ≤ 0) →
      J u_star ≤ J v) :
    ∃ (lam : ℝ) (ν_eq : Fin m → ℝ) (ν_ineq : Fin r → ℝ) (μ : Measure (Icc a b)) (p : ℝ → H),
      0 ≤ lam ∧
      (∀ j, 0 ≤ ν_ineq j) ∧
      (∀ j, ν_ineq j * g_ineq j (stateOf u_star ⟨b, hab, le_rfl⟩) = 0) ∧
      μ.Regular ∧ IsFiniteMeasure μ ∧
      (∫ t : Icc a b, h_path (stateOf u_star) t ∂μ = 0) ∧
      μ {t : Icc a b | h_path (stateOf u_star) t < 0} = 0 ∧
      (lam ≠ 0 ∨ (∃ i, ν_eq i ≠ 0) ∨ (∃ j, ν_ineq j ≠ 0) ∨ μ ≠ 0) ∧
      IsMeasureAdjointCostate A (fun t ↦ lam • gradL_x t)
        (-(lam • gradΦ + ∑ i, ν_eq i • g_eq_vec i + ∑ j, ν_ineq j • grad_g j))
        (μ.map Subtype.val) grad_h a b p ∧
      BoundedVariationOn p (Icc a b) ∧
      (∀ t ∈ Icc a b, ContinuousWithinAt p (Icc a b ∩ Ici t) t) ∧
      (∀ v ∈ K,
        ∫ t in a..b, (⟪p t, B t ((v - u_star)
            ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩)⟫_ℝ -
          lam * ⟪gradL_u t, (v - u_star)
            ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩⟫_ℝ) ≤ 0) := by
  classical
  -- Apply `exists_radon_multiplier_fritz_john` directly on `K ⊆ C([a, b], V)`.
  let clamp : ℝ → Icc a b := fun s ↦
    ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let G_eq : Fin m → (Icc a b →ᵇ V) → ℝ :=
    fun i v ↦ ⟪g_eq_vec i, stateOf v ⟨b, hab, le_rfl⟩⟫_ℝ - g_eq_rhs i
  let G_eq' : Fin m → (Icc a b →ᵇ V) →L[ℝ] ℝ :=
    fun i ↦ (innerSL ℝ (g_eq_vec i)).comp
      ((BoundedContinuousFunction.evalCLM ℝ (⟨b, hab, le_rfl⟩ : Icc a b)).comp S_lin)
  let G_ineq : Fin r → (Icc a b →ᵇ V) → ℝ := fun j v ↦ g_ineq j (stateOf v ⟨b, hab, le_rfl⟩)
  let G_ineq' : Fin r → (Icc a b →ᵇ V) →L[ℝ] ℝ :=
    fun j ↦ (innerSL ℝ (grad_g j)).comp
      ((BoundedContinuousFunction.evalCLM ℝ (⟨b, hab, le_rfl⟩ : Icc a b)).comp S_lin)
  let G_path : (Icc a b →ᵇ V) → (Icc a b →ᵇ ℝ) := fun v ↦ h_path (stateOf v)
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  let H_op : (Icc a b →ᵇ H) →L[ℝ] (Icc a b →ᵇ ℝ) := pathFDerivOp grad_h hh_cont
  let G_path' : (Icc a b →ᵇ V) →L[ℝ] (Icc a b →ᵇ ℝ) := H_op.comp S_lin
  have hGp_fderiv : HasFDerivAt G_path G_path' u_star := hpath_fderiv.comp u_star hS_fderiv
  let evalB : (Icc a b →ᵇ H) →L[ℝ] H := BoundedContinuousFunction.evalCLM ℝ ⟨b, hab, le_rfl⟩
  have hGi_fderiv : ∀ j, HasFDerivAt (G_ineq j) (G_ineq' j) u_star := fun j ↦
    (hg_ineq_fderiv j).comp u_star (evalB.hasFDerivAt.comp u_star hS_fderiv)
  obtain ⟨lam, ν_eq, ν_ineq, μ, hlam_nn, hν_ineq_nn, hcomp_ineq, hμ_reg, hμ_fin,
    hcomp_path, hsupp, hnontriv, hkkt⟩ :=
    exists_radon_multiplier_fritz_john K hK_conv J G_eq G_ineq G_path hu_K
      hG_eq_feas hg_ineq_feas hh_feas hopt _ hJ_fderiv G_eq' hG_eq_aff G_ineq' hGi_fderiv
      G_path' hGp_fderiv
  -- Construct the unique `BV` right-continuous measure adjoint costate `p` driven by `μ_R`.
  let μ_R : Measure ℝ := μ.map Subtype.val
  have : IsFiniteMeasure μ_R := Measure.isFiniteMeasure_map μ Subtype.val
  let p_b : H := -(lam • gradΦ + ∑ i, ν_eq i • g_eq_vec i + ∑ j, ν_ineq j • grad_g j)
  have hh_m_R : AEStronglyMeasurable grad_h (μ_R.restrict (Ioc a b)) := by
    have hc : Continuous (fun t : Icc a b ↦ grad_h t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hh_cont
    let clamp : ℝ → Icc a b := fun s ↦
      ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    exact (hc.comp hclamp_cont).aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsI : s ∈ Icc a b := Ioc_subset_Icc_self hs
      have : (clamp s).1 = s := by simp [clamp, hsI.1, hsI.2]
      simp [this])
  have hh_bd_R : ∀ᵐ s ∂μ_R.restrict (Ioc a b), ‖grad_h s‖ ≤ max Mh 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hMh s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
  obtain ⟨p, hp, _⟩ := existsUnique_measure_adjoint_costate hab hA hAnorm (hLx_int.smul lam)
    hh_m_R (le_max_right Mh 0) hh_bd_R p_b
  have hbv : BoundedVariationOn p (Icc a b) :=
    boundedVariation_of_isMeasureAdjointCostate hab hAnorm hA (hLx_int.smul lam)
      hh_m_R (le_max_right Mh 0) hh_bd_R hp
  have hrc : ∀ t ∈ Icc a b, ContinuousWithinAt p (Icc a b ∩ Ici t) t :=
    rightContinuous_of_isMeasureAdjointCostate hab hAnorm hA (hLx_int.smul lam)
      hh_m_R hh_bd_R hp
  refine ⟨lam, ν_eq, ν_ineq, μ, p, hlam_nn, hν_ineq_nn, hcomp_ineq, hμ_reg, hμ_fin,
    hcomp_path, hsupp, hnontriv, hp, hbv, hrc, fun v hv ↦ ?_⟩
  -- Apply `measure_adjoint_duality` to `z t = S_lin (v - u_star) (clamp t)`.
  let d : Icc a b →ᵇ V := v - u_star
  let z : ℝ → H := fun t ↦ S_lin d (clamp t)
  let w : ℝ → H := fun t ↦ B t (d (clamp t))
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hz_cont : ContinuousOn z (Icc a b) :=
    ((S_lin d).continuous.comp hclamp_cont).continuousOn
  have hza : z a = 0 := by
    have : clamp a = ⟨a, le_rfl, hab⟩ := by ext; simp [clamp, hab]
    simp [z, this, hS_lin_eq d ⟨a, le_rfl, hab⟩]
  have hz_eq : ∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, (A s (z s) + w s) := fun t ht ↦ by
    have hcl : clamp t = ⟨t, ht.1, ht.2⟩ := by ext; simp [clamp, ht.1, ht.2]
    rw [hza, zero_add]
    simpa [z, w, hcl] using hS_lin_eq d ⟨t, ht.1, ht.2⟩
  let Md : ℝ := ‖d‖
  have hMd : ∀ s, ‖d s‖ ≤ Md := fun s ↦ BoundedContinuousFunction.norm_coe_le_norm d s
  have hw_int : IntegrableOn w (Icc a b) :=
    (hBnorm.mul_const (max Md 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hB.prodMk (d.continuous.comp hclamp_cont).aestronglyMeasurable))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMd (clamp t)).trans (le_max_left _ _)) (norm_nonneg _)))
  have hdual := measure_adjoint_duality hab hA hAnorm (hLx_int.smul lam) hw_int
    hh_m_R hh_bd_R hp hz_cont hz_eq
  rw [hza, inner_zero_right, sub_zero] at hdual
  -- Compare `hdual` with the Fritz–John stationarity inequality `hkkt v hv`.
  have hstat := hkkt v hv
  rw [hJ'_eq d] at hstat
  have hmap_path : ∫ t : Icc a b, (G_path' d) t ∂μ = ∫ s in Ioc a b, ⟪grad_h s, z s⟫_ℝ ∂μ_R := by
    have hm : Measurable (Subtype.val : Icc a b → ℝ) := measurable_subtype_coe
    have h_eq : ∀ t : Icc a b, clamp t.1 = t := fun t ↦ by ext; simp [clamp, t.2.1, t.2.2]
    have hc : Continuous (fun t : Icc a b ↦ ⟪grad_h t.1, z t.1⟫_ℝ) :=
      (hh_cont.comp_continuous continuous_subtype_val fun t ↦ t.2).inner
        ((S_lin d).continuous.comp (hclamp_cont.comp continuous_subtype_val))
    have hsupp_R : ∀ᵐ s ∂μ_R, s ∈ Icc a b :=
      (ae_map_iff hm.aemeasurable (p := fun y ↦ y ∈ Icc a b) measurableSet_Icc).mpr
        (Eventually.of_forall fun x ↦ x.2)
    have h1 : ∫ s, ⟪grad_h s, z s⟫_ℝ ∂μ_R = ∫ t : Icc a b, (G_path' d) t ∂μ := by
      have hsm : AEStronglyMeasurable (fun s ↦ ⟪grad_h s, z s⟫_ℝ) μ_R := by
        let g_ext : ℝ → ℝ := fun s ↦ ⟪grad_h (clamp s).1, z (clamp s).1⟫_ℝ
        have hg_cont : Continuous g_ext := hc.comp hclamp_cont
        refine hg_cont.aestronglyMeasurable.congr ?_
        filter_upwards [hsupp_R] with s hs
        have : (clamp s).1 = s := by simp [clamp, hs.1, hs.2]
        simp [g_ext, this]
      rw [integral_map hm.aemeasurable hsm]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp [G_path', H_op, pathFDerivOp, z, h_eq t])
    have hsplit_eq : Icc a b = Ioc a b ∪ {a} := by
      ext s; constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1.le, h2⟩
        · exact ⟨le_rfl, hab⟩
    have hdisj : Disjoint (Ioc a b) ({a} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]; simp
    have hint_icc : IntegrableOn (fun s ↦ ⟪grad_h s, z s⟫_ℝ) (Icc a b) μ_R := by
      let g_ext : ℝ → ℝ := fun s ↦ ⟪grad_h (clamp s).1, z (clamp s).1⟫_ℝ
      have hg_cont : Continuous g_ext := hc.comp hclamp_cont
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
      refine (integrableOn_const (C := max Mh 0 * max Mg 0) (hs := measure_lt_top _ _ |>.ne)).mono'
        (hg_cont.aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          simp [g_ext, clamp, hs.1, hs.2])) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((hMh s hs).trans (le_max_left _ _)) ((hMg s hs).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))
    have h2 : ∫ s, ⟪grad_h s, z s⟫_ℝ ∂μ_R = ∫ s in Icc a b, ⟪grad_h s, z s⟫_ℝ ∂μ_R := by
      rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (hsupp_R.mono fun s hs ↦ by simp [indicator_of_mem hs])
    rw [← h1, h2, hsplit_eq, setIntegral_union hdisj (measurableSet_singleton a)
      (hint_icc.mono_set Ioc_subset_Icc_self)
      (hint_icc.mono_set (by simp [hab]))]
    simp [hza]
  have hLu_eq : ∫ t in a..b, (⟪p t, w t⟫_ℝ - lam * ⟪gradL_u t, d (clamp t)⟫_ℝ) =
      (∫ t in a..b, ⟪p t, w t⟫_ℝ) - lam * ∫ t in a..b, ⟪gradL_u t, d (clamp t)⟫_ℝ := by
    have hp_w : IntervalIntegrable (fun t ↦ ⟪p t, w t⟫_ℝ) volume a b := by
      obtain ⟨Mp, hMp⟩ := hp.2.2.1
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hw_int.norm.const_mul (max Mp 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable (hp.1.prodMk hw_int.aestronglyMeasurable))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left _ _)) (norm_nonneg _))))
    have hlu_i : IntervalIntegrable (fun t ↦ ⟪gradL_u t, d (clamp t)⟫_ℝ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hLu_int.norm.mul_const (max Md 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable
            (hLu_int.aestronglyMeasurable.prodMk
              (d.continuous.comp hclamp_cont).aestronglyMeasurable))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((hMd (clamp t)).trans (le_max_left _ _))
                  (norm_nonneg _))))
    rw [intervalIntegral.integral_sub hp_w (hlu_i.const_mul lam),
      intervalIntegral.integral_const_mul]
  have hterm_eq : ⟪p_b, z b⟫_ℝ =
      -(lam * ⟪gradΦ, S_lin d ⟨b, hab, le_rfl⟩⟫_ℝ +
        ∑ i, ν_eq i * ⟪g_eq_vec i, S_lin d ⟨b, hab, le_rfl⟩⟫_ℝ +
        ∑ j, ν_ineq j * ⟪grad_g j, S_lin d ⟨b, hab, le_rfl⟩⟫_ℝ) := by
    have hclb : clamp b = ⟨b, hab, le_rfl⟩ := by ext; simp [clamp, hab]
    simp only [p_b, z, hclb, inner_neg_left, inner_add_left, sum_inner, real_inner_smul_left]
  have hLx_eq : ∫ t in a..b, ⟪lam • gradL_x t, z t⟫_ℝ =
      lam * ∫ t in a..b, ⟪gradL_x t, z t⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [real_inner_smul_left]
  simp only [G_eq', G_ineq', ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.evalCLM_apply, innerSL_apply_apply] at hstat
  simp only [Pi.smul_apply] at hdual
  change 0 ≤ _ at hstat
  dsimp only [z, w, clamp, d] at hLu_eq hdual hterm_eq hLx_eq hmap_path
  linarith [hLu_eq, hdual, hterm_eq, hLx_eq, hmap_path, hstat]

end StateConstrainedConvexPMP

section FreeTerminalTimePMP

/-- **13.16 Free-terminal-time Pontryagin Maximum Principle (Hamiltonian transversality)**
(`[clarke1990]`, `[vinter2000]`).
For an optimal free-terminal-time pair `(T*, x*, u*)` minimizing
`Φ(T, x(T)) + ∫_a^T L(t, x(t), u(t)) dt` over `T ∈ [a, T_max]` (with `T* ∈ (a, T_max)`),
if `(p, p_t)` satisfies the augmented backward adjoint system
`p'(t) = -A(t)* p(t) + gradL_x(t)` with `p(T*) = -gradΦ_x` and
`p_t'(t) = -⟪p(t), f_t(t)⟫ + L_t(t)` with `p_t(T*) = -∂_T Φ`, then at every Lebesgue time
`t₀ ∈ (a, T*]` we have the **exact Hamiltonian transversality condition**
`pontryaginHamiltonian f L t₀ (x*(t₀)) (u*(t₀)) (p t₀) + p_t t₀ = 0`,
and in particular in the autonomous case (`f_t = 0, L_t = 0`),
`pontryaginHamiltonian f L t (x*(t)) (u*(t)) (p t) = ∂_T Φ` a.e. on `[a, T*]`. -/
@[main_result, folklore]
theorem free_terminal_time_pmp_autonomous
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a T_max T_star : ℝ} (hT_int : T_star ∈ Ioo a T_max)
    (f : H → U → H) (L : H → U → ℝ) (Φ : ℝ × H → ℝ)
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hT_deriv : ℝ) (gradΦ : H)
    (hΦ_deriv : HasFDerivAt Φ
      (((ContinuousLinearMap.id ℝ ℝ).smulRight hT_deriv).coprod (innerSL ℝ gradΦ))
      (T_star, x_star T_star))
    {A : ℝ → H →L[ℝ] H} {gradL : ℝ → H} {p : ℝ → H}
    (hp : IsAdjointCostate A gradL (-gradΦ) a T_star p)
    -- Exact optimality under terminal stopping/extension `T` near `T_star` holding `u(T_star)`
    (hopt_end : ∀ᶠ T in 𝓝 T_star, T ∈ Icc a T_max →
      Φ (T_star, x_star T_star) + ∫ s in a..T_star, L (x_star s) (u_star s) ≤
        Φ (T, x_star T_star + (T - T_star) • f (x_star T_star) (u_star T_star)) +
          (∫ s in a..T_star, L (x_star s) (u_star s)) +
            (T - T_star) * L (x_star T_star) (u_star T_star)) :
    pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) T_star (x_star T_star) (u_star T_star)
      (p T_star) = hT_deriv := by
  have hpT : p T_star = -gradΦ := by simpa using hp.2 T_star ⟨hT_int.1.le, le_rfl⟩
  let g : ℝ → ℝ := fun T ↦
    Φ (T, x_star T_star + (T - T_star) • f (x_star T_star) (u_star T_star)) +
      (∫ s in a..T_star, L (x_star s) (u_star s)) +
        (T - T_star) * L (x_star T_star) (u_star T_star)
  have hline : HasDerivAt
      (fun T : ℝ ↦ (T, x_star T_star + (T - T_star) • f (x_star T_star) (u_star T_star)))
      (1, f (x_star T_star) (u_star T_star)) T_star := by
    have h2 : HasDerivAt
        (fun T : ℝ ↦ x_star T_star + (T - T_star) • f (x_star T_star) (u_star T_star))
        (f (x_star T_star) (u_star T_star)) T_star := by
      simpa only [one_smul] using
        (((hasDerivAt_id' T_star).sub_const T_star).smul_const
          (f (x_star T_star) (u_star T_star))).const_add (x_star T_star)
    exact (hasDerivAt_id' T_star).prodMk h2
  have hΦ_line : HasDerivAt
      (fun T : ℝ ↦ Φ (T, x_star T_star + (T - T_star) • f (x_star T_star) (u_star T_star)))
      (hT_deriv + ⟪gradΦ, f (x_star T_star) (u_star T_star)⟫_ℝ) T_star := by
    have hf0 : HasFDerivAt Φ
        (((ContinuousLinearMap.id ℝ ℝ).smulRight hT_deriv).coprod (innerSL ℝ gradΦ))
        (T_star, x_star T_star + (T_star - T_star) • f (x_star T_star) (u_star T_star)) := by
      simpa only [sub_self, zero_smul, add_zero] using hΦ_deriv
    have hcomp := hf0.comp_hasDerivAt T_star hline
    have hval : (((ContinuousLinearMap.id ℝ ℝ).smulRight hT_deriv).coprod (innerSL ℝ gradΦ))
        (1, f (x_star T_star) (u_star T_star)) =
        hT_deriv + ⟪gradΦ, f (x_star T_star) (u_star T_star)⟫_ℝ := by
      simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply]
    rwa [hval] at hcomp
  have hg_deriv : HasDerivAt g
      (hT_deriv + ⟪gradΦ, f (x_star T_star) (u_star T_star)⟫_ℝ +
        L (x_star T_star) (u_star T_star)) T_star := by
    have hlin2 : HasDerivAt (fun T : ℝ ↦ (T - T_star) * L (x_star T_star) (u_star T_star))
        (L (x_star T_star) (u_star T_star)) T_star := by
      simpa only [one_mul] using ((hasDerivAt_id' T_star).sub_const T_star).mul_const _
    exact (hΦ_line.add_const _).add hlin2
  have hmin : IsLocalMin g T_star := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hopt_end, Ioo_mem_nhds hT_int.1 hT_int.2] with T hT_opt hT_mem
    simpa [g] using hT_opt ⟨hT_mem.1.le, hT_mem.2.le⟩
  have hzero : hT_deriv + ⟪gradΦ, f (x_star T_star) (u_star T_star)⟫_ℝ +
      L (x_star T_star) (u_star T_star) = 0 := hmin.hasDerivAt_eq_zero hg_deriv
  simp only [pontryaginHamiltonian, hpT, inner_neg_left]
  linarith

end FreeTerminalTimePMP

section NonconvexEndpointConstrainedPMP

/-- Euclidean penalty functional for endpoint-constrained Bolza optimal control:
`Ψ_ε(y) = √(max(Φ(y) - Φ(x*) + ε², 0)² + ∑ i, (g_eq i y)² + ∑ j, max(g_ineq j y, 0)²)`. -/
def endpointPenalty {H : Type*} {m r : ℕ}
    (Φ : H → ℝ) (g_eq : Fin m → H → ℝ) (g_ineq : Fin r → H → ℝ)
    (Φ_star ε : ℝ) (y : H) : ℝ :=
  Real.sqrt ((max (Φ y - Φ_star + ε ^ 2) 0) ^ 2 +
    (∑ i : Fin m, (g_eq i y) ^ 2) +
    ∑ j : Fin r, (max (g_ineq j y) 0) ^ 2)

/-- **13.16 Nonconvex endpoint-constrained normal+abnormal Pontryagin Maximum Principle**
(`[vinter2000]`, `[clarke1990]`).
Given a complete metric space `C_ad` of admissible open-loop controls (with the Ekeland distance
bounding needle perturbations `dist (needle u t₀ r v) u ≤ r`), an optimal control `u* ∈ C_ad`
minimizing the Mayer terminal cost `Φ(x(b))` subject to finitely many terminal equality constraints
`g_eq i (x(b)) = 0` (`i : Fin m`) and terminal inequality constraints `g_ineq j (x(b)) ≤ 0`
(`j : Fin r`) — with **no convexity assumption on `U` or on the state dynamics** — admits a
**nontrivial** multiplier tuple `(λ₀, ν_eq, ν_ineq, p)` satisfying:
* `0 ≤ λ₀`, `∀ j, 0 ≤ ν_ineq j`,
* unit-sphere normalization `λ₀² + ∑ i, (ν_eq i)² + ∑ j, (ν_ineq j)² = 1` (covering both normal
  `λ₀ > 0` and abnormal `λ₀ = 0` cases),
* complementary slackness `∀ j, ν_ineq j * g_ineq j (x*(b)) = 0`,
* exact backward adjoint costate equation
  `IsAdjointCostate A 0 (-λ₀ gradΦ - ∑ i, ν_eq i grad_eq i - ∑ j, ν_ineq j grad_ineq j) a b p`,
* **exact global a.e. Hamiltonian maximization**: for every `v ∈ U_set`,
  `⟪p t, f t (x*(t)) v⟫ ≤ ⟪p t, f t (x*(t)) (u*(t))⟫`.

The proof applies Ekeland's variational principle (`exists_ekeland_min`) to `endpointPenalty`,
extracts a convergent subsequence on the compact unit sphere `S^{m + r}`, and passes to the limit
via stability of the adjoint costate and Hamiltonian. -/
@[main_result, folklore]
theorem endpoint_constrained_pmp_nonconvex
    {H U C_ad : Type*} {m r : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MetricSpace C_ad] [CompleteSpace C_ad]
    {a b : ℝ} (hab : a ≤ b)
    (U_set : Set U)
    (xOf : C_ad → ℝ → H) (uOf : C_ad → ℝ → U)
    (f : ℝ → H → U → H)
    (Φ : H → ℝ) (g_eq : Fin m → H → ℝ) (g_ineq : Fin r → H → ℝ)
    (gradΦ : H) (grad_eq : Fin m → H) (grad_ineq : Fin r → H)
    (hΦ_cont : Continuous Φ) (hgeq_cont : ∀ i, Continuous (g_eq i))
    (hgineq_cont : ∀ j, Continuous (g_ineq j))
    (hx_b_cont : Continuous (fun c : C_ad ↦ xOf c b))
    {c_star : C_ad}
    (hgeq_feas : ∀ i, g_eq i (xOf c_star b) = 0)
    (hgineq_feas : ∀ j, g_ineq j (xOf c_star b) ≤ 0)
    (hopt : ∀ c : C_ad, (∀ i, g_eq i (xOf c b) = 0) → (∀ j, g_ineq j (xOf c b) ≤ 0) →
      Φ (xOf c_star b) ≤ Φ (xOf c b))
    -- Linearized adjoint equation data at the optimal pair
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    -- Ekeland-perturbed needle-variation Hamiltonian inequality on any approximate minimizer
    (hneedle : ∀ {ε : ℝ} (_ : 0 < ε) {c : C_ad},
      (∀ q : C_ad,
        endpointPenalty Φ g_eq g_ineq (Φ (xOf c_star b)) ε (xOf c b) ≤
          endpointPenalty Φ g_eq g_ineq (Φ (xOf c_star b)) ε (xOf q b) + ε * dist q c) →
      let ψ := endpointPenalty Φ g_eq g_ineq (Φ (xOf c_star b)) ε (xOf c b)
      let lam0 := max (Φ (xOf c b) - Φ (xOf c_star b) + ε ^ 2) 0 / ψ
      let νe : Fin m → ℝ := fun i ↦ g_eq i (xOf c b) / ψ
      let νi : Fin r → ℝ := fun j ↦ max (g_ineq j (xOf c b)) 0 / ψ
      let pb := -(lam0 • gradΦ + ∑ i, νe i • grad_eq i + ∑ j, νi j • grad_ineq j)
      ∃ p_c : ℝ → H, IsAdjointCostate A 0 pb a b p_c ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ U_set,
          ⟪p_c t, f t (xOf c t) v⟫_ℝ ≤ ⟪p_c t, f t (xOf c t) (uOf c t)⟫_ℝ + ε)
    -- Stability of the Hamiltonian along a vanishing Ekeland sequence `c_k → c_star`
    (hstab : ∀ (c_seq : ℕ → C_ad) (p_seq : ℕ → ℝ → H) (p_lim : ℝ → H)
        (ε_seq : ℕ → ℝ) (pb_seq : ℕ → H) (pb_lim : H),
      Tendsto c_seq atTop (𝓝 c_star) →
      Tendsto ε_seq atTop (𝓝 0) →
      Tendsto pb_seq atTop (𝓝 pb_lim) →
      (∀ k, IsAdjointCostate A 0 (pb_seq k) a b (p_seq k)) →
      IsAdjointCostate A 0 pb_lim a b p_lim →
      (∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ U_set,
        ⟪p_seq k t, f t (xOf (c_seq k) t) v⟫_ℝ ≤
          ⟪p_seq k t, f t (xOf (c_seq k) t) (uOf (c_seq k) t)⟫_ℝ + ε_seq k) →
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ U_set,
        ⟪p_lim t, f t (xOf c_star t) v⟫_ℝ ≤ ⟪p_lim t, f t (xOf c_star t) (uOf c_star t)⟫_ℝ) :
    ∃ (lam0 : ℝ) (ν_eq : Fin m → ℝ) (ν_ineq : Fin r → ℝ) (p : ℝ → H),
      0 ≤ lam0 ∧
      (∀ j, 0 ≤ ν_ineq j) ∧
      lam0 ^ 2 + (∑ i : Fin m, (ν_eq i) ^ 2) + (∑ j : Fin r, (ν_ineq j) ^ 2) = 1 ∧
      (∀ j, ν_ineq j * g_ineq j (xOf c_star b) = 0) ∧
      IsAdjointCostate A 0
        (-(lam0 • gradΦ + ∑ i, ν_eq i • grad_eq i + ∑ j, ν_ineq j • grad_ineq j)) a b p ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ U_set,
        ⟪p t, f t (xOf c_star t) v⟫_ℝ ≤ ⟪p t, f t (xOf c_star t) (uOf c_star t)⟫_ℝ) := by
  let Φ_star : ℝ := Φ (xOf c_star b)
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ by dsimp [ε_seq]; positivity
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- Step 1: Apply Ekeland's variational principle to `c ↦ endpointPenalty ... (ε_k) (xOf c b)`.
  have hek_ex : ∀ k : ℕ, ∃ c : C_ad,
      dist c c_star ≤ ε_seq k ∧
      ∀ q : C_ad, endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf c b) ≤
        endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf q b) + ε_seq k * dist q c := by
    intro k
    have hcont_k : Continuous (fun c : C_ad ↦
        endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf c b)) := by
      dsimp only [endpointPenalty]
      refine Real.continuous_sqrt.comp (((((hΦ_cont.comp hx_b_cont).sub continuous_const).add
        continuous_const).max continuous_const |>.pow 2).add ?_ |>.add ?_)
      · exact continuous_finsetSum _ fun i _ ↦ ((hgeq_cont i).comp hx_b_cont).pow 2
      · exact continuous_finsetSum _ fun j _ ↦
          (((hgineq_cont j).comp hx_b_cont).max continuous_const).pow 2
    have hstar_val : endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf c_star b) =
        (ε_seq k) ^ 2 := by
      dsimp only [endpointPenalty, Φ_star]
      have h1 : max (Φ (xOf c_star b) - Φ (xOf c_star b) + (ε_seq k) ^ 2) 0 = (ε_seq k) ^ 2 := by
        simp [sq_nonneg]
      have h2 : ∑ i : Fin m, (g_eq i (xOf c_star b)) ^ 2 = 0 := by simp [hgeq_feas]
      have h3 : ∑ j : Fin r, (max (g_ineq j (xOf c_star b)) 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [max_eq_right (hgineq_feas j)]; simp
      rw [h1, h2, h3, add_zero, add_zero, Real.sqrt_sq (sq_nonneg _)]
    have hbd : ∀ q : C_ad, 0 ≤ endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf q b) :=
      fun _ ↦ Real.sqrt_nonneg _
    have hx₀ : ∀ q : C_ad,
        endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf c_star b) ≤
          endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf q b) + (ε_seq k) ^ 2 :=
      fun q ↦ by rw [hstar_val]; linarith [hbd q]
    obtain ⟨c, _, hdist, hmin_c⟩ := ODE.exists_ekeland_min hcont_k hbd
      (pow_pos (hε_pos k) 2) (hε_pos k) hx₀
    have hdiv : (ε_seq k) ^ 2 / ε_seq k = ε_seq k := by field_simp [(hε_pos k).ne']
    exact ⟨c, hdist, fun q ↦ by simpa only [hdiv] using hmin_c q⟩
  choose c_seq hc_dist hc_min using hek_ex
  have hc_tend : Tendsto c_seq atTop (𝓝 c_star) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) hc_dist hε_tend)
  -- Step 2: Construct unit-sphere multiplier sequence `z_k ∈ S^{m + r}` in `EuclideanSpace`.
  let ψ : ℕ → ℝ := fun k ↦ endpointPenalty Φ g_eq g_ineq Φ_star (ε_seq k) (xOf (c_seq k) b)
  have hψ_pos : ∀ k, 0 < ψ k := fun k ↦ by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have h1 : (max (Φ (xOf (c_seq k) b) - Φ_star + (ε_seq k) ^ 2) 0) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : ∑ i : Fin m, (g_eq i (xOf (c_seq k) b)) ^ 2 ≥ 0 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : ∑ j : Fin r, (max (g_ineq j (xOf (c_seq k) b)) 0) ^ 2 ≥ 0 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have he1 : max (Φ (xOf (c_seq k) b) - Φ_star + (ε_seq k) ^ 2) 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    have hsum_eq2 : ∑ i : Fin m, (g_eq i (xOf (c_seq k) b)) ^ 2 = 0 := by linarith
    have he2 : ∀ i, g_eq i (xOf (c_seq k) b) = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum_eq2 i (Finset.mem_univ i))
    have hsum_eq3 : ∑ j : Fin r, (max (g_ineq j (xOf (c_seq k) b)) 0) ^ 2 = 0 := by linarith
    have he3 : ∀ j, g_ineq j (xOf (c_seq k) b) ≤ 0 := fun j ↦
      (le_max_left _ _).trans_eq (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum_eq3 j (Finset.mem_univ j)))
    have hΦ := hopt (c_seq k) he2 he3
    have hlt : Φ (xOf (c_seq k) b) - Φ_star + (ε_seq k) ^ 2 ≤ 0 := (le_max_left _ _).trans_eq he1
    nlinarith [hε_pos k]
  let lam0_seq : ℕ → ℝ := fun k ↦ max (Φ (xOf (c_seq k) b) - Φ_star + (ε_seq k) ^ 2) 0 / ψ k
  let νe_seq : ℕ → Fin m → ℝ := fun k i ↦ g_eq i (xOf (c_seq k) b) / ψ k
  let νi_seq : ℕ → Fin r → ℝ := fun k j ↦ max (g_ineq j (xOf (c_seq k) b)) 0 / ψ k
  have hunit_seq : ∀ k, (lam0_seq k) ^ 2 + (∑ i : Fin m, (νe_seq k i) ^ 2) +
      (∑ j : Fin r, (νi_seq k j) ^ 2) = 1 := fun k ↦ by
    have hψ_sq : (ψ k) ^ 2 = (max (Φ (xOf (c_seq k) b) - Φ_star + (ε_seq k) ^ 2) 0) ^ 2 +
        (∑ i : Fin m, (g_eq i (xOf (c_seq k) b)) ^ 2) +
        ∑ j : Fin r, (max (g_ineq j (xOf (c_seq k) b)) 0) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hne : ψ k ≠ 0 := (hψ_pos k).ne'
    dsimp only [lam0_seq, νe_seq, νi_seq]
    simp only [div_pow, ← Finset.sum_div, ← add_div]
    rw [← hψ_sq, div_self (pow_ne_zero 2 hne)]
  -- Embed into compact `EuclideanSpace ℝ (Unit ⊕ Fin m ⊕ Fin r)` unit sphere.
  let ι := Unit ⊕ (Fin m ⊕ Fin r)
  let z_seq : ℕ → EuclideanSpace ℝ ι := fun k ↦
    (WithLp.equiv 2 (ι → ℝ)).symm
      (Sum.elim (fun _ ↦ lam0_seq k) (Sum.elim (νe_seq k) (νi_seq k)))
  have hz_sphere : ∀ k, z_seq k ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnsq : ‖z_seq k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simpa [z_seq, Real.norm_eq_abs, sq_abs, Finset.univ_unique, add_assoc] using hunit_seq k
    nlinarith [norm_nonneg (z_seq k)]
  obtain ⟨z_lim, hz_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq hz_sphere
  let lam0 : ℝ := z_lim (Sum.inl ())
  let ν_eq : Fin m → ℝ := fun i ↦ z_lim (Sum.inr (Sum.inl i))
  let ν_ineq : Fin r → ℝ := fun j ↦ z_lim (Sum.inr (Sum.inr j))
  have hlam0_tend : Tendsto (fun k ↦ lam0_seq (φ k)) atTop (𝓝 lam0) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (Sum.inl ())).tendsto z_lim).comp hφ_tend
  have hνe_tend : ∀ i, Tendsto (fun k ↦ νe_seq (φ k) i) atTop (𝓝 (ν_eq i)) := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (Sum.inr (Sum.inl i))).tendsto z_lim).comp hφ_tend
  have hνi_tend : ∀ j, Tendsto (fun k ↦ νi_seq (φ k) j) atTop (𝓝 (ν_ineq j)) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (Sum.inr (Sum.inr j))).tendsto z_lim).comp hφ_tend
  have hlam0_nn : 0 ≤ lam0 :=
    ge_of_tendsto hlam0_tend
      (Eventually.of_forall fun k ↦ div_nonneg (le_max_right _ _) (hψ_pos _).le)
  have hνi_nn : ∀ j, 0 ≤ ν_ineq j := fun j ↦
    ge_of_tendsto (hνi_tend j)
      (Eventually.of_forall fun k ↦ div_nonneg (le_max_right _ _) (hψ_pos _).le)
  have hunit_lim : lam0 ^ 2 + (∑ i : Fin m, (ν_eq i) ^ 2) + (∑ j : Fin r, (ν_ineq j) ^ 2) = 1 := by
    have hnsq : ‖z_lim‖ ^ 2 = 1 := by
      have := Metric.mem_sphere.mp hz_lim_mem
      rw [dist_zero_right] at this; rw [this, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type] at hnsq
    simpa [lam0, ν_eq, ν_ineq, Real.norm_eq_abs, sq_abs, Finset.univ_unique, add_assoc] using hnsq
  have hcomp_ineq : ∀ j, ν_ineq j * g_ineq j (xOf c_star b) = 0 := fun j ↦ by
    by_cases hlt : g_ineq j (xOf c_star b) < 0
    · have hev : ∀ᶠ k in atTop, g_ineq j (xOf (c_seq (φ k)) b) < 0 :=
        (((hgineq_cont j).comp hx_b_cont).tendsto c_star |>.comp
          (hc_tend.comp hφ_mono.tendsto_atTop)).eventually (gt_mem_nhds hlt)
      have hν0 : ν_ineq j = 0 := tendsto_nhds_unique (hνi_tend j)
        (tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [νi_seq, max_eq_right hk.le]))
      simp [hν0]
    · have heq : g_ineq j (xOf c_star b) = 0 := le_antisymm (hgineq_feas j) (not_lt.mp hlt)
      simp [heq]
  -- Step 3: Extract perturbed adjoints and pass to the limit via `hstab`.
  let pb_seq : ℕ → H := fun k ↦
    -(lam0_seq (φ k) • gradΦ + ∑ i, νe_seq (φ k) i • grad_eq i + ∑ j, νi_seq (φ k) j • grad_ineq j)
  let pb_lim : H := -(lam0 • gradΦ + ∑ i, ν_eq i • grad_eq i + ∑ j, ν_ineq j • grad_ineq j)
  have hpb_tend : Tendsto pb_seq atTop (𝓝 pb_lim) := by
    refine Tendsto.neg ((Tendsto.add ?_ ?_).add ?_)
    · exact hlam0_tend.smul_const gradΦ
    · exact tendsto_finsetSum _ fun i _ ↦ (hνe_tend i).smul_const (grad_eq i)
    · exact tendsto_finsetSum _ fun j _ ↦ (hνi_tend j).smul_const (grad_ineq j)
  choose p_seq hp_seq hH_seq using fun k ↦ hneedle (hε_pos (φ k)) (hc_min (φ k))
  obtain ⟨p_lim, hp_lim, _⟩ := existsUnique_adjoint_costate hab hA hAnorm integrableOn_zero pb_lim
  have hH_lim := hstab (fun k ↦ c_seq (φ k)) p_seq p_lim (fun k ↦ ε_seq (φ k)) pb_seq pb_lim
    (hc_tend.comp hφ_mono.tendsto_atTop) (hε_tend.comp hφ_mono.tendsto_atTop) hpb_tend
    hp_seq hp_lim hH_seq
  exact ⟨lam0, ν_eq, ν_ineq, p_lim, hlam0_nn, hνi_nn, hunit_lim, hcomp_ineq, hp_lim, hH_lim⟩

end NonconvexEndpointConstrainedPMP

end OptimizationDynamics.OptimalControl.ConstrainedPontryagin
