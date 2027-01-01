/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Stokes
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# 2D Stochastic Navier–Stokes Equations: Da Prato–Debussche Shift, Global Solutions & Itô Energy

This module formalizes the 2D Stochastic Navier–Stokes equations with additive trace-class
Brownian noise `du + (ν A u + B(u, u)) dt = f dt + √Q dW(t)` following the Da Prato–Debussche
pathwise shift method (Flandoli–Gatarek 1995, Da Prato–Debussche 2002, Kuksin–Shirikyan 2012;
background in [temam1997], [karatzasshreve1991], [evans2010], [yongzhou1999]):

1. **Infinite-dimensional shifted 2D Navier–Stokes (`V ↪ H`)**:
   - `IsShiftedNSCurve`: pathwise shifted evolution `v = u - z` solving
     `⟪ι (v' t), ι φ⟫ + ν ⟪v t, φ⟫ + B(v t + z t, v t + z t, φ) = f t φ`.
   - `shifted_ns_energy_eq`: exact shifted energy identity.
   - `shifted_ns_apriori_bound`: global Grönwall `L^∞_t H` energy estimate under 2D Ladyzhenskaya.
   - `shifted_ns_2d_stability` & `shifted_ns_2d_unique`: continuous dependence and pathwise
     uniqueness for 2D shifted Navier–Stokes.
   - `shifted_ns_2d_lip_shift`: explicit stability under perturbations of both initial data and
     rough additive shift `z`.
2. **Global existence & uniqueness for shifted 2D Galerkin NS (`EuclideanSpace ℝ (Fin d)`)**:
   - `radialCutoff`: globally 2-Lipschitz radial retraction onto the ball of radius `R`.
   - `global_ode_exists_of_lipschitz`: self-contained global Picard–Lindelöf existence via
     finite-step Banach contraction on `C([a, b], E)`.
   - `galerkin_shifted_ns_global_exists_unique`: unconditional global `C¹` existence and
     uniqueness for shifted 2D Galerkin Navier–Stokes for arbitrary continuous forcing `f` and
     continuous rough shift `z` (discharged via a priori energy bound + radial cutoff + first exit).
3. **Canonical Wiener-space Ornstein–Uhlenbeck stochastic convolution & 2D Stochastic NS**:
   - `ouModeReal` & `ouProcess`: pathwise Ornstein–Uhlenbeck stochastic convolution
     `z_k(t, ω) = σ_k W_t - ν λ_k σ_k ∫₀ᵗ e^{-ν λ_k (t - s)} W_s ds` satisfying the exact
     integral equation `z_k(t) + ν λ_k ∫₀ᵗ z_k(s) ds = σ_k W_t` (`ouProcess_integral_eq`).
   - `snsSol`, `snsSol_integral_eq_ae`, `snsSol_pathwise_unique_ae`: unconditional strong
     pathwise-unique solution `u = v + z` on `wienerMeasure`!
   - `sns_ito_energy_balance`: exact trace-class Itô energy dissipation balance on `wienerMeasure`
     (`E[‖u t‖²] + 2 ν E[∫₀ᵗ ∑ λ_k u_k²] = ‖u₀‖² + t * Tr(Q) + 2 E[∫₀ᵗ ⟪f, u⟫]`), proved via
     `ItoProduct.wienerItoProduct_expected_eq` with exact cancellation `⟪B(u, u), u⟫ = 0`.
-/

set_option linter.style.longFile 2200

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped InnerProductSpace NNReal Topology

namespace OptimizationDynamics.PDE.Parabolic.StochasticNavierStokes

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.Stochastic
open MathFin.FilteredIto.CommonPredictable

/-! ### 1. Infinite-Dimensional Shifted 2D Navier–Stokes (Da Prato–Debussche Decomposition) -/

section ShiftedNS

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth (`C¹`) curve `v` solving the **Da Prato–Debussche shifted 2D Navier–Stokes equation**
`v' + ν A v + B(v + z, v + z) = f` on `[0, T]` with rough continuous additive shift `z : ℝ → V`.
Setting `u := v + z` yields a solution to the additive-noise Navier–Stokes equation whenever `z`
solves the linear stochastic Stokes equation `dz + ν A z dt = √Q dW(t)`. -/
structure IsShiftedNSCurve (B : NavierStokesConvection V) (ι : V →L[ℝ] H) (ν T : ℝ)
    (f : ℝ → StrongDual ℝ V) (z v v' : ℝ → V) : Prop where
  /-- Time derivative in the pivot Hilbert space `H`. -/
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ι (v s)) (ι (v' t)) t
  /-- Continuity of `v` in `V` on `[0, T]`. -/
  cont_v : ContinuousOn v (Icc 0 T)
  /-- Continuity of `v'` in `V` on `[0, T]`. -/
  cont_v' : ContinuousOn v' (Icc 0 T)
  /-- Continuity of the forcing `f` in `V*` on `[0, T]`. -/
  cont_f : ContinuousOn f (Icc 0 T)
  /-- Continuity of the additive shift `z` in `V` on `[0, T]`. -/
  cont_z : ContinuousOn z (Icc 0 T)
  /-- Weak shifted evolutionary Navier–Stokes momentum balance on `[0, T]`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ φ : V,
    ⟪ι (v' t), ι φ⟫_ℝ + ν * ⟪v t, φ⟫_ℝ + B.form (v t + z t) (v t + z t) φ = f t φ

lemma shifted_ns_hasDerivAt_half_norm_sq {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν T : ℝ} {f : ℝ → StrongDual ℝ V} {z v v' : ℝ → V}
    (h : IsShiftedNSCurve B ι ν T f z v v') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ι (v s)‖ ^ 2) ⟪ι (v' t), ι (v t)⟫_ℝ t := by
  have hd := ((h.hasDeriv t ht).inner ℝ (h.hasDeriv t ht)).const_mul (1 / 2 : ℝ)
  have heq : (fun s ↦ (1 / 2 : ℝ) * ⟪ι (v s), ι (v s)⟫_ℝ) =
      fun s ↦ (1 / 2 : ℝ) * ‖ι (v s)‖ ^ 2 :=
    funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [real_inner_comm (ι (v t)) (ι (v' t))]; ring

lemma shifted_ns_energy_ode {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν T : ℝ} {f : ℝ → StrongDual ℝ V} {z v v' : ℝ → V}
    (h : IsShiftedNSCurve B ι ν T f z v v') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ι (v s)‖ ^ 2)
      (f t (v t) - ν * ‖v t‖ ^ 2 - B.form (v t + z t) (z t) (v t)) t := by
  have hp := h.pde t ht (v t)
  have hB : B.form (v t + z t) (v t + z t) (v t) = B.form (v t + z t) (z t) (v t) := by
    simp only [map_add, FunLike.coe_add, Pi.add_apply, B.self_zero, zero_add]
  rw [hB, real_inner_self_eq_norm_sq] at hp
  exact (shifted_ns_hasDerivAt_half_norm_sq h ht).congr_deriv (by linarith)

/-- ContinuousOn for the shifted convection energy pairing `s ↦ B(a s, b s, c s)`. -/
private lemma continuousOn_convection_comp (B : NavierStokesConvection V) {S : Set ℝ}
    {a b c : ℝ → V} (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hc : ContinuousOn c S) :
    ContinuousOn (fun s ↦ B.form (a s) (b s) (c s)) S := by
  have h1 : ContinuousOn (fun s ↦ B.form (a s)) S := B.form.continuous.comp_continuousOn ha
  have h2 : ContinuousOn (fun s ↦ B.form (a s) (b s)) S :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk hb)
  exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (h2.prodMk hc)

/-- **Exact Pathwise Shifted 2D Navier–Stokes Energy Identity:**
`(1/2) ‖ι (v t)‖_H² + ν ∫₀ᵗ ‖v s‖_V² ds = (1/2) ‖ι (v 0)‖_H² + ∫₀ᵗ (f s (v s) - B(v+z, z, v)) ds`
(see [temam1997], Chapter 3). Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Section 2 (Shifted 2D Navier–Stokes pathwise energy identity)"]
theorem shifted_ns_energy_eq {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν T : ℝ} {f : ℝ → StrongDual ℝ V} {z v v' : ℝ → V}
    (h : IsShiftedNSCurve B ι ν T f z v v') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (1 / 2 : ℝ) * ‖ι (v t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2 =
      (1 / 2 : ℝ) * ‖ι (v 0)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, (f s (v s) - B.form (v s + z s) (z s) (v s)) := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcf : ContinuousOn (fun s ↦ f s (v s)) (Icc 0 T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (h.cont_f.prodMk h.cont_v)
  have hcv : ContinuousOn (fun s ↦ ‖v s‖ ^ 2) (Icc 0 T) := (h.cont_v.norm).pow 2
  have hcB : ContinuousOn (fun s ↦ B.form (v s + z s) (z s) (v s)) (Icc 0 T) :=
    continuousOn_convection_comp B (h.cont_v.add h.cont_z) h.cont_z h.cont_v
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ (1 / 2 : ℝ) * ‖ι (v s)‖ ^ 2)
    (f' := fun s ↦ f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s))
    (fun s hs ↦ shifted_ns_energy_ode h (hsub hs))
    (((hcf.sub (continuousOn_const.mul hcv)).sub hcB).mono hsub).intervalIntegrable
  have hrew : (fun s ↦ f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s)) =
      fun s ↦ (f s (v s) - B.form (v s + z s) (z s) (v s)) - ν * ‖v s‖ ^ 2 :=
    funext fun s ↦ by ring
  have hsplit := intervalIntegral.integral_sub (μ := volume)
    (f := fun s ↦ f s (v s) - B.form (v s + z s) (z s) (v s))
    (g := fun s ↦ ν * ‖v s‖ ^ 2)
    ((hcf.sub hcB).mono hsub).intervalIntegrable
    ((continuousOn_const.mul hcv).mono hsub).intervalIntegrable
  rw [hrew, hsplit, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Global Pathwise A Priori Grönwall Bound for Shifted 2D Navier–Stokes**
(Da Prato–Debussche decomposition under 2D Ladyzhenskaya inequality):
bounds `‖ι (v t)‖_H²` globally for all `t ∈ [0, T]` purely in terms of `‖ι (v 0)‖_H²`,
`∫₀ᵗ ‖f s‖² ds`, `∫₀ᵗ ‖z s‖² ds`, and `∫₀ᵗ ‖z s‖⁴ ds` (see [temam1997], Chapter 3).
Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Section 2 (Global Grönwall energy bound for shifted 2D NS)"]
theorem shifted_ns_apriori_bound {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν C_L C_B T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {z v v' : ℝ → V}
    (h : IsShiftedNSCurve B ι ν T f z v v')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (z s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖z s‖)
    (hzz : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form (z s) (z s) w| ≤ C_B * ‖z s‖ ^ 2 * ‖w‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (v t)‖ ^ 2 ≤
      exp ((2 * C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖z s‖ ^ 2) *
        (‖ι (v 0)‖ ^ 2 +
          (2 / ν) * ∫ s in (0 : ℝ)..t, (‖f s‖ ^ 2 + C_B ^ 2 * ‖z s‖ ^ 4)) := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  let g : ℝ → ℝ := fun s ↦ (2 * C_L ^ 2 / ν) * ‖z s‖ ^ 2
  let q : ℝ → ℝ := fun s ↦ (2 / ν) * (‖f s‖ ^ 2 + C_B ^ 2 * ‖z s‖ ^ 4)
  have hcg : ContinuousOn g (Icc 0 T) := continuousOn_const.mul ((h.cont_z.norm).pow 2)
  have hcq : ContinuousOn q (Icc 0 T) :=
    continuousOn_const.mul
      (((h.cont_f.norm).pow 2).add (continuousOn_const.mul ((h.cont_z.norm).pow 4)))
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let Q : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, q r
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (g s) s := fun s hs ↦ by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hcg.mono hsub).intervalIntegrable
      ((hcg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hcg.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt Q (q s) s := fun s hs ↦ by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hcq.mono hsub).intervalIntegrable
      ((hcq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hcq.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT_nn]; exact hcg.integrableOn_Icc)).mono (by rw [uIcc_of_le hT_nn])
  have hQ_cont : ContinuousOn Q (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT_nn]; exact hcq.integrableOn_Icc)).mono (by rw [uIcc_of_le hT_nn])
  have hG_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ G s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun r _ ↦ by dsimp [g]; positivity
  let ψ : ℝ → ℝ := fun s ↦ exp (-G s) * ‖ι (v s)‖ ^ 2 - Q s
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    ((continuous_exp.comp_continuousOn hG_cont.neg).mul
      (((ι.continuous.comp_continuousOn h.cont_v).norm).pow 2)).sub hQ_cont
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have h1 : HasDerivAt (fun r ↦ ‖ι (v r)‖ ^ 2)
          (2 * (f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s))) s := by
        have hd := (shifted_ns_energy_ode h hsI).const_mul 2
        have heq : (fun r ↦ 2 * ((1 / 2 : ℝ) * ‖ι (v r)‖ ^ 2)) = fun r ↦ ‖ι (v r)‖ ^ 2 :=
          funext fun r ↦ by ring
        rw [heq] at hd; exact hd
      exact (((hG_deriv s hs).neg.exp.mul h1).sub
        (hQ_deriv s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have h1 : HasDerivAt (fun r ↦ ‖ι (v r)‖ ^ 2)
          (2 * (f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s))) s := by
        have hd := (shifted_ns_energy_ode h hsI).const_mul 2
        have heq : (fun r ↦ 2 * ((1 / 2 : ℝ) * ‖ι (v r)‖ ^ 2)) = fun r ↦ ‖ι (v r)‖ ^ 2 :=
          funext fun r ↦ by ring
        rw [heq] at hd; exact hd
      have hψd : HasDerivAt ψ
          ((-g s * exp (-G s)) * ‖ι (v s)‖ ^ 2 +
            exp (-G s) * (2 * (f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s))) -
            q s) s := by
        have he := ((hG_deriv s hs).neg.exp.mul h1).sub (hQ_deriv s hs)
        exact he.congr_deriv (by simp only [Pi.neg_apply]; ring)
      rw [hψd.deriv]
      have hB_split : B.form (v s + z s) (z s) (v s) =
          B.form (v s) (z s) (v s) + B.form (z s) (z s) (v s) := by
        simp only [map_add, FunLike.coe_add, Pi.add_apply]
      have hB1 : -B.form (v s) (z s) (v s) ≤
          (ν / 4) * ‖v s‖ ^ 2 + (C_L ^ 2 / ν) * ‖z s‖ ^ 2 * ‖ι (v s)‖ ^ 2 := by
        have hab := (neg_le_abs _).trans (hlady s hsI (v s))
        have hsq : 0 ≤ (ν * ‖v s‖ / 2 - C_L * ‖z s‖ * ‖ι (v s)‖) ^ 2 / ν := by positivity
        have hexp : (ν * ‖v s‖ / 2 - C_L * ‖z s‖ * ‖ι (v s)‖) ^ 2 / ν =
            (ν / 4) * ‖v s‖ ^ 2 - C_L * ‖ι (v s)‖ * ‖v s‖ * ‖z s‖ +
              (C_L ^ 2 / ν) * ‖z s‖ ^ 2 * ‖ι (v s)‖ ^ 2 := by
          field_simp [hν.ne']; ring
        linarith
      have hB2 : -B.form (z s) (z s) (v s) ≤
          (ν / 4) * ‖v s‖ ^ 2 + (C_B ^ 2 / ν) * ‖z s‖ ^ 4 := by
        have hab := (neg_le_abs _).trans (hzz s hsI (v s))
        have hsq : 0 ≤ (ν * ‖v s‖ / 2 - C_B * ‖z s‖ ^ 2) ^ 2 / ν := by positivity
        have hexp : (ν * ‖v s‖ / 2 - C_B * ‖z s‖ ^ 2) ^ 2 / ν =
            (ν / 4) * ‖v s‖ ^ 2 - C_B * ‖z s‖ ^ 2 * ‖v s‖ +
              (C_B ^ 2 / ν) * ‖z s‖ ^ 4 := by
          field_simp [hν.ne']; ring
        linarith
      have hf_bd : f s (v s) ≤ (ν / 4) * ‖v s‖ ^ 2 + (1 / ν) * ‖f s‖ ^ 2 := by
        have hab := (le_abs_self _).trans ((f s).le_opNorm (v s))
        have hsq : 0 ≤ (ν * ‖v s‖ / 2 - ‖f s‖) ^ 2 / ν := by positivity
        have hexp : (ν * ‖v s‖ / 2 - ‖f s‖) ^ 2 / ν =
            (ν / 4) * ‖v s‖ ^ 2 - ‖f s‖ * ‖v s‖ + (1 / ν) * ‖f s‖ ^ 2 := by
          field_simp [hν.ne']; ring
        linarith
      have hcore : 2 * (f s (v s) - ν * ‖v s‖ ^ 2 - B.form (v s + z s) (z s) (v s)) ≤
          g s * ‖ι (v s)‖ ^ 2 + q s := by
        rw [hB_split]; dsimp [g, q]
        have hv_nn : 0 ≤ ν * ‖v s‖ ^ 2 := by positivity
        have heq1 : (2 * C_L ^ 2 / ν) * ‖z s‖ ^ 2 * ‖ι (v s)‖ ^ 2 =
            2 * ((C_L ^ 2 / ν) * ‖z s‖ ^ 2 * ‖ι (v s)‖ ^ 2) := by ring
        have heq2 : (2 / ν) * (‖f s‖ ^ 2 + C_B ^ 2 * ‖z s‖ ^ 4) =
            2 * ((1 / ν) * ‖f s‖ ^ 2 + (C_B ^ 2 / ν) * ‖z s‖ ^ 4) := by ring
        linarith
      have hexp_le1 : exp (-G s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hG_nn s hsI])
      have hq_nn : 0 ≤ q s := by dsimp [q]; positivity
      have hstep1 := mul_le_mul_of_nonneg_left hcore (exp_pos (-G s)).le
      nlinarith [mul_le_mul_of_nonneg_right hexp_le1 hq_nn]
  have hle0 := hψ_anti ⟨le_rfl, hT_nn⟩ ht ht.1
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
  dsimp [ψ] at hle0
  rw [hG0, neg_zero, exp_zero, one_mul, hQ0, sub_zero] at hle0
  have h1 : exp (-G t) * ‖ι (v t)‖ ^ 2 ≤ ‖ι (v 0)‖ ^ 2 + Q t := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (G t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, one_mul] at h2
  have hG_eq : G t = (2 * C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖z s‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hQ_eq : Q t = (2 / ν) * ∫ s in (0 : ℝ)..t, (‖f s‖ ^ 2 + C_B ^ 2 * ‖z s‖ ^ 4) :=
    intervalIntegral.integral_const_mul _ _
  rwa [hG_eq, hQ_eq] at h2

/-- **2D Shifted Navier–Stokes Weak–Strong Continuous Dependence** (under 2D Ladyzhenskaya):
for any two shifted solutions `v₁, v₂` with the same forcing `f` and rough shift `z`,
`‖ι (v₁ t - v₂ t)‖_H² ≤ exp ((C_L² / (2 ν)) ∫₀ᵗ ‖v₂ s + z s‖_V² ds) * ‖ι (v₁ 0 - v₂ 0)‖_H²`
(see [temam1997], Chapter 3). Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Section 2 (2D shifted Navier–Stokes stability under Ladyzhenskaya)"]
theorem shifted_ns_2d_stability {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν C_L T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {z v₁ v₁' v₂ v₂' : ℝ → V}
    (h₁ : IsShiftedNSCurve B ι ν T f z v₁ v₁')
    (h₂ : IsShiftedNSCurve B ι ν T f z v₂ v₂')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (v₂ s + z s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖v₂ s + z s‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (v₁ t - v₂ t)‖ ^ 2 ≤
      exp ((C_L ^ 2 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖v₂ s + z s‖ ^ 2) * ‖ι (v₁ 0 - v₂ 0)‖ ^ 2 := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  let w : ℝ → V := fun s ↦ v₁ s - v₂ s
  let g : ℝ → ℝ := fun s ↦ (C_L ^ 2 / (2 * ν)) * ‖v₂ s + z s‖ ^ 2
  have hcg : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul (((h₂.cont_v.add h₂.cont_z).norm).pow 2)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (g s) s := fun s hs ↦ by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hcg.mono hsub).intervalIntegrable
      ((hcg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hcg.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT_nn]; exact hcg.integrableOn_Icc)).mono (by rw [uIcc_of_le hT_nn])
  let ψ : ℝ → ℝ := fun s ↦ exp (-G s) * ‖ι (w s)‖ ^ 2
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (continuous_exp.comp_continuousOn hG_cont.neg).mul
      (((ι.continuous.comp_continuousOn (h₁.cont_v.sub h₂.cont_v)).norm).pow 2)
  have hwd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r ↦ ‖ι (w r)‖ ^ 2) (2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ) s := fun s hs ↦ by
    have hd : HasDerivAt (fun r ↦ ι (w r)) (ι (v₁' s - v₂' s)) s := by
      have hsub := (h₁.hasDeriv s hs).sub (h₂.hasDeriv s hs)
      rw [← map_sub] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [w])
    have hin := hd.inner ℝ hd
    have heq : (fun r ↦ ⟪ι (w r), ι (w r)⟫_ℝ) = fun r ↦ ‖ι (w r)‖ ^ 2 :=
      funext fun r ↦ real_inner_self_eq_norm_sq _
    rw [heq] at hin
    refine hin.congr_deriv ?_
    rw [real_inner_comm (ι (w s)) (ι (v₁' s - v₂' s))]; ring
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hG_deriv s hs).neg.exp.mul
        (hwd s (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have hψd : HasDerivAt ψ
          ((-g s * exp (-G s)) * ‖ι (w s)‖ ^ 2 +
            exp (-G s) * (2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ)) s :=
        ((hG_deriv s hs).neg.exp.mul (hwd s hsI)).congr_deriv (by simp only [Pi.neg_apply]; ring)
      rw [hψd.deriv]
      have hp1 := h₁.pde s hsI (w s)
      have hp2 := h₂.pde s hsI (w s)
      have hdiff_B : B.form (v₁ s + z s) (v₁ s + z s) (w s) -
          B.form (v₂ s + z s) (v₂ s + z s) (w s) = B.form (w s) (v₂ s + z s) (w s) := by
        have h1 : v₁ s + z s = w s + (v₂ s + z s) := by dsimp [w]; abel
        rw [h1]
        simp only [map_add, FunLike.coe_add, Pi.add_apply, B.self_zero]
        ring
      have hinner : ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ =
          -ν * ‖w s‖ ^ 2 - B.form (w s) (v₂ s + z s) (w s) := by
        have hlin1 : ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ =
            ⟪ι (v₁' s), ι (w s)⟫_ℝ - ⟪ι (v₂' s), ι (w s)⟫_ℝ := by
          rw [map_sub, inner_sub_left]
        have hlin2 : ⟪v₁ s, w s⟫_ℝ - ⟪v₂ s, w s⟫_ℝ = ‖w s‖ ^ 2 := by
          rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq (w s)
        nlinarith
      have hB_bd : -B.form (w s) (v₂ s + z s) (w s) ≤
          ν * ‖w s‖ ^ 2 + (C_L ^ 2 / (4 * ν)) * ‖v₂ s + z s‖ ^ 2 * ‖ι (w s)‖ ^ 2 := by
        have hab := (neg_le_abs _).trans (hlady s hsI (w s))
        have hsq : 0 ≤ (2 * ν * ‖w s‖ - C_L * ‖v₂ s + z s‖ * ‖ι (w s)‖) ^ 2 / (4 * ν) := by
          positivity
        have hexp : (2 * ν * ‖w s‖ - C_L * ‖v₂ s + z s‖ * ‖ι (w s)‖) ^ 2 / (4 * ν) =
            ν * ‖w s‖ ^ 2 - C_L * ‖ι (w s)‖ * ‖w s‖ * ‖v₂ s + z s‖ +
              (C_L ^ 2 / (4 * ν)) * ‖v₂ s + z s‖ ^ 2 * ‖ι (w s)‖ ^ 2 := by
          field_simp [hν.ne']; ring
        linarith
      have hcore : 2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ ≤ g s * ‖ι (w s)‖ ^ 2 := by
        rw [hinner]; dsimp [g]
        have heq : (C_L ^ 2 / (2 * ν)) * ‖v₂ s + z s‖ ^ 2 * ‖ι (w s)‖ ^ 2 =
            2 * ((C_L ^ 2 / (4 * ν)) * ‖v₂ s + z s‖ ^ 2 * ‖ι (w s)‖ ^ 2) := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hcore (exp_pos (-G s)).le]
  have hle0 := hψ_anti ⟨le_rfl, hT_nn⟩ ht ht.1
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  dsimp [ψ] at hle0
  rw [hG0, neg_zero, exp_zero, one_mul] at hle0
  have h2 := mul_le_mul_of_nonneg_left hle0 (exp_pos (G t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, one_mul] at h2
  have hG_eq : G t = (C_L ^ 2 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖v₂ s + z s‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rwa [hG_eq] at h2

/-- **Pathwise Uniqueness for Shifted 2D Navier–Stokes**: if `ι` is injective and `v₁ 0 = v₂ 0`,
then any two shifted 2D Navier–Stokes curves with the same `(f, z)` coincide on `[0, T]`.
Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Section 2 (Pathwise uniqueness for shifted 2D Navier–Stokes)"]
theorem shifted_ns_2d_unique {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    (hι : Function.Injective ι) {ν C_L T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {z v₁ v₁' v₂ v₂' : ℝ → V}
    (h₁ : IsShiftedNSCurve B ι ν T f z v₁ v₁')
    (h₂ : IsShiftedNSCurve B ι ν T f z v₂ v₂')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (v₂ s + z s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖v₂ s + z s‖)
    (h0 : v₁ 0 = v₂ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    v₁ t = v₂ t := by
  have hst := shifted_ns_2d_stability hν h₁ h₂ hlady ht
  rw [h0, sub_self, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero] at hst
  have hnorm0 : ‖ι (v₁ t - v₂ t)‖ = 0 := by nlinarith [norm_nonneg (ι (v₁ t - v₂ t))]
  have hdiff0 : ι (v₁ t - v₂ t) = 0 := norm_eq_zero.mp hnorm0
  rw [map_sub, sub_eq_zero] at hdiff0
  exact hι hdiff0

/-- **Continuous Dependence on Both Initial Data and Rough Shift `z`** for shifted 2D NS:
if `v₁` solves with shift `z₁` and `v₂` solves with shift `z₂`, then `‖ι (v₁ t - v₂ t)‖_H²` is
controlled explicitly by `‖ι (v₁ 0 - v₂ 0)‖_H²` and `∫₀ᵗ ‖z₁ s - z₂ s‖_V² ds`.
Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Section 2 (Continuous dependence on rough shift in 2D NS)"]
theorem shifted_ns_2d_lip_shift {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν C_L T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {z₁ z₂ v₁ v₁' v₂ v₂' : ℝ → V}
    (h₁ : IsShiftedNSCurve B ι ν T f z₁ v₁ v₁')
    (h₂ : IsShiftedNSCurve B ι ν T f z₂ v₂ v₂')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (v₂ s + z₂ s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖v₂ s + z₂ s‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (v₁ t - v₂ t)‖ ^ 2 ≤
      exp ((C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖v₂ s + z₂ s‖ ^ 2) *
        (‖ι (v₁ 0 - v₂ 0)‖ ^ 2 +
          (2 * ‖B.form‖ ^ 2 / ν) *
            ∫ s in (0 : ℝ)..t, (‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖z₁ s - z₂ s‖ ^ 2) := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  let w : ℝ → V := fun s ↦ v₁ s - v₂ s
  let δz : ℝ → V := fun s ↦ z₁ s - z₂ s
  let g : ℝ → ℝ := fun s ↦ (C_L ^ 2 / ν) * ‖v₂ s + z₂ s‖ ^ 2
  let q : ℝ → ℝ := fun s ↦
    (2 * ‖B.form‖ ^ 2 / ν) * ((‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖δz s‖ ^ 2)
  have hcg : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul (((h₂.cont_v.add h₂.cont_z).norm).pow 2)
  have hcq : ContinuousOn q (Icc 0 T) :=
    continuousOn_const.mul
      ((((((h₁.cont_v.add h₁.cont_z).norm).add ((h₂.cont_v.add h₂.cont_z).norm)).pow 2).mul
        (((h₁.cont_z.sub h₂.cont_z).norm).pow 2)))
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let Q : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, q r
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (g s) s := fun s hs ↦ by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hcg.mono hsub).intervalIntegrable
      ((hcg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hcg.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt Q (q s) s := fun s hs ↦ by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hcq.mono hsub).intervalIntegrable
      ((hcq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hcq.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT_nn]; exact hcg.integrableOn_Icc)).mono (by rw [uIcc_of_le hT_nn])
  have hQ_cont : ContinuousOn Q (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT_nn]; exact hcq.integrableOn_Icc)).mono (by rw [uIcc_of_le hT_nn])
  have hG_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ G s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun r _ ↦ by dsimp [g]; positivity
  let ψ : ℝ → ℝ := fun s ↦ exp (-G s) * ‖ι (w s)‖ ^ 2 - Q s
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    ((continuous_exp.comp_continuousOn hG_cont.neg).mul
      (((ι.continuous.comp_continuousOn (h₁.cont_v.sub h₂.cont_v)).norm).pow 2)).sub hQ_cont
  have hwd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r ↦ ‖ι (w r)‖ ^ 2) (2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ) s := fun s hs ↦ by
    have hd : HasDerivAt (fun r ↦ ι (w r)) (ι (v₁' s - v₂' s)) s := by
      have hsub := (h₁.hasDeriv s hs).sub (h₂.hasDeriv s hs)
      rw [← map_sub] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [w])
    have hin := hd.inner ℝ hd
    have heq : (fun r ↦ ⟪ι (w r), ι (w r)⟫_ℝ) = fun r ↦ ‖ι (w r)‖ ^ 2 :=
      funext fun r ↦ real_inner_self_eq_norm_sq _
    rw [heq] at hin
    refine hin.congr_deriv ?_
    rw [real_inner_comm (ι (w s)) (ι (v₁' s - v₂' s))]; ring
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hG_deriv s hs).neg.exp.mul (hwd s (Ioo_subset_Icc_self hs))).sub
        (hQ_deriv s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have hψd : HasDerivAt ψ
          ((-g s * exp (-G s)) * ‖ι (w s)‖ ^ 2 +
            exp (-G s) * (2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ) - q s) s :=
        (((hG_deriv s hs).neg.exp.mul (hwd s hsI)).sub (hQ_deriv s hs)).congr_deriv
          (by simp only [Pi.neg_apply]; ring)
      rw [hψd.deriv]
      have hp1 := h₁.pde s hsI (w s)
      have hp2 := h₂.pde s hsI (w s)
      have hdiff_B : B.form (v₁ s + z₁ s) (v₁ s + z₁ s) (w s) -
          B.form (v₂ s + z₂ s) (v₂ s + z₂ s) (w s) =
          B.form (w s) (v₂ s + z₂ s) (w s) + B.form (δz s) (v₂ s + z₂ s) (w s) +
          B.form (v₁ s + z₁ s) (δz s) (w s) := by
        have h1 : v₁ s + z₁ s = (w s + δz s) + (v₂ s + z₂ s) := by dsimp [w, δz]; abel
        have h2 : B.form (v₁ s + z₁ s) (v₁ s + z₁ s) (w s) -
            B.form (v₁ s + z₁ s) (v₂ s + z₂ s) (w s) =
            B.form (v₁ s + z₁ s) (δz s) (w s) := by
          have hlin : B.form (v₁ s + z₁ s) ((v₁ s + z₁ s) - (v₂ s + z₂ s)) (w s) =
              B.form (v₁ s + z₁ s) (v₁ s + z₁ s) (w s) -
              B.form (v₁ s + z₁ s) (v₂ s + z₂ s) (w s) := by
            simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
          rw [← hlin, show (v₁ s + z₁ s) - (v₂ s + z₂ s) = w s + δz s by dsimp [w, δz]; abel]
          simp only [map_add, FunLike.coe_add, Pi.add_apply, B.self_zero, zero_add]
        have h3 : B.form (v₁ s + z₁ s) (v₂ s + z₂ s) (w s) -
            B.form (v₂ s + z₂ s) (v₂ s + z₂ s) (w s) =
            B.form (w s) (v₂ s + z₂ s) (w s) + B.form (δz s) (v₂ s + z₂ s) (w s) := by
          rw [h1]
          simp only [map_add, FunLike.coe_add, Pi.add_apply]
          ring
        linarith
      have hinner : ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ =
          -ν * ‖w s‖ ^ 2 - (B.form (w s) (v₂ s + z₂ s) (w s) +
            B.form (δz s) (v₂ s + z₂ s) (w s) + B.form (v₁ s + z₁ s) (δz s) (w s)) := by
        have hlin1 : ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ =
            ⟪ι (v₁' s), ι (w s)⟫_ℝ - ⟪ι (v₂' s), ι (w s)⟫_ℝ := by
          rw [map_sub, inner_sub_left]
        have hlin2 : ⟪v₁ s, w s⟫_ℝ - ⟪v₂ s, w s⟫_ℝ = ‖w s‖ ^ 2 := by
          rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq (w s)
        nlinarith
      have hB1 : -B.form (w s) (v₂ s + z₂ s) (w s) ≤
          (ν / 2) * ‖w s‖ ^ 2 + (C_L ^ 2 / (2 * ν)) * ‖v₂ s + z₂ s‖ ^ 2 * ‖ι (w s)‖ ^ 2 := by
        have hab := (neg_le_abs _).trans (hlady s hsI (w s))
        have hsq : 0 ≤ (ν * ‖w s‖ - C_L * ‖v₂ s + z₂ s‖ * ‖ι (w s)‖) ^ 2 / (2 * ν) := by
          positivity
        have hexp : (ν * ‖w s‖ - C_L * ‖v₂ s + z₂ s‖ * ‖ι (w s)‖) ^ 2 / (2 * ν) =
            (ν / 2) * ‖w s‖ ^ 2 - C_L * ‖ι (w s)‖ * ‖w s‖ * ‖v₂ s + z₂ s‖ +
              (C_L ^ 2 / (2 * ν)) * ‖v₂ s + z₂ s‖ ^ 2 * ‖ι (w s)‖ ^ 2 := by
          field_simp [hν.ne']; ring
        linarith
      have hB23 : -(B.form (δz s) (v₂ s + z₂ s) (w s) + B.form (v₁ s + z₁ s) (δz s) (w s)) ≤
          (ν / 2) * ‖w s‖ ^ 2 +
            (‖B.form‖ ^ 2 / ν) * ((‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖δz s‖ ^ 2) := by
        have ha1 := (neg_le_abs _).trans (B.norm_apply_le (δz s) (v₂ s + z₂ s) (w s))
        have ha2 := (neg_le_abs _).trans (B.norm_apply_le (v₁ s + z₁ s) (δz s) (w s))
        set M : ℝ := ‖B.form‖ * (‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) * ‖δz s‖
        have hsum : -(B.form (δz s) (v₂ s + z₂ s) (w s) + B.form (v₁ s + z₁ s) (δz s) (w s)) ≤
            M * ‖w s‖ := by dsimp [M]; linarith
        have hsq : 0 ≤ (ν * ‖w s‖ - M) ^ 2 / (2 * ν) := by positivity
        have hexp : (ν * ‖w s‖ - M) ^ 2 / (2 * ν) =
            (ν / 2) * ‖w s‖ ^ 2 - M * ‖w s‖ + M ^ 2 / (2 * ν) := by
          field_simp [hν.ne']; ring
        have hM2 : M ^ 2 / (2 * ν) ≤
            (‖B.form‖ ^ 2 / ν) * ((‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖δz s‖ ^ 2) := by
          dsimp [M]; field_simp [hν.ne']
          nlinarith [sq_nonneg (‖B.form‖ * (‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) * ‖δz s‖)]
        linarith
      have hcore : 2 * ⟪ι (v₁' s - v₂' s), ι (w s)⟫_ℝ ≤ g s * ‖ι (w s)‖ ^ 2 + q s := by
        rw [hinner]; dsimp [g, q]
        have he1 : (C_L ^ 2 / ν) * ‖v₂ s + z₂ s‖ ^ 2 * ‖ι (w s)‖ ^ 2 =
            2 * ((C_L ^ 2 / (2 * ν)) * ‖v₂ s + z₂ s‖ ^ 2 * ‖ι (w s)‖ ^ 2) := by ring
        have he2 : (2 * ‖B.form‖ ^ 2 / ν) * ((‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖δz s‖ ^ 2) =
            2 * ((‖B.form‖ ^ 2 / ν) * ((‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖δz s‖ ^ 2)) := by
          ring
        linarith
      have hexp_le1 : exp (-G s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hG_nn s hsI])
      have hq_nn : 0 ≤ q s := by dsimp [q]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hcore (exp_pos (-G s)).le,
        mul_le_mul_of_nonneg_right hexp_le1 hq_nn]
  have hle0 := hψ_anti ⟨le_rfl, hT_nn⟩ ht ht.1
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
  dsimp [ψ] at hle0
  rw [hG0, neg_zero, exp_zero, one_mul, hQ0, sub_zero] at hle0
  have h2 := mul_le_mul_of_nonneg_left (by linarith : exp (-G t) * ‖ι (w t)‖ ^ 2 ≤
    ‖ι (w 0)‖ ^ 2 + Q t) (exp_pos (G t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, one_mul] at h2
  have hG_eq : G t = (C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖v₂ s + z₂ s‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hQ_eq : Q t = (2 * ‖B.form‖ ^ 2 / ν) *
      ∫ s in (0 : ℝ)..t, (‖v₁ s + z₁ s‖ + ‖v₂ s + z₂ s‖) ^ 2 * ‖z₁ s - z₂ s‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rwa [hG_eq, hQ_eq] at h2

end ShiftedNS

/-! ### 2. Global Existence & Uniqueness for Shifted 2D Galerkin Navier–Stokes -/

section GalerkinExistence

/-- Radial retraction onto the closed ball of radius `R > 0` in any normed real space. -/
def radialCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma radialCutoff_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialCutoff R x = x := by simp [radialCutoff, hx]

lemma radialCutoff_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialCutoff R x‖ ≤ R := by
  unfold radialCutoff; split_ifs with hx
  · exact hx
  · push Not at hx
    have hxp : 0 < ‖x‖ := hR.trans_lt hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hxp.le), div_mul_cancel₀ _ hxp.ne']

/-- The radial retraction `radialCutoff R` is globally `2`-Lipschitz on any normed real space. -/
lemma radialCutoff_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖radialCutoff R x - radialCutoff R y‖ ≤ 2 * ‖x - y‖ := by
  unfold radialCutoff
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · simp only [hx, hy, ↓reduceIte]; linarith [norm_nonneg (x - y)]
  · push Not at hy
    simp only [hx, not_le_of_gt hy, ↓reduceIte]
    have hyp : 0 < ‖y‖ := hR.trans hy
    have heq : x - (R / ‖y‖) • y = (x - y) + (1 - R / ‖y‖) • y := by
      rw [sub_smul, one_smul]; abel
    rw [heq]
    have h1 : 0 ≤ 1 - R / ‖y‖ := by rw [sub_nonneg, div_le_one hyp]; exact hy.le
    calc ‖(x - y) + (1 - R / ‖y‖) • y‖
        ≤ ‖x - y‖ + ‖(1 - R / ‖y‖) • y‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖y‖ - R) := by
          rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ hyp.ne']
      _ ≤ ‖x - y‖ + (‖y‖ - ‖x‖) := by linarith
      _ ≤ ‖x - y‖ + ‖y - x‖ := by gcongr; exact norm_sub_norm_le y x
      _ = 2 * ‖x - y‖ := by rw [norm_sub_rev]; ring
  · push Not at hx
    simp only [not_le_of_gt hx, hy, ↓reduceIte]
    have hxp : 0 < ‖x‖ := hR.trans hx
    have heq : (R / ‖x‖) • x - y = (x - y) - (1 - R / ‖x‖) • x := by
      rw [sub_smul, one_smul]; abel
    rw [heq]
    have h1 : 0 ≤ 1 - R / ‖x‖ := by rw [sub_nonneg, div_le_one hxp]; exact hx.le
    calc ‖(x - y) - (1 - R / ‖x‖) • x‖
        ≤ ‖x - y‖ + ‖(1 - R / ‖x‖) • x‖ := norm_sub_le _ _
      _ = ‖x - y‖ + (‖x‖ - R) := by
          rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ hxp.ne']
      _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by linarith
      _ ≤ ‖x - y‖ + ‖x - y‖ := by gcongr; exact norm_sub_norm_le x y
      _ = 2 * ‖x - y‖ := by ring
  · push Not at hx hy
    simp only [not_le_of_gt hx, not_le_of_gt hy, ↓reduceIte]
    have hxp : 0 < ‖x‖ := hR.trans hx
    have hyp : 0 < ‖y‖ := hR.trans hy
    have heq : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    have hdiff : |R / ‖x‖ - R / ‖y‖| * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
      have h1 : R / ‖x‖ - R / ‖y‖ = (R / ‖x‖) * ((‖y‖ - ‖x‖) / ‖y‖) := by
        field_simp [hxp.ne', hyp.ne']
      rw [h1, abs_mul, abs_of_pos (div_pos hR hxp), abs_div, abs_of_pos hyp,
        mul_assoc, div_mul_cancel₀ _ hyp.ne']
    have hRx : R / ‖x‖ ≤ 1 := (div_le_one hxp).mpr hx.le
    calc ‖(R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y‖
        ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R / ‖x‖ - R / ‖y‖) • y‖ := norm_add_le _ _
      _ = (R / ‖x‖) * ‖x - y‖ + |R / ‖x‖ - R / ‖y‖| * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hxp.le), Real.norm_eq_abs]
      _ = (R / ‖x‖) * ‖x - y‖ + (R / ‖x‖) * |‖y‖ - ‖x‖| := by rw [hdiff]
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by
          have h1 : (R / ‖x‖) * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hRx (norm_nonneg _)
          have h2 : (R / ‖x‖) * |‖y‖ - ‖x‖| ≤ 1 * ‖x - y‖ :=
            (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
              (div_nonneg hR.le hxp.le)).trans (mul_le_mul_of_nonneg_right hRx (norm_nonneg _))
          linarith
      _ = 2 * ‖x - y‖ := by ring

lemma continuous_radialCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : Continuous (radialCutoff (E := E) R) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    exact radialCutoff_lipschitz hR x y).continuous

/-- Clamping projection `ℝ → Icc a b` for `a ≤ b`. -/
private def clampIcc {a b : ℝ} (hab : a ≤ b) (s : ℝ) : Icc a b :=
  ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampIcc_coe_of_mem {a b : ℝ} (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a b) :
    (clampIcc hab s : ℝ) = s := by
  dsimp [clampIcc]; rw [min_eq_right hs.2, max_eq_right hs.1]

/-- **Short-interval Picard–Lindelöf existence** on `[a, b]` with `(b - a) * L ≤ 1 / 2`, proved
via Banach's contraction mapping theorem (`ContractingWith.fixedPoint`) on `C(Icc a b, E)`. -/
private lemma local_ode_exists_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hstep : (b - a) * L ≤ 1 / 2)
    {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    (hFlip : ∀ t ∈ Icc a b, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : E) :
    ∃ u : ℝ → E, Continuous u ∧ u a = x₀ ∧
      ∀ t ∈ Icc a b, u t = x₀ + ∫ s in a..t, F s (u s) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  let Φ_fun (w : C(Icc a b, E)) (t : ℝ) : E :=
    x₀ + ∫ s in a..t, F s (w (clampIcc hab s))
  have hΦ_cont (w : C(Icc a b, E)) : Continuous (Φ_fun w) := by
    have hg : Continuous fun s : ℝ ↦ F s (w (clampIcc hab s)) :=
      hFc.comp (continuous_id.prodMk (w.continuous.comp (continuous_clampIcc hab)))
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun r₁ r₂ ↦ hg.intervalIntegrable r₁ r₂) a)
  let Φ : C(Icc a b, E) → C(Icc a b, E) := fun w ↦
    ⟨fun t ↦ Φ_fun w t, (hΦ_cont w).comp continuous_subtype_val⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hta : a ≤ (t : ℝ) := t.2.1
    have htb : (t : ℝ) ≤ b := t.2.2
    have hgu : Continuous fun s : ℝ ↦ F s (u (clampIcc hab s)) :=
      hFc.comp (continuous_id.prodMk (u.continuous.comp (continuous_clampIcc hab)))
    have hgv : Continuous fun s : ℝ ↦ F s (v (clampIcc hab s)) :=
      hFc.comp (continuous_id.prodMk (v.continuous.comp (continuous_clampIcc hab)))
    change dist (x₀ + ∫ s in a..(t : ℝ), F s (u (clampIcc hab s)))
      (x₀ + ∫ s in a..(t : ℝ), F s (v (clampIcc hab s))) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hgu.intervalIntegrable _ _) (hgv.intervalIntegrable _ _)]
    have hbd : ∀ s ∈ uIoc a (t : ℝ),
        ‖F s (u (clampIcc hab s)) - F s (v (clampIcc hab s))‖ ≤ L * dist u v := fun s hs ↦ by
      rw [uIoc_of_le hta] at hs
      have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans htb⟩
      exact (hFlip s hsI _ _).trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _) hL)
    calc ‖∫ s in a..(t : ℝ), (F s (u (clampIcc hab s)) - F s (v (clampIcc hab s)))‖
        ≤ (L * dist u v) * |(t : ℝ) - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = ((t : ℝ) - a) * L * dist u v := by rw [abs_of_nonneg (sub_nonneg.mpr hta)]; ring
      _ ≤ (b - a) * L * dist u v := by
          gcongr
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v := by
          exact mul_le_mul_of_nonneg_right (by simpa using hstep) dist_nonneg
  let uStar : C(Icc a b, E) := hcontr.fixedPoint Φ
  have hfix : Φ uStar = uStar := hcontr.fixedPoint_isFixedPt
  refine ⟨fun t ↦ uStar (clampIcc hab t), uStar.continuous.comp (continuous_clampIcc hab), ?_, ?_⟩
  · have h0 := congrArg (fun w : C(Icc a b, E) ↦ w ⟨a, le_rfl, hab⟩) hfix
    have hcl : clampIcc hab a = ⟨a, le_rfl, hab⟩ :=
      Subtype.ext (clampIcc_coe_of_mem hab ⟨le_rfl, hab⟩)
    dsimp only; rw [hcl, ← h0]; simp [Φ, Φ_fun]
  · intro t ht
    have ht' := congrArg (fun w : C(Icc a b, E) ↦ w ⟨t, ht⟩) hfix
    have hcl : clampIcc hab t = ⟨t, ht⟩ := Subtype.ext (clampIcc_coe_of_mem hab ht)
    dsimp only; rw [hcl, ← ht']; rfl

/-- **Global Picard–Lindelöf Existence** for any continuous globally Lipschitz ODE `u' = F(t, u)`
on `[0, T]`, proved unconditionally by finite-step Banach contraction on `[0, T]`. -/
theorem global_ode_exists_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    (hFlip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : E) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (F t (u t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = x₀ + ∫ s in (0 : ℝ)..t, F s (u s)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * T * L)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let h : ℝ := T / (M : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg hT hM_pos.le
  have hstep : h * L ≤ 1 / 2 := by
    dsimp [h]; rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    have : 2 * T * L < (M : ℝ) := by
      have : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      linarith
    linarith
  have hInd : ∀ k : ℕ, k ≤ M → ∃ u : ℝ → E, Continuous u ∧ u 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), u t = x₀ + ∫ s in (0 : ℝ)..t, F s (u s) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ x₀, continuous_const, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; simp
    | succ k ih =>
      intro hk
      obtain ⟨u₁, hu₁c, hu₁0, hu₁eq⟩ := ih (Nat.le_of_succ_le hk)
      let a : ℝ := (k : ℝ) * h
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hh_nn
      have hab : a ≤ b := by
        dsimp [a, b]; push_cast; nlinarith [hh_nn]
      have hb_le : b ≤ T := by
        dsimp [b, h]
        have hkM : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
        calc ((k + 1 : ℕ) : ℝ) * (T / (M : ℝ))
            ≤ (M : ℝ) * (T / (M : ℝ)) := mul_le_mul_of_nonneg_right hkM hh_nn
          _ = T := mul_div_cancel₀ T hM_pos.ne'
      have hba : b - a = h := by dsimp [a, b]; push_cast; ring
      obtain ⟨u₂, hu₂c, hu₂a, hu₂eq⟩ := local_ode_exists_of_lipschitz hab hL (hba ▸ hstep) hFc
        (fun t ht x y ↦ hFlip t ⟨ha_nn.trans ht.1, ht.2.trans hb_le⟩ x y) (u₁ a)
      let u : ℝ → E := fun t ↦ if t ≤ a then u₁ t else u₂ t
      have huc : Continuous u := by
        refine Continuous.if_le hu₁c hu₂c continuous_id continuous_const fun t ht ↦ ?_
        rw [ht, hu₂a]
      have hu0 : u 0 = x₀ := by simp [u, ha_nn, hu₁0]
      refine ⟨u, huc, hu0, fun t ht ↦ ?_⟩
      have hFu : Continuous fun s ↦ F s (u s) := hFc.comp (continuous_id.prodMk huc)
      have hFu₁ : Continuous fun s ↦ F s (u₁ s) := hFc.comp (continuous_id.prodMk hu₁c)
      have hFu₂ : Continuous fun s ↦ F s (u₂ s) := hFc.comp (continuous_id.prodMk hu₂c)
      by_cases hta : t ≤ a
      · have h1 : u t = u₁ t := by simp [u, hta]
        have hint : ∫ s in (0 : ℝ)..t, F s (u s) = ∫ s in (0 : ℝ)..t, F s (u₁ s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.1] at hs
            simp [u, hs.2.trans hta]
        rw [h1, hint]; exact hu₁eq t ⟨ht.1, hta⟩
      · push Not at hta
        have h1 : u t = u₂ t := by simp [u, not_le_of_gt hta]
        have hint1 : ∫ s in (0 : ℝ)..a, F s (u s) = ∫ s in (0 : ℝ)..a, F s (u₁ s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ha_nn] at hs
            simp [u, hs.2]
        have hint2 : ∫ s in a..t, F s (u s) = ∫ s in a..t, F s (u₂ s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hta.le] at hs
            by_cases hsa : s = a
            · subst hsa; simp [u, hu₂a]
            · simp [u, not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hsa))]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
          (b := a) (c := t) (hFu.intervalIntegrable _ _) (hFu.intervalIntegrable _ _)
        rw [h1, hu₂eq t ⟨hta.le, ht.2⟩, hu₁eq a ⟨ha_nn, le_rfl⟩, ← hint1, ← hint2,
          add_assoc, hsplit]
  obtain ⟨u, huc, hu0, hueq⟩ := hInd M le_rfl
  have hMT : (M : ℝ) * h = T := mul_div_cancel₀ T hM_pos.ne'
  rw [hMT] at hueq
  let v : ℝ → E := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, F s (u s)
  have hFu : Continuous fun s ↦ F s (u s) := hFc.comp (continuous_id.prodMk huc)
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) T, v t = u t := fun t ht ↦ (hueq t ht).symm
  refine ⟨v, continuous_const.add (intervalIntegral.continuous_primitive
      (fun r₁ r₂ ↦ hFu.intervalIntegrable r₁ r₂) 0),
    by simp [v], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (intervalIntegral.integral_hasDerivAt_right (hFu.intervalIntegrable 0 t)
      (hFu.stronglyMeasurableAtFilter volume (𝓝 t)) hFu.continuousAt).const_add x₀
    rwa [← hv_eq t ht] at hd
  · rw [hv_eq t ht, hueq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [hv_eq s ⟨hs.1, hs.2.trans ht.2⟩]

/-- Finite-dimensional `d`-mode Galerkin 2D Navier–Stokes data on `EuclideanSpace ℝ (Fin d)` with
viscosity `ν > 0`, positive Stokes eigenvalues `λ_k > 0`, and skew-symmetric trilinear convection
`B`. -/
structure GalerkinNSData (d : ℕ) where
  /-- Kinematic viscosity `ν > 0`. -/
  ν : ℝ
  /-- Positivity of viscosity. -/
  hν : 0 < ν
  /-- Positive Stokes eigenvalues `λ_k > 0` for each mode `k : Fin d`. -/
  eig : Fin d → ℝ
  /-- Positivity of every Stokes eigenvalue. -/
  heig : ∀ k : Fin d, 0 < eig k
  /-- Skew-symmetric trilinear convection form `B(u, v, w) = -B(u, w, v)`. -/
  B : NavierStokesConvection (EuclideanSpace ℝ (Fin d))

namespace GalerkinNSData

variable {d : ℕ} (D : GalerkinNSData d)

/-- Linear diagonal Stokes operator `(Aop u)_k = eig k * u_k` on `EuclideanSpace ℝ (Fin d)`. -/
def Aop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun k ↦ D.eig k * u.ofLp k
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }

lemma Aop_ofLp (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (D.Aop u).ofLp k = D.eig k * u.ofLp k := rfl

lemma inner_Aop (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪D.Aop u, v⟫_ℝ = ∑ k : Fin d, D.eig k * u.ofLp k * v.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_trivial, Aop_ofLp]; ring

lemma inner_Aop_self_nonneg (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪D.Aop u, u⟫_ℝ := by
  rw [inner_Aop]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have h1 : D.eig k * u.ofLp k * u.ofLp k = D.eig k * (u.ofLp k) ^ 2 := by ring
  rw [h1]; exact mul_nonneg (D.heig k).le (sq_nonneg _)

/-- Riesz-represented bilinear convection operator `Bop u v` satisfying
`⟪D.Bop u v, w⟫_ℝ = D.B.form u v w` and `⟪D.Bop u v, v⟫_ℝ = 0`. -/
def Bop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun k ↦ D.B.form u v (EuclideanSpace.single k 1)
          map_add' := fun v₁ v₂ ↦ by ext k; simp
          map_smul' := fun c v ↦ by ext k; simp }
      map_add' := fun u₁ u₂ ↦ by ext v k; simp
      map_smul' := fun c u ↦ by ext v k; simp }

lemma Bop_ofLp (u v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (D.Bop u v).ofLp k = D.B.form u v (EuclideanSpace.single k 1) := rfl

lemma inner_Bop (u v w : EuclideanSpace ℝ (Fin d)) :
    ⟪D.Bop u v, w⟫_ℝ = D.B.form u v w := by
  have hw : w = ∑ k : Fin d, w.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_trivial, map_smul, smul_eq_mul, Bop_ofLp]

lemma inner_Bop_self (u v : EuclideanSpace ℝ (Fin d)) : ⟪D.Bop u v, v⟫_ℝ = 0 := by
  rw [inner_Bop, D.B.self_zero]

lemma norm_Bop_le (u v : EuclideanSpace ℝ (Fin d)) :
    ‖D.Bop u v‖ ≤ ‖D.B.form‖ * ‖u‖ * ‖v‖ := by
  by_cases h0 : D.Bop u v = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖D.Bop u v‖ := norm_pos_iff.mpr h0
    have hsq : ‖D.Bop u v‖ ^ 2 ≤ (‖D.B.form‖ * ‖u‖ * ‖v‖) * ‖D.Bop u v‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_Bop]
      exact (le_abs_self _).trans (D.B.norm_apply_le u v (D.Bop u v))
    nlinarith

/-- Pathwise Grönwall a priori norm bound for any `C¹` solution of the shifted Galerkin 2D
Navier–Stokes ODE `v' = f - ν Aop v - Bop (v + z) (v + z)` on `[0, t₁]`. -/
private lemma galerkin_shifted_apriori_on {t₁ Mf Mz : ℝ} (ht₁ : 0 ≤ t₁)
    (_hMf : 0 ≤ Mf) (hMz : 0 ≤ Mz)
    {f z v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) t₁, ‖f s‖ ≤ Mf)
    (hz_bd : ∀ s ∈ Icc (0 : ℝ) t₁, ‖z s‖ ≤ Mz)
    (hv_cont : ContinuousOn v (Icc 0 t₁))
    (hode : ∀ s ∈ Icc (0 : ℝ) t₁,
      HasDerivAt v (f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s)) s) :
    ‖v t₁‖ ^ 2 ≤
      exp ((2 * ‖D.B.form‖ * Mz + 2) * t₁) *
        (‖v 0‖ ^ 2 + t₁ * (Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4)) := by
  let α : ℝ := 2 * ‖D.B.form‖ * Mz + 2
  let K : ℝ := Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let ψ : ℝ → ℝ := fun s ↦ exp (-(α * s)) * ‖v s‖ ^ 2 - K * s
  have hψ_cont : ContinuousOn ψ (Icc 0 t₁) :=
    ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((hv_cont.norm).pow 2)).sub (continuous_const.mul continuous_id).continuousOn
  have hψ_anti : AntitoneOn ψ (Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) t₁ := Ioo_subset_Icc_self hs
      have hvd : HasDerivAt (fun r ↦ ‖v r‖ ^ 2)
          (2 * ⟪f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s), v s⟫_ℝ) s := by
        have hin := (hode s hsI).inner ℝ (hode s hsI)
        have heq : (fun r ↦ ⟪v r, v r⟫_ℝ) = fun r ↦ ‖v r‖ ^ 2 :=
          funext fun r ↦ real_inner_self_eq_norm_sq _
        rw [heq] at hin
        refine hin.congr_deriv ?_; rw [real_inner_comm (v s)]; ring
      have hed : HasDerivAt (fun r ↦ exp (-(α * r))) (-α * exp (-(α * s))) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).neg.exp
      exact ((hed.mul hvd).sub
        ((hasDerivAt_id s).const_mul K)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) t₁ := Ioo_subset_Icc_self hs
      have hvd : HasDerivAt (fun r ↦ ‖v r‖ ^ 2)
          (2 * ⟪f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s), v s⟫_ℝ) s := by
        have hin := (hode s hsI).inner ℝ (hode s hsI)
        have heq : (fun r ↦ ⟪v r, v r⟫_ℝ) = fun r ↦ ‖v r‖ ^ 2 :=
          funext fun r ↦ real_inner_self_eq_norm_sq _
        rw [heq] at hin
        refine hin.congr_deriv ?_; rw [real_inner_comm (v s)]; ring
      have hed : HasDerivAt (fun r ↦ exp (-(α * r))) (-α * exp (-(α * s))) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).neg.exp
      have hψd : HasDerivAt ψ
          ((-α * exp (-(α * s))) * ‖v s‖ ^ 2 +
            exp (-(α * s)) *
              (2 * ⟪f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s), v s⟫_ℝ) - K) s :=
        ((hed.mul hvd).sub ((hasDerivAt_id s).const_mul K)).congr_deriv (by ring)
      rw [hψd.deriv]
      have hB_eq : ⟪D.Bop (v s + z s) (v s + z s), v s⟫_ℝ =
          D.B.form (v s) (z s) (v s) + D.B.form (z s) (z s) (v s) := by
        rw [inner_Bop]
        simp only [map_add, FunLike.coe_add, Pi.add_apply, D.B.self_zero, zero_add]
      have hA_nn : 0 ≤ D.ν * ⟪D.Aop (v s), v s⟫_ℝ :=
        mul_nonneg D.hν.le (D.inner_Aop_self_nonneg (v s))
      have hzf : ‖z s‖ ≤ Mz := hz_bd s hsI
      have hff : ‖f s‖ ≤ Mf := hf_bd s hsI
      have hB1 : -D.B.form (v s) (z s) (v s) ≤ ‖D.B.form‖ * Mz * ‖v s‖ ^ 2 := by
        calc -D.B.form (v s) (z s) (v s)
            ≤ |D.B.form (v s) (z s) (v s)| := neg_le_abs _
          _ ≤ ‖D.B.form‖ * ‖v s‖ * ‖z s‖ * ‖v s‖ := D.B.norm_apply_le _ _ _
          _ = ‖D.B.form‖ * ‖z s‖ * ‖v s‖ ^ 2 := by ring
          _ ≤ ‖D.B.form‖ * Mz * ‖v s‖ ^ 2 := by gcongr
      have hB2 : -D.B.form (z s) (z s) (v s) ≤
          (1 / 2 : ℝ) * ‖v s‖ ^ 2 + (1 / 2 : ℝ) * (‖D.B.form‖ ^ 2 * Mz ^ 4) := by
        have h1 : -D.B.form (z s) (z s) (v s) ≤ ‖D.B.form‖ * Mz ^ 2 * ‖v s‖ := by
          calc -D.B.form (z s) (z s) (v s)
              ≤ |D.B.form (z s) (z s) (v s)| := neg_le_abs _
            _ ≤ ‖D.B.form‖ * ‖z s‖ * ‖z s‖ * ‖v s‖ := D.B.norm_apply_le _ _ _
            _ = ‖D.B.form‖ * ‖z s‖ ^ 2 * ‖v s‖ := by ring
            _ ≤ ‖D.B.form‖ * Mz ^ 2 * ‖v s‖ := by gcongr
        nlinarith [sq_nonneg (‖v s‖ - ‖D.B.form‖ * Mz ^ 2)]
      have hfi : ⟪f s, v s⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v s‖ ^ 2 + (1 / 2 : ℝ) * Mf ^ 2 := by
        have h1 : ⟪f s, v s⟫_ℝ ≤ Mf * ‖v s‖ :=
          ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
            (mul_le_mul_of_nonneg_right hff (norm_nonneg _))
        nlinarith [sq_nonneg (‖v s‖ - Mf)]
      have hcore : 2 * ⟪f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s), v s⟫_ℝ ≤
          α * ‖v s‖ ^ 2 + K := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hB_eq]
        dsimp [α, K]; linarith
      have hexp_le1 : exp (-(α * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hsI.1, hα_nn])
      nlinarith [mul_le_mul_of_nonneg_left hcore (exp_pos (-(α * s))).le,
        mul_le_mul_of_nonneg_right hexp_le1 hK_nn]
  have hle0 := hψ_anti ⟨le_rfl, ht₁⟩ ⟨ht₁, le_rfl⟩ ht₁
  dsimp [ψ] at hle0
  rw [mul_zero, neg_zero, exp_zero, one_mul, mul_zero, sub_zero] at hle0
  have h2 := mul_le_mul_of_nonneg_left (by linarith : exp (-(α * t₁)) * ‖v t₁‖ ^ 2 ≤
    ‖v 0‖ ^ 2 + K * t₁) (exp_pos (α * t₁)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, one_mul] at h2
  simpa [α, K, mul_comm K t₁] using h2

/-- Pathwise Grönwall uniqueness for `C¹` shifted 2D Galerkin NS solutions on `[0, T]`. -/
private lemma galerkin_shifted_ns_unique
    {T Mz R₁ : ℝ} (hT : 0 ≤ T) (hMz : 0 ≤ Mz) (hR₁ : 0 ≤ R₁)
    {f z v w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖z s‖ ≤ Mz)
    (hvc : Continuous v) (hv_lt : ∀ s ∈ Icc (0 : ℝ) T, ‖v s‖ ≤ R₁)
    (hv_ode : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt v (f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s)) s)
    (hwc : ContinuousOn w (Icc 0 T)) (hwv0 : w 0 = v 0)
    (hw_ode : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt w (f s - D.ν • D.Aop (w s) - D.Bop (w s + z s) (w s + z s)) s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : w t = v t := by
  let γ : ℝ := 2 * ‖D.B.form‖ * (R₁ + Mz)
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  let φ : ℝ → ℝ := fun s ↦ exp (-(γ * s)) * ‖w s - v s‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (((hwc.sub hvc.continuousOn).norm).pow 2)
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun r ↦ w r - v r)
          (-(D.ν • D.Aop (w s - v s)) -
            (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s))) s := by
        have hsub := (hw_ode s hsI).sub (hv_ode s hsI)
        refine hsub.congr_deriv ?_; rw [map_sub, smul_sub]; abel
      have hsq : HasDerivAt (fun r ↦ ‖w r - v r‖ ^ 2)
          (2 * ⟪-(D.ν • D.Aop (w s - v s)) -
            (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s)), w s - v s⟫_ℝ) s := by
        have hin := hd.inner ℝ hd
        have heq : (fun r ↦ ⟪w r - v r, w r - v r⟫_ℝ) = fun r ↦ ‖w r - v r‖ ^ 2 :=
          funext fun r ↦ real_inner_self_eq_norm_sq _
        rw [heq] at hin
        refine hin.congr_deriv ?_; rw [real_inner_comm (w s - v s)]; ring
      have hed : HasDerivAt (fun r ↦ exp (-(γ * r))) (-γ * exp (-(γ * s))) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).neg.exp
      exact (hed.mul hsq).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun r ↦ w r - v r)
          (-(D.ν • D.Aop (w s - v s)) -
            (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s))) s := by
        have hsub := (hw_ode s hsI).sub (hv_ode s hsI)
        refine hsub.congr_deriv ?_; rw [map_sub, smul_sub]; abel
      have hsq : HasDerivAt (fun r ↦ ‖w r - v r‖ ^ 2)
          (2 * ⟪-(D.ν • D.Aop (w s - v s)) -
            (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s)), w s - v s⟫_ℝ) s := by
        have hin := hd.inner ℝ hd
        have heq : (fun r ↦ ⟪w r - v r, w r - v r⟫_ℝ) = fun r ↦ ‖w r - v r‖ ^ 2 :=
          funext fun r ↦ real_inner_self_eq_norm_sq _
        rw [heq] at hin
        refine hin.congr_deriv ?_; rw [real_inner_comm (w s - v s)]; ring
      have hed : HasDerivAt (fun r ↦ exp (-(γ * r))) (-γ * exp (-(γ * s))) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).neg.exp
      have hφd : HasDerivAt φ
          ((-γ * exp (-(γ * s))) * ‖w s - v s‖ ^ 2 +
            exp (-(γ * s)) *
              (2 * ⟪-(D.ν • D.Aop (w s - v s)) -
                (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s)),
                w s - v s⟫_ℝ)) s :=
        (hed.mul hsq).congr_deriv (by ring)
      rw [hφd.deriv]
      have hB_eq : ⟪D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s),
          w s - v s⟫_ℝ = D.B.form (w s - v s) (v s + z s) (w s - v s) := by
        rw [inner_sub_left, inner_Bop, inner_Bop]
        have h1 : w s + z s = (w s - v s) + (v s + z s) := by abel
        rw [h1]
        simp only [map_add, FunLike.coe_add, Pi.add_apply, D.B.self_zero]; ring
      have hA_nn : 0 ≤ D.ν * ⟪D.Aop (w s - v s), w s - v s⟫_ℝ :=
        mul_nonneg D.hν.le (D.inner_Aop_self_nonneg _)
      have hvz_bd : ‖v s + z s‖ ≤ R₁ + Mz :=
        (norm_add_le _ _).trans (add_le_add (hv_lt s hsI) (hz_bd s hsI))
      have hB_bd : -D.B.form (w s - v s) (v s + z s) (w s - v s) ≤
          ‖D.B.form‖ * (R₁ + Mz) * ‖w s - v s‖ ^ 2 := by
        calc -D.B.form (w s - v s) (v s + z s) (w s - v s)
            ≤ |D.B.form (w s - v s) (v s + z s) (w s - v s)| := neg_le_abs _
          _ ≤ ‖D.B.form‖ * ‖w s - v s‖ * ‖v s + z s‖ * ‖w s - v s‖ := D.B.norm_apply_le _ _ _
          _ = ‖D.B.form‖ * ‖v s + z s‖ * ‖w s - v s‖ ^ 2 := by ring
          _ ≤ ‖D.B.form‖ * (R₁ + Mz) * ‖w s - v s‖ ^ 2 := by gcongr
      have hcore : 2 * ⟪-(D.ν • D.Aop (w s - v s)) -
          (D.Bop (w s + z s) (w s + z s) - D.Bop (v s + z s) (v s + z s)), w s - v s⟫_ℝ ≤
          γ * ‖w s - v s‖ ^ 2 := by
        rw [inner_sub_left, inner_neg_left, real_inner_smul_left, hB_eq]
        dsimp [γ]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hcore (exp_pos (-(γ * s))).le]
  have hle0 := hφ_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp [φ] at hle0
  rw [hwv0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle0
  have hnorm0 : ‖w t - v t‖ = 0 := by
    have h1 : ‖w t - v t‖ ^ 2 ≤ 0 := by nlinarith [exp_pos (-(γ * t)), sq_nonneg ‖w t - v t‖]
    nlinarith [norm_nonneg (w t - v t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Unconditional Global Existence and Uniqueness for Shifted 2D Galerkin Navier–Stokes:**
for EVERY initial datum `v₀ ∈ EuclideanSpace ℝ (Fin d)`, EVERY horizon `T ≥ 0`, EVERY continuous
forcing `f`, and EVERY continuous rough additive shift `z`, there exists a UNIQUE global `C¹`
solution `v` on `[0, T]` to `v' + ν A v + B(v + z, v + z) = f`, `v(0) = v₀`
(see [temam1997], Chapter 3). Ref: [dapratodebussche2002]. -/
@[main_result, cite dapratodebussche2002
  "Chapter 3 (Global existence & uniqueness for shifted 2D Galerkin NS)"]
theorem galerkin_shifted_ns_global_exists_unique
    (v₀ : EuclideanSpace ℝ (Fin d)) {f z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hz : Continuous z) {T : ℝ} (hT : 0 ≤ T) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
      Continuous v ∧ v 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt v (f t - D.ν • D.Aop (v t) - D.Bop (v t + z t) (v t + z t)) t) ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin d),
        ContinuousOn w (Icc 0 T) → w 0 = v₀ →
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivAt w (f t - D.ν • D.Aop (w t) - D.Bop (w t + z t) (w t + z t)) t) →
        ∀ t ∈ Icc (0 : ℝ) T, w t = v t) := by
  -- 1. Uniform bounds on `f` and `z` over compact `[0, T]`
  obtain ⟨tf, _, htf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    ⟨0, le_rfl, hT⟩ hf.norm.continuousOn
  obtain ⟨tz, _, htz⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    ⟨0, le_rfl, hT⟩ hz.norm.continuousOn
  let Mf : ℝ := ‖f tf‖
  let Mz : ℝ := ‖z tz‖
  have hMf : 0 ≤ Mf := norm_nonneg _
  have hMz : 0 ≤ Mz := norm_nonneg _
  have hf_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖f s‖ ≤ Mf := fun s hs ↦ htf hs
  have hz_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖z s‖ ≤ Mz := fun s hs ↦ htz hs
  -- 2. A priori radius `R₀` and cutoff radius `R₁ = R₀ + 1`
  let Rsq : ℝ := exp ((2 * ‖D.B.form‖ * Mz + 2) * T) *
    (‖v₀‖ ^ 2 + T * (Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4))
  have hRsq_nn : 0 ≤ Rsq := by dsimp [Rsq]; positivity
  let R₁ : ℝ := Real.sqrt Rsq + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  -- 3. Globally Lipschitz radially truncated vector field `Fcut`
  let Fcut : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t x ↦
    f t - D.ν • D.Aop x - D.Bop (radialCutoff R₁ x + z t) (radialCutoff R₁ x + z t)
  have hFcut_cont : Continuous (Function.uncurry Fcut) := by
    have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 := hf.comp continuous_fst
    have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ D.ν • D.Aop p.2 :=
      (D.Aop.continuous.comp continuous_snd).const_smul D.ν
    have harg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        radialCutoff R₁ p.2 + z p.1 :=
      ((continuous_radialCutoff hR₁_pos).comp continuous_snd).add (hz.comp continuous_fst)
    have h3 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        D.Bop (radialCutoff R₁ p.2 + z p.1) (radialCutoff R₁ p.2 + z p.1) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((D.Bop.continuous.comp harg).prodMk harg)
    exact (h1.sub h2).sub h3
  let L : ℝ := D.ν * ‖D.Aop‖ + 4 * ‖D.B.form‖ * (R₁ + Mz)
  have hL_nn : 0 ≤ L := by dsimp [L]; have := D.hν.le; positivity
  have hFcut_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖Fcut t x - Fcut t y‖ ≤ L * ‖x - y‖ := fun t ht x y ↦ by
    let rx := radialCutoff R₁ x
    let ry := radialCutoff R₁ y
    have hrx : ‖rx‖ ≤ R₁ := radialCutoff_norm_le hR₁_pos.le x
    have hry : ‖ry‖ ≤ R₁ := radialCutoff_norm_le hR₁_pos.le y
    have hr_lip : ‖rx - ry‖ ≤ 2 * ‖x - y‖ := radialCutoff_lipschitz hR₁_pos x y
    have hzt : ‖z t‖ ≤ Mz := hz_bd t ht
    have hB_diff : D.Bop (rx + z t) (rx + z t) - D.Bop (ry + z t) (ry + z t) =
        D.Bop (rx - ry) (rx + z t) + D.Bop (ry + z t) (rx - ry) := by
      have h1 : rx + z t = (rx - ry) + (ry + z t) := by abel
      calc D.Bop (rx + z t) (rx + z t) - D.Bop (ry + z t) (ry + z t)
          = D.Bop (rx + z t) (rx + z t) - D.Bop (ry + z t) (rx + z t) +
              (D.Bop (ry + z t) (rx + z t) - D.Bop (ry + z t) (ry + z t)) := by abel
        _ = D.Bop ((rx + z t) - (ry + z t)) (rx + z t) +
              D.Bop (ry + z t) ((rx + z t) - (ry + z t)) := by
            simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
        _ = _ := by rw [add_sub_add_right_eq_sub]
    have hF_diff : Fcut t x - Fcut t y =
        -(D.ν • D.Aop (x - y)) -
          (D.Bop (rx + z t) (rx + z t) - D.Bop (ry + z t) (ry + z t)) := by
      dsimp [Fcut]; rw [map_sub, smul_sub]; abel
    rw [hF_diff, hB_diff]
    have hA_bd : ‖-(D.ν • D.Aop (x - y))‖ ≤ D.ν * ‖D.Aop‖ * ‖x - y‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg D.hν.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (D.Aop.le_opNorm _) D.hν.le
    have hB1 : ‖D.Bop (rx - ry) (rx + z t)‖ ≤ 2 * ‖D.B.form‖ * (R₁ + Mz) * ‖x - y‖ := by
      have h1 := D.norm_Bop_le (rx - ry) (rx + z t)
      have h2 : ‖rx + z t‖ ≤ R₁ + Mz := (norm_add_le _ _).trans (by linarith)
      calc ‖D.Bop (rx - ry) (rx + z t)‖
          ≤ ‖D.B.form‖ * ‖rx - ry‖ * ‖rx + z t‖ := h1
        _ ≤ ‖D.B.form‖ * (2 * ‖x - y‖) * (R₁ + Mz) := by gcongr
        _ = 2 * ‖D.B.form‖ * (R₁ + Mz) * ‖x - y‖ := by ring
    have hB2 : ‖D.Bop (ry + z t) (rx - ry)‖ ≤ 2 * ‖D.B.form‖ * (R₁ + Mz) * ‖x - y‖ := by
      have h1 := D.norm_Bop_le (ry + z t) (rx - ry)
      have h2 : ‖ry + z t‖ ≤ R₁ + Mz := (norm_add_le _ _).trans (by linarith)
      calc ‖D.Bop (ry + z t) (rx - ry)‖
          ≤ ‖D.B.form‖ * ‖ry + z t‖ * ‖rx - ry‖ := h1
        _ ≤ ‖D.B.form‖ * (R₁ + Mz) * (2 * ‖x - y‖) := by gcongr
        _ = 2 * ‖D.B.form‖ * (R₁ + Mz) * ‖x - y‖ := by ring
    calc ‖-(D.ν • D.Aop (x - y)) -
            (D.Bop (rx - ry) (rx + z t) + D.Bop (ry + z t) (rx - ry))‖
        ≤ ‖-(D.ν • D.Aop (x - y))‖ +
            ‖D.Bop (rx - ry) (rx + z t) + D.Bop (ry + z t) (rx - ry)‖ := norm_sub_le _ _
      _ ≤ ‖-(D.ν • D.Aop (x - y))‖ +
            (‖D.Bop (rx - ry) (rx + z t)‖ + ‖D.Bop (ry + z t) (rx - ry)‖) :=
          by gcongr; exact norm_add_le _ _
      _ ≤ L * ‖x - y‖ := by dsimp [L]; linarith
  -- 4. Solve the globally Lipschitz truncated ODE on `[0, T]`
  obtain ⟨v, hvc, hv0, hvderiv, _⟩ :=
    global_ode_exists_of_lipschitz hT hL_nn hFcut_cont hFcut_lip v₀
  -- 5. First-exit-time argument: `‖v t‖ < R₁` on ALL of `[0, T]`, so cutoff is never active!
  have hv_lt : ∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ < R₁ := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | R₁ ≤ ‖v t‖}
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let tStar : ℝ := sInf S
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hvc.norm)
    have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htStar_le : ∀ s ∈ Icc (0 : ℝ) tStar, ‖v s‖ ≤ R₁ := fun s hs ↦ by
      by_cases hlt : s < tStar
      · by_contra hge; push Not at hge
        have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans htStar_mem.1.2⟩, hge.le⟩
        exact not_lt_of_ge (csInf_le hS_bdd hsS) hlt
      · have hseq : s = tStar := le_antisymm hs.2 (le_of_not_gt hlt)
        subst hseq
        -- Actually `‖v tStar‖ ≤ R₁` by continuity from left (or `tStar = 0`)
        by_cases h0 : tStar = 0
        · rw [h0, hv0]
          have h1 : ‖v₀‖ ^ 2 ≤ Rsq := by
            dsimp [Rsq]
            have he1 : 1 ≤ exp ((2 * ‖D.B.form‖ * Mz + 2) * T) :=
              Real.one_le_exp (by positivity)
            nlinarith [sq_nonneg ‖v₀‖, show 0 ≤ T * (Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4) by
              positivity]
          have h2 : ‖v₀‖ ≤ Real.sqrt Rsq := Real.le_sqrt_of_sq_le h1
          dsimp [R₁]; linarith
        · have htpos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 (Ne.symm h0)
          have hlim : Tendsto (fun n : ℕ ↦ ‖v (tStar * (1 - ((n : ℝ) + 2)⁻¹))‖) atTop
              (𝓝 ‖v tStar‖) := by
            have h0' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [one_div]; ring_nf
            have harg : Tendsto (fun n : ℕ ↦ tStar * (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 tStar) := by
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0').const_mul tStar
            exact hvc.norm.continuousAt.tendsto.comp harg
          refine le_of_tendsto' hlim fun n ↦ ?_
          have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
          have hinv_lt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hsn_lt : tStar * (1 - ((n : ℝ) + 2)⁻¹) < tStar := by nlinarith
          have hsn_nn : 0 ≤ tStar * (1 - ((n : ℝ) + 2)⁻¹) := by nlinarith
          by_contra hgt; push Not at hgt
          have hmem : tStar * (1 - ((n : ℝ) + 2)⁻¹) ∈ S :=
            ⟨⟨hsn_nn, hsn_lt.le.trans htStar_mem.1.2⟩, hgt.le⟩
          exact not_lt_of_ge (csInf_le hS_bdd hmem) hsn_lt
    -- On `[0, tStar]`, `v` solves the UNTRUNCATED ODE, so the a priori Grönwall bound applies!
    have hode_untrunc : ∀ s ∈ Icc (0 : ℝ) tStar,
        HasDerivAt v (f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s)) s := fun s hs ↦ by
      have hd := hvderiv s ⟨hs.1, hs.2.trans htStar_mem.1.2⟩
      dsimp [Fcut] at hd
      rwa [radialCutoff_eq_self (htStar_le s hs)] at hd
    have hbd := D.galerkin_shifted_apriori_on htStar_mem.1.1 hMf hMz
      (fun s hs ↦ hf_bd s ⟨hs.1, hs.2.trans htStar_mem.1.2⟩)
      (fun s hs ↦ hz_bd s ⟨hs.1, hs.2.trans htStar_mem.1.2⟩)
      hvc.continuousOn hode_untrunc
    rw [hv0] at hbd
    have hle_Rsq : ‖v tStar‖ ^ 2 ≤ Rsq := hbd.trans (by
      dsimp [Rsq]
      have h1 : exp ((2 * ‖D.B.form‖ * Mz + 2) * tStar) ≤
          exp ((2 * ‖D.B.form‖ * Mz + 2) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htStar_mem.1.2
          (by positivity : 0 ≤ 2 * ‖D.B.form‖ * Mz + 2))
      have h2 : ‖v₀‖ ^ 2 + tStar * (Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4) ≤
          ‖v₀‖ ^ 2 + T * (Mf ^ 2 + ‖D.B.form‖ ^ 2 * Mz ^ 4) := by
        gcongr; exact htStar_mem.1.2
      exact mul_le_mul h1 h2
        (add_nonneg (sq_nonneg _) (mul_nonneg htStar_mem.1.1 (by positivity))) (exp_pos _).le)
    have hle_sqrt : ‖v tStar‖ ≤ Real.sqrt Rsq := Real.le_sqrt_of_sq_le hle_Rsq
    have hge_R1 : R₁ ≤ ‖v tStar‖ := htStar_mem.2
    dsimp [R₁] at hge_R1; linarith
  -- 6. Hence `v` solves the UNTRUNCATED ODE on all of `[0, T]`
  have hv_untrunc : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt v (f t - D.ν • D.Aop (v t) - D.Bop (v t + z t) (v t + z t)) t := fun t ht ↦ by
    have hd := hvderiv t ht
    dsimp [Fcut] at hd
    rwa [radialCutoff_eq_self (hv_lt t ht).le] at hd
  refine ⟨v, hvc, hv0, hv_untrunc, fun w hwc hw0 hwode t ht ↦ ?_⟩
  exact D.galerkin_shifted_ns_unique hT hMz hR₁_pos.le hz_bd hvc
    (fun s hs ↦ (hv_lt s hs).le) hv_untrunc hwc (hw0.trans hv0.symm) hwode ht

end GalerkinNSData

end GalerkinExistence

/-! ### 3. Canonical Wiener-Space OU Stochastic Convolution & Strong 2D Stochastic NS -/

section WienerStochasticNS

private lemma sns_wiener_eval_zero_ae : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ω 0 = 0 := by
  have h0 : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  rw [ae_iff]
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) h0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  rw [show {a : C(ℝ≥0, ℝ) | ¬a 0 = 0} =
    (fun f : C(ℝ≥0, ℝ) ↦ f 0) ⁻¹' {0}ᶜ from rfl, h]
  simp

/-- Pathwise Ornstein–Uhlenbeck stochastic convolution mode on canonical Wiener space `C(ℝ≥0, ℝ)`:
`z(t, ω) = σ * ω(t) - ν * λ * σ * ∫₀ᵗ e^{-ν λ (t - s)} ω(s) ds`
(obtained by integration by parts on `∫₀ᵗ e^{-ν λ (t - s)} σ dW_s`). -/
def ouModeReal (ν lam σ t : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  σ * ω t.toNNReal -
    ν * lam * σ * ∫ s in (0 : ℝ)..t, exp (-(ν * lam) * (t - s)) * ω s.toNNReal

lemma ouModeReal_zero (ν lam σ : ℝ) {ω : C(ℝ≥0, ℝ)} (hω0 : ω 0 = 0) :
    ouModeReal ν lam σ 0 ω = 0 := by
  simp [ouModeReal, hω0]

/-- Pathwise continuity in time `t : ℝ` of `ouModeReal`. -/
lemma ouModeReal_continuous (ν lam σ : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ ↦ ouModeReal ν lam σ t ω) := by
  let α : ℝ := ν * lam
  have hg : Continuous fun s : ℝ ↦ exp (α * s) * ω s.toNNReal :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ω.continuous.comp continuous_real_toNNReal)
  have hI : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, exp (α * s) * ω s.toNNReal :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  have heq : (fun t : ℝ ↦ ouModeReal ν lam σ t ω) =
      fun t : ℝ ↦ σ * ω t.toNNReal -
        α * σ * (exp (-(α * t)) * ∫ s in (0 : ℝ)..t, exp (α * s) * ω s.toNNReal) := by
    funext t
    unfold ouModeReal; dsimp [α]
    rw [← intervalIntegral.integral_const_mul (exp (-(α * t)))]
    congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq]
  exact (continuous_const.mul (ω.continuous.comp continuous_real_toNNReal)).sub
    (continuous_const.mul ((continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hI))

/-- **Exact Pathwise Ornstein–Uhlenbeck Integral Equation**:
for EVERY `ω ∈ C(ℝ≥0, ℝ)` and EVERY `t : ℝ`,
`ouModeReal ν lam σ t ω + ν * lam * ∫₀ᵗ ouModeReal ν lam σ s ω ds = σ * ω t.toNNReal`.
Ref: [kuksinshirikyan2012]. -/
@[main_result, cite kuksinshirikyan2012
  "Section 5.6 (Pathwise Ornstein–Uhlenbeck stochastic convolution integral identity)"]
theorem ouModeReal_integral_eq (ν lam σ t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    ouModeReal ν lam σ t ω + ν * lam * ∫ s in (0 : ℝ)..t, ouModeReal ν lam σ s ω =
      σ * ω t.toNNReal := by
  let α : ℝ := ν * lam
  let g : ℝ → ℝ := fun s ↦ exp (α * s) * ω s.toNNReal
  have hg : Continuous g :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ω.continuous.comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  let J : ℝ → ℝ := fun r ↦ exp (-(α * r)) * I r
  have hJ_eq : ∀ r : ℝ, ouModeReal ν lam σ r ω = σ * ω r.toNNReal - α * σ * J r := fun r ↦ by
    unfold ouModeReal; dsimp [α, J, I, g]
    rw [← intervalIntegral.integral_const_mul (exp (-(α * r)))]
    congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (g r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt
  have hJ_deriv : ∀ r : ℝ, HasDerivAt (fun s ↦ σ * J s) (ouModeReal ν lam σ r ω) r := fun r ↦ by
    have hed : HasDerivAt (fun s ↦ exp (-(α * s))) (-α * exp (-(α * r))) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul α).neg.exp
    have hd := (hed.mul (hI_deriv r)).const_mul σ
    refine hd.congr_deriv ?_
    rw [hJ_eq r]; dsimp [J, g]
    have hcan : exp (-(α * r)) * exp (α * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc σ * (-α * exp (-(α * r)) * I r + exp (-(α * r)) * (exp (α * r) * ω r.toNNReal))
        = σ * (-α * exp (-(α * r)) * I r + (exp (-(α * r)) * exp (α * r)) * ω r.toNNReal) := by
            ring
      _ = σ * (-α * exp (-(α * r)) * I r + 1 * ω r.toNNReal) := by rw [hcan]
      _ = σ * ω r.toNNReal - α * σ * (exp (-(α * r)) * I r) := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hJ_deriv r) ((ouModeReal_continuous ν lam σ ω).intervalIntegrable 0 t)
  have hJ0 : σ * J 0 = 0 := by simp [J, I]
  rw [hJ0, sub_zero] at hftc
  rw [hftc, hJ_eq t]; dsimp [α]; ring

/-- Vector-valued Galerkin Ornstein–Uhlenbeck stochastic convolution process `z(t, ω)` on
canonical Wiener space `C(ℝ≥0, ℝ)`. -/
def ouProcess {d : ℕ} (D : GalerkinNSData d) (σ : Fin d → ℝ) (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ouModeReal D.ν (D.eig k) (σ k) t ω

lemma ouProcess_ofLp {d : ℕ} (D : GalerkinNSData d) (σ : Fin d → ℝ) (t : ℝ) (ω : C(ℝ≥0, ℝ))
    (k : Fin d) : (ouProcess D σ t ω).ofLp k = ouModeReal D.ν (D.eig k) (σ k) t ω := rfl

lemma ouProcess_zero {d : ℕ} (D : GalerkinNSData d) (σ : Fin d → ℝ)
    {ω : C(ℝ≥0, ℝ)} (hω0 : ω 0 = 0) : ouProcess D σ 0 ω = 0 := by
  ext k; simp [ouProcess_ofLp, ouModeReal_zero _ _ _ hω0]

lemma ouProcess_continuous {d : ℕ} (D : GalerkinNSData d) (σ : Fin d → ℝ) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ ↦ ouProcess D σ t ω) := by
  have hpi : Continuous (fun t : ℝ ↦ fun k : Fin d ↦ ouModeReal D.ν (D.eig k) (σ k) t ω) :=
    continuous_pi fun k ↦ ouModeReal_continuous D.ν (D.eig k) (σ k) ω
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi

/-- Componentwise integral equation satisfied pathwise by `ouProcess`. -/
lemma ouProcess_integral_eq {d : ℕ} (D : GalerkinNSData d) (σ : Fin d → ℝ) (t : ℝ)
    (ω : C(ℝ≥0, ℝ)) (k : Fin d) :
    (ouProcess D σ t ω).ofLp k +
      D.ν * D.eig k * ∫ s in (0 : ℝ)..t, (ouProcess D σ s ω).ofLp k =
      σ k * ω t.toNNReal :=
  ouModeReal_integral_eq D.ν (D.eig k) (σ k) t ω

/-- **Da Prato–Debussche Strong Pathwise 2D Stochastic Navier–Stokes Solution `u = v + z`**
on canonical Wiener space `C(ℝ≥0, ℝ)`: `v` is the unique global `C¹` shifted Galerkin solution
from `galerkin_shifted_ns_global_exists_unique` with shift `z = ouProcess D σ · ω`. -/
def snsSol {d : ℕ} (D : GalerkinNSData d) (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f) (σ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (ω : C(ℝ≥0, ℝ)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  let v := Classical.choose
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  fun t ↦ v t + ouProcess D σ t ω

lemma snsSol_continuous {d : ℕ} (D : GalerkinNSData d) (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f) (σ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (ω : C(ℝ≥0, ℝ)) :
    Continuous (snsSol D u₀ f hf σ hT ω) := by
  have hspec := Classical.choose_spec
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  exact hspec.1.add (ouProcess_continuous D σ ω)

lemma snsSol_zero {d : ℕ} (D : GalerkinNSData d) (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f) (σ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {ω : C(ℝ≥0, ℝ)} (hω0 : ω 0 = 0) :
    snsSol D u₀ f hf σ hT ω 0 = u₀ := by
  have hspec := Classical.choose_spec
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  unfold snsSol
  rw [hspec.2.1, ouProcess_zero D σ hω0, add_zero]

/-- **Unconditional Strong Existence of 2D Stochastic Navier–Stokes on `wienerMeasure`**:
for a.e. Brownian path `ω ∂wienerMeasure`, every `t ∈ [0, T]`, and every mode `k : Fin d`,
`u := snsSol D u₀ f hf σ hT ω` satisfies the **EXACT integral 2D Stochastic Navier–Stokes equation**
`u_k(t) + ∫₀ᵗ (ν λ_k u_k(s) + B_k(u(s), u(s))) ds = u₀_k + ∫₀ᵗ f_k(s) ds + σ_k W_t`
(Flandoli–Gatarek 1995 / Da Prato–Debussche 2002; see [temam1997], [karatzasshreve1991]).
Ref: [flandoligatarek1995]. -/
@[main_result, cite flandoligatarek1995
  "Chapter 3 (Strong pathwise 2D Stochastic Navier–Stokes existence via Da Prato–Debussche shift)"]
theorem snsSol_integral_eq_ae {d : ℕ} (D : GalerkinNSData d) (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f) (σ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ∀ t ∈ Icc (0 : ℝ) T, ∀ k : Fin d,
      (snsSol D u₀ f hf σ hT ω t).ofLp k +
        ∫ s in (0 : ℝ)..t,
          (D.ν * D.eig k * (snsSol D u₀ f hf σ hT ω s).ofLp k +
            (D.Bop (snsSol D u₀ f hf σ hT ω s) (snsSol D u₀ f hf σ hT ω s)).ofLp k) =
        u₀.ofLp k + (∫ s in (0 : ℝ)..t, (f s).ofLp k) + σ k * ω t.toNNReal := by
  filter_upwards [sns_wiener_eval_zero_ae] with ω hω0 t ht k
  set v := Classical.choose
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  have hspec := Classical.choose_spec
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  let z := fun s ↦ ouProcess D σ s ω
  let u := snsSol D u₀ f hf σ hT ω
  have hu_eq : ∀ s, u s = v s + z s := fun _ ↦ rfl
  have hvc : Continuous v := hspec.1
  have hv0 : v 0 = u₀ := hspec.2.1
  have hvode := hspec.2.2.1
  have hzc : Continuous z := ouProcess_continuous D σ ω
  have huc : Continuous u := hvc.add hzc
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp k) :=
    (EuclideanSpace.proj k).continuous
  have hderiv_k : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (v r).ofLp k)
        ((f s).ofLp k - D.ν * D.eig k * (v s).ofLp k - (D.Bop (u s) (u s)).ofLp k) s := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hd := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt s
      (hvode s ⟨hs.1, hs.2.trans ht.2⟩)
    refine hd.congr_deriv ?_
    change ((f s - D.ν • D.Aop (v s) - D.Bop (v s + z s) (v s + z s)).ofLp k) = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, GalerkinNSData.Aop_ofLp, hu_eq]
    ring
  have hc_f : Continuous fun s ↦ (f s).ofLp k := hproj_cont.comp hf
  have hc_v : Continuous fun s ↦ D.ν * D.eig k * (v s).ofLp k :=
    continuous_const.mul (hproj_cont.comp hvc)
  have hc_z : Continuous fun s ↦ D.ν * D.eig k * (z s).ofLp k :=
    continuous_const.mul (hproj_cont.comp hzc)
  have hc_B : Continuous fun s ↦ (D.Bop (u s) (u s)).ofLp k :=
    hproj_cont.comp (isBoundedBilinearMap_apply.continuous.comp
      ((D.Bop.continuous.comp huc).prodMk huc))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k
    (((hc_f.sub hc_v).sub hc_B).intervalIntegrable 0 t)
  rw [hv0] at hftc
  have hsplit_v : ∫ s in (0 : ℝ)..t,
      ((f s).ofLp k - D.ν * D.eig k * (v s).ofLp k - (D.Bop (u s) (u s)).ofLp k) =
      (∫ s in (0 : ℝ)..t, (f s).ofLp k) -
      (∫ s in (0 : ℝ)..t, D.ν * D.eig k * (v s).ofLp k) -
      (∫ s in (0 : ℝ)..t, (D.Bop (u s) (u s)).ofLp k) := by
    rw [intervalIntegral.integral_sub
        (f := fun s ↦ (f s).ofLp k - D.ν * D.eig k * (v s).ofLp k)
        ((hc_f.sub hc_v).intervalIntegrable 0 t) (hc_B.intervalIntegrable 0 t),
      intervalIntegral.integral_sub (hc_f.intervalIntegrable 0 t) (hc_v.intervalIntegrable 0 t)]
  rw [hsplit_v] at hftc
  have hou := ouProcess_integral_eq D σ t ω k
  have hou_mul : ∫ s in (0 : ℝ)..t, D.ν * D.eig k * (z s).ofLp k =
      D.ν * D.eig k * ∫ s in (0 : ℝ)..t, (z s).ofLp k :=
    intervalIntegral.integral_const_mul _ _
  have hsum_u : ∫ s in (0 : ℝ)..t,
      (D.ν * D.eig k * (u s).ofLp k + (D.Bop (u s) (u s)).ofLp k) =
      (∫ s in (0 : ℝ)..t, D.ν * D.eig k * (v s).ofLp k) +
      (∫ s in (0 : ℝ)..t, D.ν * D.eig k * (z s).ofLp k) +
      (∫ s in (0 : ℝ)..t, (D.Bop (u s) (u s)).ofLp k) := by
    have heq : (fun s ↦ D.ν * D.eig k * (u s).ofLp k + (D.Bop (u s) (u s)).ofLp k) =
        fun s ↦ (D.ν * D.eig k * (v s).ofLp k + D.ν * D.eig k * (z s).ofLp k) +
          (D.Bop (u s) (u s)).ofLp k :=
      funext fun s ↦ by rw [hu_eq s, PiLp.add_apply]; ring
    rw [heq, intervalIntegral.integral_add
        (f := fun s ↦ D.ν * D.eig k * (v s).ofLp k + D.ν * D.eig k * (z s).ofLp k)
        ((hc_v.add hc_z).intervalIntegrable 0 t) (hc_B.intervalIntegrable 0 t),
      intervalIntegral.integral_add (hc_v.intervalIntegrable 0 t) (hc_z.intervalIntegrable 0 t)]
  have hut : (u t).ofLp k = (v t).ofLp k + (z t).ofLp k := rfl
  rw [hut, hsum_u, hou_mul]; linarith

/-- **Pathwise Uniqueness of Strong 2D Stochastic Navier–Stokes Solutions on `wienerMeasure`**:
for a.e. Brownian path `ω ∂wienerMeasure`, ANY continuous curve `u` solving the integral 2D
Stochastic Navier–Stokes equation on `[0, T]` coincides identically with `snsSol D u₀ f hf σ hT ω`
(see [temam1997], [karatzasshreve1991]). Ref: [flandoligatarek1995]. -/
@[main_result, cite flandoligatarek1995
  "Chapter 3 (Pathwise uniqueness of 2D Stochastic Navier–Stokes solutions on Wiener space)"]
theorem snsSol_pathwise_unique_ae {d : ℕ} (D : GalerkinNSData d) (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f) (σ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ u : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn u (Icc 0 T) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ k : Fin d,
        (u t).ofLp k +
          ∫ s in (0 : ℝ)..t,
            (D.ν * D.eig k * (u s).ofLp k + (D.Bop (u s) (u s)).ofLp k) =
          u₀.ofLp k + (∫ s in (0 : ℝ)..t, (f s).ofLp k) + σ k * ω t.toNNReal) →
      ∀ t ∈ Icc (0 : ℝ) T, u t = snsSol D u₀ f hf σ hT ω t := by
  filter_upwards [sns_wiener_eval_zero_ae] with ω hω0 u huc hint t ht
  let z := fun s ↦ ouProcess D σ s ω
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u s - z s
  have hzc : Continuous z := ouProcess_continuous D σ ω
  have hwc : ContinuousOn w (Icc 0 T) := huc.sub hzc.continuousOn
  have hw0 : w 0 = u₀ := by
    ext k
    have h0 := hint 0 ⟨le_rfl, hT⟩ k
    simp only [intervalIntegral.integral_same, add_zero, Real.toNNReal_zero, hω0, mul_zero] at h0
    change (u 0).ofLp k - (z 0).ofLp k = u₀.ofLp k
    rw [h0]; simp [z, ouProcess_zero D σ hω0]
  have hw_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ k : Fin d,
      (w s).ofLp k = u₀.ofLp k +
        ∫ r in (0 : ℝ)..s,
          ((f r).ofLp k - D.ν * D.eig k * (w r).ofLp k -
            (D.Bop (w r + z r) (w r + z r)).ofLp k) := by
    intro s hs k
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp k) :=
      (EuclideanSpace.proj k).continuous
    have hcf : ContinuousOn (fun r ↦ (f r).ofLp k) (Icc 0 T) :=
      hproj.comp_continuousOn hf.continuousOn
    have hcw : ContinuousOn (fun r ↦ D.ν * D.eig k * (w r).ofLp k) (Icc 0 T) :=
      continuousOn_const.mul (hproj.comp_continuousOn hwc)
    have hcz : ContinuousOn (fun r ↦ D.ν * D.eig k * (z r).ofLp k) (Icc 0 T) :=
      continuousOn_const.mul (hproj.comp_continuousOn hzc.continuousOn)
    have hcB : ContinuousOn (fun r ↦ (D.Bop (u r) (u r)).ofLp k) (Icc 0 T) :=
      hproj.comp_continuousOn
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((D.Bop.continuous.comp_continuousOn huc).prodMk huc))
    have hwu : ∀ r, w r + z r = u r := fun r ↦ sub_add_cancel (u r) (z r)
    have hs_eq := hint s hs k
    have hou := ouProcess_integral_eq D σ s ω k
    have hou_mul : ∫ r in (0 : ℝ)..s, D.ν * D.eig k * (z r).ofLp k =
        D.ν * D.eig k * ∫ r in (0 : ℝ)..s, (z r).ofLp k :=
      intervalIntegral.integral_const_mul _ _
    have hrew1 : ∫ r in (0 : ℝ)..s,
        (D.ν * D.eig k * (u r).ofLp k + (D.Bop (u r) (u r)).ofLp k) =
        (∫ r in (0 : ℝ)..s, D.ν * D.eig k * (w r).ofLp k) +
        (∫ r in (0 : ℝ)..s, D.ν * D.eig k * (z r).ofLp k) +
        (∫ r in (0 : ℝ)..s, (D.Bop (u r) (u r)).ofLp k) := by
      have heq : (fun r ↦ D.ν * D.eig k * (u r).ofLp k + (D.Bop (u r) (u r)).ofLp k) =
          fun r ↦ (D.ν * D.eig k * (w r).ofLp k + D.ν * D.eig k * (z r).ofLp k) +
            (D.Bop (u r) (u r)).ofLp k :=
        funext fun r ↦ by rw [← hwu r, PiLp.add_apply]; ring
      rw [heq, intervalIntegral.integral_add
          (f := fun r ↦ D.ν * D.eig k * (w r).ofLp k + D.ν * D.eig k * (z r).ofLp k)
          ((hcw.add hcz).mono hsub).intervalIntegrable (hcB.mono hsub).intervalIntegrable,
        intervalIntegral.integral_add (hcw.mono hsub).intervalIntegrable
          (hcz.mono hsub).intervalIntegrable]
    have hrew2 : ∫ r in (0 : ℝ)..s,
        ((f r).ofLp k - D.ν * D.eig k * (w r).ofLp k - (D.Bop (w r + z r) (w r + z r)).ofLp k) =
        (∫ r in (0 : ℝ)..s, (f r).ofLp k) -
        (∫ r in (0 : ℝ)..s, D.ν * D.eig k * (w r).ofLp k) -
        (∫ r in (0 : ℝ)..s, (D.Bop (u r) (u r)).ofLp k) := by
      simp_rw [hwu]
      rw [intervalIntegral.integral_sub
          (f := fun r ↦ (f r).ofLp k - D.ν * D.eig k * (w r).ofLp k)
          ((hcf.sub hcw).mono hsub).intervalIntegrable (hcB.mono hsub).intervalIntegrable,
        intervalIntegral.integral_sub (hcf.mono hsub).intervalIntegrable
          (hcw.mono hsub).intervalIntegrable]
    have hws : (w s).ofLp k = (u s).ofLp k - (z s).ofLp k := rfl
    rw [hrew1, hou_mul] at hs_eq
    rw [hws, hrew2]; linarith
  -- Extend `w` outside `[0, T]` via the continuous integral so `HasDerivAt` holds on `[0, T]`
  let Fw : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    let rc := clampIcc hT r
    f rc - D.ν • D.Aop (w rc) - D.Bop (w rc + z rc) (w rc + z rc)
  have hFw_cont : Continuous Fw := by
    have hcl : Continuous (fun r ↦ (clampIcc hT r : ℝ)) :=
      continuous_subtype_val.comp (continuous_clampIcc hT)
    have hwc' : Continuous fun r ↦ w (clampIcc hT r) :=
      hwc.comp_continuous hcl fun r ↦ (clampIcc hT r).2
    have hzc' : Continuous fun r ↦ z (clampIcc hT r) := hzc.comp hcl
    have harg : Continuous fun r ↦ w (clampIcc hT r) + z (clampIcc hT r) := hwc'.add hzc'
    have hB : Continuous fun r ↦ D.Bop (w (clampIcc hT r) + z (clampIcc hT r))
        (w (clampIcc hT r) + z (clampIcc hT r)) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((D.Bop.continuous.comp harg).prodMk harg)
    exact ((hf.comp hcl).sub ((D.Aop.continuous.comp hwc').const_smul D.ν)).sub hB
  let wExt : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u₀ + ∫ r in (0 : ℝ)..s, Fw r
  have hwExt_eq : ∀ s ∈ Icc (0 : ℝ) T, wExt s = w s := fun s hs ↦ by
    ext k
    rw [hw_int s hs k]
    dsimp [wExt]
    change u₀.ofLp k + (EuclideanSpace.proj k) (∫ r in (0 : ℝ)..s, Fw r) = _
    rw [← (EuclideanSpace.proj k).intervalIntegral_comp_comm
      (hFw_cont.intervalIntegrable 0 s)]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    have hrI : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans hs.2⟩
    have hcl : (clampIcc hT r : ℝ) = r := clampIcc_coe_of_mem hT hrI
    change (Fw r).ofLp k = _
    dsimp [Fw]; rw [hcl]
    simp only [GalerkinNSData.Aop_ofLp]; ring
  have hwExt_ode : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt wExt (f s - D.ν • D.Aop (wExt s) - D.Bop (wExt s + z s) (wExt s + z s)) s := by
    intro s hs
    have hd := (intervalIntegral.integral_hasDerivAt_right (hFw_cont.intervalIntegrable 0 s)
      (hFw_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hFw_cont.continuousAt).const_add u₀
    refine hd.congr_deriv ?_
    dsimp [Fw]; rw [clampIcc_coe_of_mem hT hs, hwExt_eq s hs]
  have hspec := Classical.choose_spec
    (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT)
  have huniq := hspec.2.2.2 wExt
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hFw_cont.intervalIntegrable a b) 0)).continuousOn
    (by simp [wExt]) hwExt_ode t ht
  have hw_eq_v : w t = Classical.choose
      (D.galerkin_shifted_ns_global_exists_unique u₀ hf (ouProcess_continuous D σ ω) hT) t := by
    rw [← hwExt_eq t ht, huniq]
  unfold snsSol
  rw [← hw_eq_v]; dsimp [w, z]; abel

/-- **Exact Trace-Class Itô Energy Dissipation Balance for 2D Stochastic Navier–Stokes
on `wienerMeasure`**:
for ANY predictable `L²` 2D Stochastic Navier–Stokes Itô process
`u_k(t) = u₀_k + ∫₀ᵗ (f_k - ν λ_k u_k - B_k(u, u)) ds + σ_k W_t`,
the nonlinear convection cancels identically (`⟪B(u, u), u⟫ = 0`) and `ItoProduct` yields the
exact energy–dissipation–noise balance:
`E[‖u t‖²] + 2 ν ∫₀ᵗ E[∑ k, λ_k u_k(s)²] ds = ‖u₀‖² + t * (∑ k, σ_k²) + 2 ∫₀ᵗ E[⟪f s, u s⟫] ds`
(Flandoli–Gatarek 1995; see [temam1997], [yongzhou1999]).
Adapted from [flandoligatarek1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite flandoligatarek1995
  "Chapter 1, Theorem 4.1 (Exact trace-class Itô energy balance for 2D Stochastic NS)"
  (relation := adapted)]
theorem sns_ito_energy_balance {d : ℕ} (D : GalerkinNSData d) {T t : ℝ≥0} (htT : t ≤ T)
    (u₀ : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : Continuous f)
    (σ : Fin d → ℝ)
    (β : Fin d → PredictableL2 wienerMeasure wienerFiltration T)
    (hdrift : ∀ k : Fin d,
      ⇑(β k) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
        fun z ↦
          let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
            u₀.ofLp j + wienerDriftProcess T (β j) z.1 z.2 +
              wienerItoIntegralProcess T (σ j • wienerOnePred T) z.1 z.2
          (f (z.1 : ℝ)).ofLp k - D.ν * D.eig k * u.ofLp k - (D.Bop u u).ofLp k) :
    let u : ℝ≥0 → C(ℝ≥0, ℝ) → EuclideanSpace ℝ (Fin d) := fun s ω ↦
      WithLp.toLp 2 fun k ↦
        u₀.ofLp k + wienerDriftProcess T (β k) s ω +
          wienerItoIntegralProcess T (σ k • wienerOnePred T) s ω
    (∫ ω, ‖u t ω‖ ^ 2 ∂wienerMeasure) +
      2 * D.ν * ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ ω, ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure)
        ∂brownianTimeMeasure =
      ‖u₀‖ ^ 2 + (t : ℝ) * (∑ k : Fin d, (σ k) ^ 2) +
        2 * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure) ∂brownianTimeMeasure := by
  intro u
  let γ : Fin d → PredictableL2 wienerMeasure wienerFiltration T :=
    fun k ↦ σ k • wienerOnePred T
  have hγ_ae : ∀ k : Fin d,
      ⇑(γ k) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration] fun _ ↦ σ k := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (σ k) (wienerOnePred T), wienerOnePred_ae T] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  -- 1. Apply `wienerItoProduct_expected_eq` to each mode `k : Fin d`
  have hmode : ∀ k : Fin d,
      (∫ ω, ((u t ω).ofLp k) ^ 2 ∂wienerMeasure) - (u₀.ofLp k) ^ 2 =
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ ω, 2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2 ∂wienerMeasure)
          ∂brownianTimeMeasure := fun k ↦ by
    have hprod := wienerItoProduct_expected_eq htT
      (X₀ := fun _ ↦ u₀.ofLp k) (Y₀ := fun _ ↦ u₀.ofLp k)
      stronglyMeasurable_const stronglyMeasurable_const
      (memLp_const _) (memLp_const _) (β k) (β k) (γ k) (γ k)
    have hl1 : ∫ ω, (u t ω).ofLp k * (u t ω).ofLp k ∂wienerMeasure =
        ∫ ω, ((u t ω).ofLp k) ^ 2 ∂wienerMeasure :=
      integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm)
    have hl0 : ∫ _ : C(ℝ≥0, ℝ), u₀.ofLp k * u₀.ofLp k ∂wienerMeasure = (u₀.ofLp k) ^ 2 := by
      simp [sq]
    have hr : ∀ s : ℝ≥0,
        ∫ ω, (u s ω).ofLp k * (β k) (s, ω) + (u s ω).ofLp k * (β k) (s, ω) +
            (γ k) (s, ω) * (γ k) (s, ω) ∂wienerMeasure =
        ∫ ω, 2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2 ∂wienerMeasure := fun s ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    change (∫ ω, (u t ω).ofLp k * (u t ω).ofLp k ∂wienerMeasure) -
        (∫ _ : C(ℝ≥0, ℝ), u₀.ofLp k * u₀.ofLp k ∂wienerMeasure) = _ at hprod
    rw [hl1, hl0] at hprod
    exact hprod.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hr s)
  -- 2. Square-integrability of `u s ω k` at every `s ≤ T`
  have hu_mem : ∀ k : Fin d, ∀ s : ℝ≥0, s ≤ T →
      MemLp (fun ω ↦ (u s ω).ofLp k) 2 wienerMeasure := fun k s hsT ↦ by
    have hD := wienerDriftProcess_memLp T (β k) hsT
    have hM : MemLp (wienerItoIntegralProcess T (γ k) s) 2 wienerMeasure :=
      (Lp.memLp (wienerItoIntegralAt T s (γ k))).ae_eq
        (wienerItoIntegralProcess_modification T (γ k) hsT).symm
    exact ((memLp_const (u₀.ofLp k)).add hD).add hM
  -- 3. Sum the LHS of `hmode` over `k : Fin d`
  have hlhs_sum : ∑ k : Fin d, ((∫ ω, ((u t ω).ofLp k) ^ 2 ∂wienerMeasure) - (u₀.ofLp k) ^ 2) =
      (∫ ω, ‖u t ω‖ ^ 2 ∂wienerMeasure) - ‖u₀‖ ^ 2 := by
    rw [Finset.sum_sub_distrib,
      ← integral_finsetSum _ fun k _ ↦ (hu_mem k t htT).integrable_sq]
    congr 1
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    · rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  -- 4. Convert a.e. `trimMeasureT` equalities for `β k` and `γ k` into `∀ᵐ s ∈ Ioc 0 t, ∀ᵐ ω`
  have htrim_to_ae : ∀ {P : ℝ≥0 × C(ℝ≥0, ℝ) → Prop},
      MeasurableSet {z : ℝ≥0 × C(ℝ≥0, ℝ) | P z} →
      (∀ᵐ z ∂trimMeasureT (μ := wienerMeasure) T wienerFiltration, P z) →
      ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)),
        ∀ᵐ ω ∂wienerMeasure, P (s, ω) := by
    intro P hPm hPae
    have hprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hPae
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right htT)
      (Measure.ae_ae_of_ae_prod hprod)
  have hu_sm : ∀ k : Fin d,
      StronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (u z.1 z.2).ofLp k) := fun k ↦
    (wienerItoProcess_predictable T (u₀.ofLp k) (β k) (γ k)).mono
      wienerFiltration.predictable_le_prod
  have hu_vec_sm : StronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ u z.1 z.2) := by
    have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ u z.1 z.2) =
        fun z ↦ ∑ k : Fin d, (u z.1 z.2).ofLp k • EuclideanSpace.single k (1 : ℝ) :=
      funext fun z ↦ by ext k; simp [Pi.single_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hu_sm k).smul_const _
  have hβ_ae_s : ∀ k : Fin d,
      ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)),
        ∀ᵐ ω ∂wienerMeasure,
          (β k) (s, ω) = (f (s : ℝ)).ofLp k - D.ν * D.eig k * (u s ω).ofLp k -
            (D.Bop (u s ω) (u s ω)).ofLp k := fun k ↦ by
    have hm1 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (β k) z) :=
      ((Lp.stronglyMeasurable (β k)).mono wienerFiltration.predictable_le_prod).measurable
    have hm2 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        (f (z.1 : ℝ)).ofLp k - D.ν * D.eig k * (u z.1 z.2).ofLp k -
          (D.Bop (u z.1 z.2) (u z.1 z.2)).ofLp k) := by
      have hf_m : Measurable fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (f (z.1 : ℝ)).ofLp k :=
        ((EuclideanSpace.proj k).continuous.comp
          (hf.comp (NNReal.continuous_coe.comp continuous_fst))).measurable
      have hB_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (D.Bop x x).ofLp k :=
        (EuclideanSpace.proj k).continuous.comp
          (isBoundedBilinearMap_apply.continuous.comp (D.Bop.continuous.prodMk continuous_id))
      have hB_m : Measurable fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (D.Bop (u z.1 z.2) (u z.1 z.2)).ofLp k :=
        hB_cont.measurable.comp hu_vec_sm.measurable
      exact (hf_m.sub (measurable_const.mul (hu_sm k).measurable)).sub hB_m
    exact htrim_to_ae (measurableSet_eq_fun hm1 hm2) (hdrift k)
  have hγ_ae_s : ∀ k : Fin d,
      ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)),
        ∀ᵐ ω ∂wienerMeasure, (γ k) (s, ω) = σ k := fun k ↦ by
    have hm1 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (γ k) z) :=
      ((Lp.stronglyMeasurable (γ k)).mono wienerFiltration.predictable_le_prod).measurable
    exact htrim_to_ae (measurableSet_eq_fun hm1 measurable_const) (hγ_ae k)
  -- 5. Integrability of each RHS mode term in `s ∈ Ioc 0 t`
  let μt : Measure ℝ≥0 := brownianTimeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)
  have hfin_t : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hmeas_t_val : (μt Set.univ).toReal = (t : ℝ) := by
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact t.coe_nonneg)]
    simp
  have hu_sq_bdd : ∀ k : Fin d, ∃ C : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
      ∫ ω, ((u s ω).ofLp k) ^ 2 ∂wienerMeasure ≤ C := fun k ↦ by
    refine ⟨3 * ((u₀.ofLp k) ^ 2 + (T : ℝ) * ‖β k‖ ^ 2 + (T : ℝ) * (σ k) ^ 2), fun s hs ↦ ?_⟩
    have hsT : s ≤ T := hs.2.trans htT
    have hD_bd : ∫ ω, (wienerDriftProcess T (β k) s ω) ^ 2 ∂wienerMeasure ≤
        (T : ℝ) * ‖β k‖ ^ 2 := wienerDriftProcess_second_moment_le T (β k) hsT
    have hM_bd : ∫ ω, (wienerItoIntegralProcess T (γ k) s ω) ^ 2 ∂wienerMeasure ≤
        (T : ℝ) * (σ k) ^ 2 := by
      have hcov := wienerItoIntegralProcess_prod_expected_eq hsT (γ k) (γ k)
      have heq : ∫ ω, (wienerItoIntegralProcess T (γ k) s ω) ^ 2 ∂wienerMeasure =
          ∫ r in Set.Ioc (0 : ℝ≥0) s, (∫ ω, ((γ k) (r, ω)) ^ 2 ∂wienerMeasure)
            ∂brownianTimeMeasure := by
        calc ∫ ω, (wienerItoIntegralProcess T (γ k) s ω) ^ 2 ∂wienerMeasure
            = ∫ ω, wienerItoIntegralProcess T (γ k) s ω *
                wienerItoIntegralProcess T (γ k) s ω ∂wienerMeasure :=
              integral_congr_ae (ae_of_all _ fun ω ↦ sq _)
          _ = _ := hcov.trans (setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
              integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm))
      rw [heq]
      have hγ_s : ∀ᵐ r ∂(brownianTimeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)),
          ∀ᵐ ω ∂wienerMeasure, (γ k) (r, ω) = σ k :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) (hγ_ae_s k)
      have hcongr : ∫ r in Set.Ioc (0 : ℝ≥0) s,
          (∫ ω, ((γ k) (r, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
          ∫ _ in Set.Ioc (0 : ℝ≥0) s, (σ k) ^ 2 ∂brownianTimeMeasure :=
        integral_congr_ae (hγ_s.mono fun r hr ↦
          (integral_congr_ae (hr.mono fun ω hω ↦ by rw [hω])).trans (by simp))
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real,
        MathFin.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact s.coe_nonneg)]
      simp only [NNReal.coe_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hsT) (sq_nonneg _)
    have hpt : ∀ ω, ((u s ω).ofLp k) ^ 2 ≤
        3 * ((u₀.ofLp k) ^ 2 + (wienerDriftProcess T (β k) s ω) ^ 2 +
          (wienerItoIntegralProcess T (γ k) s ω) ^ 2) := fun ω ↦ by
      change (u₀.ofLp k + wienerDriftProcess T (β k) s ω +
        wienerItoIntegralProcess T (γ k) s ω) ^ 2 ≤ _
      nlinarith [sq_nonneg (u₀.ofLp k - wienerDriftProcess T (β k) s ω),
        sq_nonneg (u₀.ofLp k - wienerItoIntegralProcess T (γ k) s ω),
        sq_nonneg (wienerDriftProcess T (β k) s ω - wienerItoIntegralProcess T (γ k) s ω)]
    have hD_sq := (wienerDriftProcess_memLp T (β k) hsT).integrable_sq
    have hM_sq := ((Lp.memLp (wienerItoIntegralAt T s (γ k))).ae_eq
      (wienerItoIntegralProcess_modification T (γ k) hsT).symm).integrable_sq
    have hle := integral_mono (hu_mem k s hsT).integrable_sq
      (((integrable_const ((u₀.ofLp k) ^ 2)).add hD_sq).add hM_sq |>.const_mul 3) hpt
    have hsum_i : ∫ ω, 3 * ((u₀.ofLp k) ^ 2 + (wienerDriftProcess T (β k) s ω) ^ 2 +
        (wienerItoIntegralProcess T (γ k) s ω) ^ 2) ∂wienerMeasure =
        3 * ((u₀.ofLp k) ^ 2 + (∫ ω, (wienerDriftProcess T (β k) s ω) ^ 2 ∂wienerMeasure) +
          ∫ ω, (wienerItoIntegralProcess T (γ k) s ω) ^ 2 ∂wienerMeasure) := by
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ (u₀.ofLp k) ^ 2 + (wienerDriftProcess T (β k) s ω) ^ 2)
          ((integrable_const _).add hD_sq) hM_sq,
        integral_add (integrable_const _) hD_sq, integral_const]
      simp only [probReal_univ, one_smul]
    change ∫ ω, ((u s ω).ofLp k) ^ 2 ∂wienerMeasure ≤
      ∫ ω, 3 * ((u₀.ofLp k) ^ 2 + (wienerDriftProcess T (β k) s ω) ^ 2 +
        (wienerItoIntegralProcess T (γ k) s ω) ^ 2) ∂wienerMeasure at hle
    rw [hsum_i] at hle
    linarith
  have hint_u_sq : ∀ k : Fin d,
      Integrable (fun s : ℝ≥0 ↦ ∫ ω, ((u s ω).ofLp k) ^ 2 ∂wienerMeasure) μt := fun k ↦ by
    obtain ⟨C, hC⟩ := hu_sq_bdd k
    refine Integrable.of_bound ?_ C ?_
    · exact ((hu_sm k).pow 2).integral_prod_right'.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hC s hs
  have hint_rhs_k : ∀ k : Fin d,
      Integrable (fun s : ℝ≥0 ↦
        ∫ ω, 2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2 ∂wienerMeasure) μt := fun k ↦ by
    have hβ_int : Integrable (fun z ↦ ((β k) z) ^ 2) (μt.prod wienerMeasure) := by
      have h1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (β k))).integrable_sq
      exact h1.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hγ_int : Integrable (fun z ↦ ((γ k) z) ^ 2) (μt.prod wienerMeasure) := by
      have h1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (γ k))).integrable_sq
      exact h1.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hu_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ((u z.1 z.2).ofLp k) ^ 2)
        (μt.prod wienerMeasure) := by
      rw [integrable_prod_iff (f := fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ((u z.1 z.2).ofLp k) ^ 2)
        (((hu_sm k).pow 2).aestronglyMeasurable)]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hu_mem k s (hs.2.trans htT)).integrable_sq
      · exact (hint_u_sq k).congr (ae_of_all _ fun s ↦
          integral_congr_ae (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm))
    have h2uβ : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        2 * (u z.1 z.2).ofLp k * (β k) z + ((γ k) z) ^ 2) (μt.prod wienerMeasure) := by
      refine ((hu_int.add hβ_int).add hγ_int).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((stronglyMeasurable_const.mul (hu_sm k)).mul
          ((Lp.stronglyMeasurable (β k)).mono wienerFiltration.predictable_le_prod)).add
          (((Lp.stronglyMeasurable (γ k)).mono wienerFiltration.predictable_le_prod).pow 2)
          |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have hab : |2 * (u z.1 z.2).ofLp k * (β k) z| ≤
            ((u z.1 z.2).ofLp k) ^ 2 + ((β k) z) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [sq_nonneg (|(u z.1 z.2).ofLp k| - |(β k) z|),
            sq_abs ((u z.1 z.2).ofLp k), sq_abs ((β k) z)]
        have htri : |2 * (u z.1 z.2).ofLp k * (β k) z + ((γ k) z) ^ 2| ≤
            |2 * (u z.1 z.2).ofLp k * (β k) z| + ((γ k) z) ^ 2 :=
          (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg ((γ k) z))])
        change |2 * (u z.1 z.2).ofLp k * (β k) z + ((γ k) z) ^ 2| ≤
          ((u z.1 z.2).ofLp k) ^ 2 + ((β k) z) ^ 2 + ((γ k) z) ^ 2
        linarith
    exact h2uβ.integral_prod_left
  -- 6. Sum RHS over `k : Fin d`, apply exact nonlinear cancellation `⟪Bop u u, u⟫ = 0`
  have hsum_rhs := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ hmode k
  rw [hlhs_sum, ← integral_finsetSum _ fun k _ ↦ hint_rhs_k k] at hsum_rhs
  have hall_β : ∀ᵐ s ∂μt, ∀ k : Fin d, ∀ᵐ ω ∂wienerMeasure,
      (β k) (s, ω) = (f (s : ℝ)).ofLp k - D.ν * D.eig k * (u s ω).ofLp k -
        (D.Bop (u s ω) (u s ω)).ofLp k := ae_all_iff.mpr hβ_ae_s
  have hall_γ : ∀ᵐ s ∂μt, ∀ k : Fin d, ∀ᵐ ω ∂wienerMeasure, (γ k) (s, ω) = σ k :=
    ae_all_iff.mpr hγ_ae_s
  have hall_β2 : ∀ᵐ s ∂μt, ∀ k : Fin d,
      Integrable (fun ω ↦ 2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2)
        wienerMeasure := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hβ_int : Integrable (fun z ↦ ((β k) z) ^ 2) (μt.prod wienerMeasure) :=
      ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (β k))).integrable_sq).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hγ_int : Integrable (fun z ↦ ((γ k) z) ^ 2) (μt.prod wienerMeasure) :=
      ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (γ k))).integrable_sq).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hβ_int.prod_right_ae,
      hγ_int.prod_right_ae] with s hs hβs hγs
    have hβ_lp : MemLp (fun ω ↦ (β k) (s, ω)) 2 wienerMeasure :=
      (memLp_two_iff_integrable_sq
        (predictableL2_slice_stronglyMeasurable (β k) s |>.mono
          (wienerFiltration.le s) |>.aestronglyMeasurable)).mpr hβs
    exact (((hu_mem k s (hs.2.trans htT)).const_mul 2).integrable_mul hβ_lp).add hγs
  have hrhs_simpl : ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∑ k : Fin d, ∫ ω, 2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2 ∂wienerMeasure)
      ∂brownianTimeMeasure =
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (2 * (∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure) -
          2 * D.ν * (∫ ω, ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure) +
          ∑ k : Fin d, (σ k) ^ 2) ∂brownianTimeMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hall_β, hall_γ, hall_β2]
      with s hs hβs hγs hi_s
    rw [← integral_finsetSum _ fun k _ ↦ hi_s k]
    have hae_ω : ∀ᵐ ω ∂wienerMeasure,
        (∑ k : Fin d, (2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2)) =
        2 * ⟪f (s : ℝ), u s ω⟫_ℝ -
          2 * D.ν * (∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2) +
          ∑ k : Fin d, (σ k) ^ 2 := by
      filter_upwards [ae_all_iff.mpr hβs, ae_all_iff.mpr hγs] with ω hωβ hωγ
      have hB_cancel : ∑ k : Fin d, (u s ω).ofLp k * (D.Bop (u s ω) (u s ω)).ofLp k = 0 := by
        have h := D.inner_Bop_self (u s ω) (u s ω)
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
        simpa [star_trivial] using h
      have hf_in : ⟪f (s : ℝ), u s ω⟫_ℝ = ∑ k : Fin d, (u s ω).ofLp k * (f (s : ℝ)).ofLp k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [star_trivial]
      calc ∑ k : Fin d, (2 * (u s ω).ofLp k * (β k) (s, ω) + ((γ k) (s, ω)) ^ 2)
          = ∑ k : Fin d, (2 * ((u s ω).ofLp k * (f (s : ℝ)).ofLp k) -
              2 * D.ν * (D.eig k * ((u s ω).ofLp k) ^ 2) -
              2 * ((u s ω).ofLp k * (D.Bop (u s ω) (u s ω)).ofLp k) + (σ k) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hωβ k, hωγ k]; ring
        _ = 2 * (∑ k : Fin d, (u s ω).ofLp k * (f (s : ℝ)).ofLp k) -
              2 * D.ν * (∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2) -
              2 * (∑ k : Fin d, (u s ω).ofLp k * (D.Bop (u s ω) (u s ω)).ofLp k) +
              ∑ k : Fin d, (σ k) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = _ := by rw [hB_cancel, mul_zero, sub_zero, hf_in]
    rw [integral_congr_ae hae_ω]
    have hsT : s ≤ T := hs.2.trans htT
    have hi_f : Integrable (fun ω ↦ 2 * ⟪f (s : ℝ), u s ω⟫_ℝ) wienerMeasure := by
      have heq : (fun ω ↦ 2 * ⟪f (s : ℝ), u s ω⟫_ℝ) =
          fun ω ↦ ∑ k : Fin d, (2 * (f (s : ℝ)).ofLp k) * (u s ω).ofLp k :=
        funext fun ω ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [star_trivial]; ring
      rw [heq]
      exact integrable_finsetSum _ fun k _ ↦
        ((hu_mem k s hsT).integrable one_le_two).const_mul _
    have hi_d : Integrable (fun ω ↦
        2 * D.ν * ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2) wienerMeasure :=
      (integrable_finsetSum _ fun k _ ↦
        (hu_mem k s hsT).integrable_sq.const_mul (D.eig k)).const_mul (2 * D.ν)
    rw [integral_add (f := fun ω ↦ 2 * ⟪f (s : ℝ), u s ω⟫_ℝ -
        2 * D.ν * ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2)
        (hi_f.sub hi_d) (integrable_const _),
      integral_sub hi_f hi_d, integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  -- 7. Split the final time integral over `Set.Ioc 0 t`
  have hint_d_t : Integrable (fun s : ℝ≥0 ↦
      ∫ ω, ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure) μt := by
    have heq : ∀ᵐ s ∂μt,
        (∫ ω, ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure) =
        ∑ k : Fin d, D.eig k * ∫ ω, ((u s ω).ofLp k) ^ 2 ∂wienerMeasure := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [integral_finsetSum _ fun k _ ↦
        (hu_mem k s (hs.2.trans htT)).integrable_sq.const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    exact (integrable_finsetSum _ fun k _ ↦ (hint_u_sq k).const_mul (D.eig k)).congr
      (heq.mono fun s hs ↦ hs.symm)
  have hint_f_t : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure) μt := by
    obtain ⟨tf, _, htf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).exists_isMaxOn
      ⟨0, le_rfl, t.coe_nonneg⟩ hf.norm.continuousOn
    let Mf : ℝ := ‖f tf‖
    have hsum_sq : Integrable (fun s : ℝ≥0 ↦ ∑ k : Fin d,
        ∫ ω, ((u s ω).ofLp k) ^ 2 ∂wienerMeasure) μt :=
      integrable_finsetSum _ fun k _ ↦ hint_u_sq k
    refine ((integrable_const (Mf ^ 2 / 2)).add (hsum_sq.const_mul (1 / 2 : ℝ))).mono' ?_ ?_
    · have hsm : StronglyMeasurable fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ⟪f (z.1 : ℝ), u z.1 z.2⟫_ℝ :=
        (hf.comp (NNReal.continuous_coe.comp continuous_fst)).stronglyMeasurable.inner hu_vec_sm
      exact hsm.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ≤ T := hs.2.trans htT
      have hfs : ‖f (s : ℝ)‖ ≤ Mf := htf ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
      have hu_norm_int : Integrable (fun ω ↦ ‖u s ω‖ ^ 2) wienerMeasure := by
        have heq : (fun ω ↦ ‖u s ω‖ ^ 2) = fun ω ↦ ∑ k : Fin d, ((u s ω).ofLp k) ^ 2 :=
          funext fun ω ↦ by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact integrable_finsetSum _ fun k _ ↦ (hu_mem k s hsT).integrable_sq
      have hle1 : |∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure| ≤
          ∫ ω, (Mf ^ 2 / 2 + (1 / 2 : ℝ) * ‖u s ω‖ ^ 2) ∂wienerMeasure := by
        calc |∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure|
            = ‖∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ω, ‖⟪f (s : ℝ), u s ω⟫_ℝ‖ ∂wienerMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ ω, (Mf ^ 2 / 2 + (1 / 2 : ℝ) * ‖u s ω‖ ^ 2) ∂wienerMeasure := by
              refine integral_mono ?_
                ((integrable_const _).add (hu_norm_int.const_mul _)) fun ω ↦ ?_
              · have heq : (fun ω ↦ ‖⟪f (s : ℝ), u s ω⟫_ℝ‖) =
                    fun ω ↦ |∑ k : Fin d, (u s ω).ofLp k * (f (s : ℝ)).ofLp k| :=
                  funext fun ω ↦ by
                    rw [Real.norm_eq_abs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
                    simp [star_trivial]
                rw [heq]
                exact (integrable_finsetSum _ fun k _ ↦
                  ((hu_mem k s hsT).integrable one_le_two).mul_const _).abs
              · rw [Real.norm_eq_abs]
                have hcs := (abs_real_inner_le_norm (f (s : ℝ)) (u s ω)).trans
                  (mul_le_mul_of_nonneg_right hfs (norm_nonneg _))
                nlinarith [sq_nonneg (Mf - ‖u s ω‖)]
      rw [Real.norm_eq_abs]
      refine hle1.trans_eq ?_
      rw [integral_add (integrable_const _) (hu_norm_int.const_mul _),
        integral_const, integral_const_mul]
      simp only [probReal_univ, one_smul]
      congr 2
      have heq : (fun ω ↦ ‖u s ω‖ ^ 2) = fun ω ↦ ∑ k : Fin d, ((u s ω).ofLp k) ^ 2 :=
        funext fun ω ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [heq, integral_finsetSum _ fun k _ ↦ (hu_mem k s hsT).integrable_sq]
  rw [hrhs_simpl,
    integral_add (f := fun s : ℝ≥0 ↦ 2 * (∫ ω, ⟪f (s : ℝ), u s ω⟫_ℝ ∂wienerMeasure) -
        2 * D.ν * (∫ ω, ∑ k : Fin d, D.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure))
      ((hint_f_t.const_mul 2).sub (hint_d_t.const_mul (2 * D.ν))) (integrable_const _),
    integral_sub (hint_f_t.const_mul 2) (hint_d_t.const_mul (2 * D.ν)),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, Measure.real,
    hmeas_t_val] at hsum_rhs
  linarith

end WienerStochasticNS

end OptimizationDynamics.PDE.Parabolic.StochasticNavierStokes

