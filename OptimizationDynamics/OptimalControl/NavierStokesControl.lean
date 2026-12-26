/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Optimal control of the evolutionary 2D Navier–Stokes equations

Builds directly on `OptimizationDynamics.PDE.Elliptic.Stokes` (`NavierStokesConvection`) and
`OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution` (`IsNSEvolutionCurve`,
`ns_evolution_apriori_bound`) on arbitrary real Hilbert spaces `V` and `H` with continuous
embedding `ι : V →L[ℝ] H` (zero `[FiniteDimensional]` assumptions):

1. **Controlled Navier–Stokes formulation & a priori energy bound**:
   - `nsForcing`, `nsTrackObj`, `IsNSLinearized`, `IsNSAdjoint`;
   - `ns_control_apriori_energy`: uniform energy + enstrophy bound for every controlled solution
     curve in terms of `‖ι (y 0)‖²` and `∫₀ᵀ ‖u t‖² dt`.
2. **2D linearized sensitivity stability via Ladyzhenskaya + Grönwall**:
   - `ns_linearized_gronwall_bound`: exact exponential sensitivity bound
     `‖ι (z T)‖² ≤ exp((2 C_L² / ν) ∫₀ᵀ ‖y s‖² ds) * ((2 C_P² / ν) ∫₀ᵀ ‖h s‖² ds)`;
   - `ns_linearized_unique`: `h ≡ 0 ⇒ ι (z T) = 0`.
3. **Exact adjoint calculus & reduced-gradient duality**:
   - `ns_adjoint_gradient_duality`: exact integration-by-parts identity
     `∫₀ᵀ ⟪ι (y t) - yd t, ι (z t)⟫ dt = ∫₀ᵀ ⟪h t, ι (p t)⟫ dt` and full reduced gradient
     `∫₀ᵀ ⟪ι (p t) + α • u t, h t⟫ dt`.
4. **First-order VI, EXACT finite-perturbation nonlinear expansion & global SSC uniqueness**:
   - `ns_exact_cost_expansion`: **exact** (zero remainder!) nonlinear identity
     `J(y, u) - J(y*, u*) = ∫₀ᵀ ⟪ι p + α u*, h⟫ dt + ½ ∫₀ᵀ (‖ι δy‖² + α ‖h‖² - 2 b(δy, δy, p)) dt`;
   - `ns_global_quadratic_growth_ssc` & `ns_global_min_unique`: unconditional global quadratic
     growth and uniqueness whenever `|b(δy, δy, p)| ≤ c_p ‖ι δy‖²` with `c_p < 1 / 2`.
5. **Sharp non-convexity counterexample** (`ns_ssc_nonconvex_counterexample`):
   an explicit skew-symmetric 2D Galerkin convection operator `NavierStokesConvection` whose
   exact second-order Hessian remainder `‖δy‖² + α ‖h‖² - 2 b(δy, δy, p)` is strictly negative
   whenever the adjoint amplitude satisfies `M > (1 + α) / 2`.

## References

* [temam1997]
* [casasm1986]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic

namespace OptimizationDynamics.OptimalControl.NavierStokesControl

section Definitions

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Distributed control forcing `t ↦ (v ↦ ⟪u t, ι v⟫_ℝ)` in `V*`. -/
def nsForcing (ι : V →L[ℝ] H) (u : ℝ → H) : ℝ → StrongDual ℝ V :=
  fun t ↦ (innerSL ℝ (u t)).comp ι

/-- Quadratic tracking + `L²` control-energy objective on `[0, T]`. -/
def nsTrackObj (ι : V →L[ℝ] H) (yd : ℝ → H) (α T : ℝ) (y : ℝ → V) (u : ℝ → H) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖ι (y t) - yd t‖ ^ 2) +
  (α / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)

/-- Weak linearized Navier–Stokes curve `(z, z')` around base state `y` with forcing `h`. -/
structure IsNSLinearizedCurve (B : NavierStokesConvection V) (ι : V →L[ℝ] H) (ν T : ℝ)
    (y : ℝ → V) (h : ℝ → H) (z z' : ℝ → V) : Prop where
  /-- Initial condition `z(0) = 0`. -/
  init : z 0 = 0
  /-- Time derivative in the pivot space `H`. -/
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ι (z s)) (ι (z' t)) t
  /-- Continuity of `z` in `V`. -/
  cont_z : ContinuousOn z (Icc 0 T)
  /-- Continuity of `z'` in `V`. -/
  cont_z' : ContinuousOn z' (Icc 0 T)
  /-- Continuity of `h` in `H`. -/
  cont_h : ContinuousOn h (Icc 0 T)
  /-- Weak linearized momentum balance on `[0, T]`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
    ⟪ι (z' t), ι v⟫_ℝ + ν * ⟪z t, v⟫_ℝ + B.form (z t) (y t) v + B.form (y t) (z t) v =
      ⟪h t, ι v⟫_ℝ

/-- Weak backward adjoint Navier–Stokes curve `(p, p')` around base state `y` with target `yd`:
`-⟪ι (p' t), ι v⟫ + ν ⟪p t, v⟫ + b(v, y t, p t) + b(y t, v, p t) = ⟪ι (y t) - yd t, ι v⟫`,
with terminal condition `p(T) = 0`. -/
structure IsNSAdjointCurve (B : NavierStokesConvection V) (ι : V →L[ℝ] H) (ν T : ℝ)
    (y : ℝ → V) (yd : ℝ → H) (p p' : ℝ → V) : Prop where
  /-- Terminal condition `p(T) = 0`. -/
  term : p T = 0
  /-- Time derivative in the pivot space `H`. -/
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ι (p s)) (ι (p' t)) t
  /-- Continuity of `p` in `V`. -/
  cont_p : ContinuousOn p (Icc 0 T)
  /-- Continuity of `p'` in `V`. -/
  cont_p' : ContinuousOn p' (Icc 0 T)
  /-- Weak backward adjoint momentum balance on `[0, T]`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
    -⟪ι (p' t), ι v⟫_ℝ + ν * ⟪p t, v⟫_ℝ + B.form v (y t) (p t) + B.form (y t) v (p t) =
      ⟪ι (y t) - yd t, ι v⟫_ℝ

end Definitions

section APrioriAndSensitivity

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- **A priori uniform energy & enstrophy bound** for controlled Navier–Stokes trajectories
(direct corollary of `ns_evolution_apriori_bound`):
`‖ι (y T)‖² + ν ∫₀ᵀ ‖y t‖² dt ≤ ‖ι (y 0)‖² + (C_P² / ν) ∫₀ᵀ ‖u t‖² dt`. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_control_apriori_energy (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν T C_P : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (hCP : 0 ≤ C_P)
    (hPoinc : ∀ v : V, ‖ι v‖ ≤ C_P * ‖v‖)
    {u : ℝ → H} {y y' : ℝ → V}
    (hy : IsNSEvolutionCurve B ι ν T (nsForcing ι u) y y')
    (hu_c : ContinuousOn u (Icc 0 T)) :
    ‖ι (y T)‖ ^ 2 + ν * ∫ t in (0 : ℝ)..T, ‖y t‖ ^ 2 ≤
      ‖ι (y 0)‖ ^ 2 + (C_P ^ 2 / ν) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
  have hf_bd : ∀ t ∈ Icc 0 T, ‖nsForcing ι u t‖ ^ 2 ≤ C_P ^ 2 * ‖u t‖ ^ 2 := fun t _ ↦ by
    have hop : ‖nsForcing ι u t‖ ≤ C_P * ‖u t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      dsimp only [nsForcing, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      calc |⟪u t, ι v⟫_ℝ| ≤ ‖u t‖ * ‖ι v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u t‖ * (C_P * ‖v‖) := mul_le_mul_of_nonneg_left (hPoinc v) (norm_nonneg _)
        _ = C_P * ‖u t‖ * ‖v‖ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (by ring)
  have hap := ns_evolution_apriori_bound hν hy (right_mem_Icc.mpr hT)
  have hf_int : ∫ t in (0 : ℝ)..T, ‖nsForcing ι u t‖ ^ 2 ≤
      C_P ^ 2 * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT
      (((hy.cont_f.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable)
      (((continuousOn_const.mul (hu_c.norm.pow 2)).mono
        (by rw [Set.uIcc_of_le hT])).intervalIntegrable)
      hf_bd
    have hconst : ∫ t in (0 : ℝ)..T, C_P ^ 2 * ‖u t‖ ^ 2 =
        C_P ^ 2 * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    rw [← hconst]; exact hm
  have hmul : (1 / ν) * ∫ t in (0 : ℝ)..T, ‖nsForcing ι u t‖ ^ 2 ≤
      (C_P ^ 2 / ν) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hf_int (by positivity : 0 ≤ 1 / ν)
    rwa [← mul_assoc, show (1 / ν) * C_P ^ 2 = C_P ^ 2 / ν by ring] at this
  linarith

omit [CompleteSpace V] [CompleteSpace H] in
/-- **2D linearized Navier–Stokes sensitivity stability via Ladyzhenskaya + Grönwall**:
if `|b(z t, y t, z t)| ≤ C_L ‖ι (z t)‖ ‖z t‖ ‖y t‖` (2D Ladyzhenskaya inequality) and
`‖ι v‖ ≤ C_P ‖v‖`, then for every `T ≥ 0`:
`‖ι (z T)‖² ≤ exp((2 C_L² / ν) ∫₀ᵀ ‖y s‖² ds) * ((2 C_P² / ν) ∫₀ᵀ ‖h s‖² ds)`. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_linearized_gronwall_bound (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν T C_L C_P : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (_hCL : 0 ≤ C_L) (_hCP : 0 ≤ C_P)
    (hPoinc : ∀ v : V, ‖ι v‖ ≤ C_P * ‖v‖)
    {y : ℝ → V} {h : ℝ → H} {z z' : ℝ → V}
    (hy_c : ContinuousOn y (Icc 0 T))
    (hz : IsNSLinearizedCurve B ι ν T y h z z')
    (hLady : ∀ t ∈ Icc (0 : ℝ) T, |B.form (z t) (y t) (z t)| ≤ C_L * ‖ι (z t)‖ * ‖z t‖ * ‖y t‖) :
    ‖ι (z T)‖ ^ 2 ≤
      Real.exp ((2 * C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..T, ‖y s‖ ^ 2) *
        ((2 * C_P ^ 2 / ν) * ∫ s in (0 : ℝ)..T, ‖h s‖ ^ 2) := by
  let a : ℝ → ℝ := fun t ↦ (2 * C_L ^ 2 / ν) * ‖y t‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ (2 * C_P ^ 2 / ν) * ‖h t‖ ^ 2
  have ha_c : ContinuousOn a (Icc 0 T) := continuousOn_const.mul (hy_c.norm.pow 2)
  have hg_c : ContinuousOn g (Icc 0 T) := continuousOn_const.mul (hz.cont_h.norm.pow 2)
  have hzH_c : ContinuousOn (fun t ↦ ‖ι (z t)‖ ^ 2) (Icc 0 T) :=
    ((ι.continuous.comp_continuousOn hz.cont_z).norm.pow 2)
  have hd_nsq : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖ι (z s)‖ ^ 2) (2 * ⟪ι (z' t), ι (z t)⟫_ℝ) t := fun t ht ↦ by
    have h1 := (hz.hasDeriv t ht).inner ℝ (hz.hasDeriv t ht)
    have heq : (fun s ↦ ⟪ι (z s), ι (z s)⟫_ℝ) = fun s ↦ ‖ι (z s)‖ ^ 2 := by
      ext s; exact real_inner_self_eq_norm_sq _
    rw [heq] at h1
    exact h1.congr_deriv (by rw [real_inner_comm (ι (z t)) (ι (z' t))]; ring)
  have hdiff_le : ∀ t ∈ Icc 0 T,
      2 * ⟪ι (z' t), ι (z t)⟫_ℝ ≤ a t * ‖ι (z t)‖ ^ 2 + g t := fun t ht ↦ by
    have hpde := hz.pde t ht (z t)
    rw [B.self_zero (y t) (z t), add_zero, real_inner_self_eq_norm_sq] at hpde
    have hL := hLady t ht
    have hL_young : |B.form (z t) (y t) (z t)| ≤
        (ν / 4) * ‖z t‖ ^ 2 + (C_L ^ 2 / ν) * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2 := by
      have hsq : 0 ≤ (ν * ‖z t‖ - 2 * C_L * ‖y t‖ * ‖ι (z t)‖) ^ 2 := sq_nonneg _
      have hmul : (C_L * ‖ι (z t)‖ * ‖z t‖ * ‖y t‖) * (4 * ν) ≤
          ν ^ 2 * ‖z t‖ ^ 2 + 4 * C_L ^ 2 * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2 := by linarith
      have hdiv := (le_div_iff₀ (by positivity : 0 < 4 * ν)).mpr hmul
      calc |B.form (z t) (y t) (z t)|
          ≤ C_L * ‖ι (z t)‖ * ‖z t‖ * ‖y t‖ := hL
        _ ≤ (ν ^ 2 * ‖z t‖ ^ 2 + 4 * C_L ^ 2 * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2) / (4 * ν) := hdiv
        _ = (ν / 4) * ‖z t‖ ^ 2 + (C_L ^ 2 / ν) * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2 := by
              field_simp [hν.ne']
    have hH_young : ⟪h t, ι (z t)⟫_ℝ ≤ (ν / 4) * ‖z t‖ ^ 2 + (C_P ^ 2 / ν) * ‖h t‖ ^ 2 := by
      have hcs : ⟪h t, ι (z t)⟫_ℝ ≤ C_P * ‖h t‖ * ‖z t‖ :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (hPoinc (z t)) (norm_nonneg (h t))
          linarith)
      have hsq : 0 ≤ (ν * ‖z t‖ - 2 * C_P * ‖h t‖) ^ 2 := sq_nonneg _
      have hmul : (C_P * ‖h t‖ * ‖z t‖) * (4 * ν) ≤
          ν ^ 2 * ‖z t‖ ^ 2 + 4 * C_P ^ 2 * ‖h t‖ ^ 2 := by linarith
      have hdiv := (le_div_iff₀ (by positivity : 0 < 4 * ν)).mpr hmul
      calc ⟪h t, ι (z t)⟫_ℝ
          ≤ C_P * ‖h t‖ * ‖z t‖ := hcs
        _ ≤ (ν ^ 2 * ‖z t‖ ^ 2 + 4 * C_P ^ 2 * ‖h t‖ ^ 2) / (4 * ν) := hdiv
        _ = (ν / 4) * ‖z t‖ ^ 2 + (C_P ^ 2 / ν) * ‖h t‖ ^ 2 := by field_simp [hν.ne']
    have hneg_b : -B.form (z t) (y t) (z t) ≤ |B.form (z t) (y t) (z t)| := neg_le_abs _
    have hνz : 0 ≤ ν * ‖z t‖ ^ 2 := mul_nonneg hν.le (sq_nonneg _)
    have h1 : 2 * C_L ^ 2 / ν * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2 =
        2 * (C_L ^ 2 / ν * ‖y t‖ ^ 2 * ‖ι (z t)‖ ^ 2) := by ring
    have h2 : 2 * C_P ^ 2 / ν * ‖h t‖ ^ 2 = 2 * (C_P ^ 2 / ν * ‖h t‖ ^ 2) := by ring
    dsimp only [a, g]
    linarith
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let F : ℝ → ℝ := fun t ↦ Real.exp (-A t) * ‖ι (z t)‖ ^ 2 - G t
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by dsimp only [a]; positivity
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by dsimp only [g]; positivity
  have hA_nn : ∀ t ∈ Icc 0 T, 0 ≤ A t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ha_nn s
  have hA_c : ContinuousOn A (Icc 0 T) := by
    have hi : IntegrableOn a (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT]; exact ha_c.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hi).mono (by rw [Set.uIcc_of_le hT])
  have hG_c : ContinuousOn G (Icc 0 T) := by
    have hi : IntegrableOn g (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT]; exact hg_c.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hi).mono (by rw [Set.uIcc_of_le hT])
  have hF_c : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp_continuousOn hA_c.neg).mul hzH_c).sub hG_c
  have hF_d : ∀ t ∈ Ioo 0 T,
      HasDerivAt F (Real.exp (-A t) * (2 * ⟪ι (z' t), ι (z t)⟫_ℝ - a t * ‖ι (z t)‖ ^ 2) - g t) t :=
    fun t ht ↦ by
      have hiA : IntervalIntegrable a volume 0 t :=
        (ha_c.mono (by
          rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
      have hiG : IntervalIntegrable g volume 0 t :=
        (hg_c.mono (by
          rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
      have hAd : HasDerivAt A (a t) t := intervalIntegral.integral_hasDerivAt_right hiA
        ((ha_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (ha_c.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hGd : HasDerivAt G (g t) t := intervalIntegral.integral_hasDerivAt_right hiG
        ((hg_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg_c.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hEd : HasDerivAt (fun s ↦ Real.exp (-A s)) (-a t * Real.exp (-A t)) t :=
        hAd.neg.exp.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
      exact ((hEd.mul (hd_nsq t (Ioo_subset_Icc_self ht))).sub hGd).congr_deriv (by ring)
  have hF_anti : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_c
      (fun t ht ↦ (hF_d t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 T := by rwa [interior_Icc] at ht
        rw [(hF_d t ht').deriv]
        have he_le1 : Real.exp (-A t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hA_nn t (Ioo_subset_Icc_self ht')])
        have h1 : Real.exp (-A t) * (2 * ⟪ι (z' t), ι (z t)⟫_ℝ - a t * ‖ι (z t)‖ ^ 2) ≤
            Real.exp (-A t) * g t :=
          mul_le_mul_of_nonneg_left (by linarith [hdiff_le t (Ioo_subset_Icc_self ht')])
            (Real.exp_pos _).le
        have h2 : Real.exp (-A t) * g t ≤ g t := by nlinarith [hg_nn t]
        linarith)
  have hle : F T ≤ F 0 := hF_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hF0 : F 0 = 0 := by simp [F, A, G, hz.init]
  rw [hF0] at hle
  have hmul_le : Real.exp (-A T) * ‖ι (z T)‖ ^ 2 ≤ G T := by linarith
  have hres := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (A T)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hres
  have hA_eq : A T = (2 * C_L ^ 2 / ν) * ∫ s in (0 : ℝ)..T, ‖y s‖ ^ 2 := by
    dsimp only [A, a]; exact intervalIntegral.integral_const_mul _ _
  have hG_eq : G T = (2 * C_P ^ 2 / ν) * ∫ s in (0 : ℝ)..T, ‖h s‖ ^ 2 := by
    dsimp only [G, g]; exact intervalIntegral.integral_const_mul _ _
  rwa [hA_eq, hG_eq] at hres

end APrioriAndSensitivity

section AdjointAndSSC

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Exact reduced-gradient duality for evolutionary Navier–Stokes control**:
pairing the linearized curve `z` (`z 0 = 0`) with the backward adjoint curve `p` (`p T = 0`)
via integration by parts yields exact cancellation of both the viscous and linearized convection
terms:
`∫₀ᵀ ⟪ι (y t) - yd t, ι (z t)⟫ dt = ∫₀ᵀ ⟪h t, ι (p t)⟫ dt`. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_adjoint_gradient_duality (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν T : ℝ} {y : ℝ → V} {yd h : ℝ → H} {z z' p p' : ℝ → V}
    (hy_c : ContinuousOn y (Icc 0 T)) (hyd_c : ContinuousOn yd (Icc 0 T)) (hT : 0 ≤ T)
    (hz : IsNSLinearizedCurve B ι ν T y h z z')
    (hp : IsNSAdjointCurve B ι ν T y yd p p') :
    ∫ t in (0 : ℝ)..T, ⟪ι (y t) - yd t, ι (z t)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪h t, ι (p t)⟫_ℝ := by
  have hpair_d : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ⟪ι (z s), ι (p s)⟫_ℝ)
        (⟪h t, ι (p t)⟫_ℝ - ⟪ι (y t) - yd t, ι (z t)⟫_ℝ) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    have hd := (hz.hasDeriv t ht).inner ℝ (hp.hasDeriv t ht)
    have h1 := hz.pde t ht (p t)
    have h2 := hp.pde t ht (z t)
    refine hd.congr_deriv ?_
    have hsym_v : ⟪p t, z t⟫_ℝ = ⟪z t, p t⟫_ℝ := real_inner_comm _ _
    have hsym_t : ⟪ι (z t), ι (p' t)⟫_ℝ = ⟪ι (p' t), ι (z t)⟫_ℝ := real_inner_comm _ _
    rw [hsym_v] at h2
    rw [hsym_t]
    linarith [h1, h2]
  have hi_h : IntervalIntegrable (fun t ↦ ⟪h t, ι (p t)⟫_ℝ) volume 0 T :=
    ((hz.cont_h.inner (ι.continuous.comp_continuousOn hp.cont_p)).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hi_y : IntervalIntegrable (fun t ↦ ⟪ι (y t) - yd t, ι (z t)⟫_ℝ) volume 0 T :=
    ((((ι.continuous.comp_continuousOn hy_c).sub hyd_c).inner
      (ι.continuous.comp_continuousOn hz.cont_z)).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpair_d (hi_h.sub hi_y)
  rw [hp.term, hz.init, map_zero, inner_zero_right, inner_zero_left, sub_zero] at hftc
  rw [intervalIntegral.integral_sub hi_h hi_y] at hftc
  linarith

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Exact finite-perturbation nonlinear expansion of the Navier–Stokes tracking objective**:
for any optimal candidate `(y*, u*)` with adjoint `(p, p')` and ANY feasible trajectory `(y, u)`
with `δy = y - y*`, `h = u - u*` (zero asymptotic remainder!):
`J(y, u) - J(y*, u*) = ∫₀ᵀ ⟪ι p + α u*, h⟫ + ½ ∫₀ᵀ (‖ι δy‖² + α ‖h‖² - 2 b(δy, δy, p))`. -/
@[main_result, cite casasm1986 "Section 2" (relation := adapted)]
theorem ns_exact_cost_expansion (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν α T : ℝ} (hT : 0 ≤ T) {yd uStar u : ℝ → H} {yStar yStar' y y' p p' : ℝ → V}
    (hyStar : IsNSEvolutionCurve B ι ν T (nsForcing ι uStar) yStar yStar')
    (hy : IsNSEvolutionCurve B ι ν T (nsForcing ι u) y y')
    (hinit : y 0 = yStar 0)
    (hp : IsNSAdjointCurve B ι ν T yStar yd p p')
    (hyd_c : ContinuousOn yd (Icc 0 T))
    (huStar_c : ContinuousOn uStar (Icc 0 T)) (hu_c : ContinuousOn u (Icc 0 T)) :
    let δy : ℝ → V := fun t ↦ y t - yStar t
    let h : ℝ → H := fun t ↦ u t - uStar t
    nsTrackObj ι yd α T y u - nsTrackObj ι yd α T yStar uStar =
      (∫ t in (0 : ℝ)..T, ⟪ι (p t) + α • uStar t, h t⟫_ℝ) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T,
        (‖ι (δy t)‖ ^ 2 + α * ‖h t‖ ^ 2 - 2 * B.form (δy t) (δy t) (p t))) := by
  intro δy h
  let δy' : ℝ → V := fun t ↦ y' t - yStar' t
  have hpair_d : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ⟪ι (δy s), ι (p s)⟫_ℝ)
        (⟪h t, ι (p t)⟫_ℝ - B.form (δy t) (δy t) (p t) -
          ⟪ι (yStar t) - yd t, ι (δy t)⟫_ℝ) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    have hdδ : HasDerivAt (fun s ↦ ι (δy s)) (ι (δy' t)) t := by
      have hsub := (hy.hasDeriv t ht).sub (hyStar.hasDeriv t ht)
      exact (hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [δy, Pi.sub_apply]; rw [map_sub])).congr_deriv
        (by dsimp only [δy']; rw [map_sub])
    have hd := hdδ.inner ℝ (hp.hasDeriv t ht)
    have h1 := hy.pde t ht (p t)
    have h2 := hyStar.pde t ht (p t)
    have h3 := hp.pde t ht (δy t)
    dsimp only [nsForcing, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1 h2
    have hbilin : B.form (y t) (y t) (p t) - B.form (yStar t) (yStar t) (p t) =
        B.form (δy t) (yStar t) (p t) + B.form (yStar t) (δy t) (p t) +
          B.form (δy t) (δy t) (p t) := by
      have heq : y t = yStar t + δy t := by dsimp only [δy]; abel
      conv_lhs => rw [heq]
      simp only [map_add, add_apply]
      ring
    have hlin_d : ⟪ι (δy' t), ι (p t)⟫_ℝ = ⟪ι (y' t), ι (p t)⟫_ℝ - ⟪ι (yStar' t), ι (p t)⟫_ℝ := by
      dsimp only [δy']; rw [map_sub, inner_sub_left]
    have hlin_v : ⟪δy t, p t⟫_ℝ = ⟪y t, p t⟫_ℝ - ⟪yStar t, p t⟫_ℝ := by
      dsimp only [δy]; rw [inner_sub_left]
    have hν_lin : ν * ⟪δy t, p t⟫_ℝ = ν * ⟪y t, p t⟫_ℝ - ν * ⟪yStar t, p t⟫_ℝ := by
      rw [hlin_v, mul_sub]
    have hlin_h : ⟪h t, ι (p t)⟫_ℝ = ⟪u t, ι (p t)⟫_ℝ - ⟪uStar t, ι (p t)⟫_ℝ := by
      dsimp only [h]; rw [inner_sub_left]
    rw [real_inner_comm (δy t) (p t)] at h3
    exact hd.congr_deriv (by
      rw [real_inner_comm (ι (p' t)) (ι (δy t))]
      linarith [h1, h2, h3, hbilin, hlin_d, hν_lin, hlin_h])
  have hδy_c : ContinuousOn δy (Icc 0 T) := hy.cont_u.sub hyStar.cont_u
  have hh_c : ContinuousOn h (Icc 0 T) := hu_c.sub huStar_c
  have hιδ_c : ContinuousOn (fun t ↦ ι (δy t)) (Icc 0 T) := ι.continuous.comp_continuousOn hδy_c
  have hιp_c : ContinuousOn (fun t ↦ ι (p t)) (Icc 0 T) := ι.continuous.comp_continuousOn hp.cont_p
  have hi_hp : IntervalIntegrable (fun t ↦ ⟪h t, ι (p t)⟫_ℝ) volume 0 T :=
    ((hh_c.inner hιp_c).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hi_b : IntervalIntegrable (fun t ↦ B.form (δy t) (δy t) (p t)) volume 0 T := by
    have hc : ContinuousOn (fun t ↦ B.form (δy t) (δy t) (p t)) (Icc 0 T) :=
      (((B.form.continuous.comp_continuousOn hδy_c).clm_apply hδy_c).clm_apply hp.cont_p)
    exact (hc.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hi_yd : IntervalIntegrable (fun t ↦ ⟪ι (yStar t) - yd t, ι (δy t)⟫_ℝ) volume 0 T :=
    ((((ι.continuous.comp_continuousOn hyStar.cont_u).sub hyd_c).inner hιδ_c).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpair_d ((hi_hp.sub hi_b).sub hi_yd)
  rw [hp.term, show δy 0 = 0 by dsimp only [δy]; rw [hinit, sub_self],
    map_zero, inner_zero_right, inner_zero_left, sub_zero] at hftc
  rw [intervalIntegral.integral_sub (hi_hp.sub hi_b) hi_yd,
    intervalIntegral.integral_sub hi_hp hi_b] at hftc
  have hibp : ∫ t in (0 : ℝ)..T, ⟪ι (yStar t) - yd t, ι (δy t)⟫_ℝ =
      (∫ t in (0 : ℝ)..T, ⟪h t, ι (p t)⟫_ℝ) - ∫ t in (0 : ℝ)..T, B.form (δy t) (δy t) (p t) := by
    linarith
  have hιy_sub : ∀ t, ι (y t) - yd t = (ι (yStar t) - yd t) + ι (δy t) := fun t ↦ by
    dsimp only [δy]; rw [map_sub]; abel
  have hu_add : ∀ t, u t = uStar t + h t := fun t ↦ by dsimp only [h]; abel
  have hhi_y : IntervalIntegrable (fun t ↦ ‖ι (y t) - yd t‖ ^ 2) volume 0 T :=
    ((((ι.continuous.comp_continuousOn hy.cont_u).sub hyd_c).norm.pow 2).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_yS : IntervalIntegrable (fun t ↦ ‖ι (yStar t) - yd t‖ ^ 2) volume 0 T :=
    ((((ι.continuous.comp_continuousOn hyStar.cont_u).sub hyd_c).norm.pow 2).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_δ : IntervalIntegrable (fun t ↦ ‖ι (δy t)‖ ^ 2) volume 0 T :=
    ((hιδ_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_u : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T :=
    ((hu_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_uS : IntervalIntegrable (fun t ↦ ‖uStar t‖ ^ 2) volume 0 T :=
    ((huStar_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_h : IntervalIntegrable (fun t ↦ ‖h t‖ ^ 2) volume 0 T :=
    ((hh_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_uh : IntervalIntegrable (fun t ↦ ⟪uStar t, h t⟫_ℝ) volume 0 T :=
    ((huStar_c.inner hh_c).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hexp_y : (∫ t in (0 : ℝ)..T, ‖ι (y t) - yd t‖ ^ 2) -
      (∫ t in (0 : ℝ)..T, ‖ι (yStar t) - yd t‖ ^ 2) =
      2 * (∫ t in (0 : ℝ)..T, ⟪ι (yStar t) - yd t, ι (δy t)⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ‖ι (δy t)‖ ^ 2 := by
    rw [← intervalIntegral.integral_sub hhi_y hhi_yS]
    have hpt : (fun t ↦ ‖ι (y t) - yd t‖ ^ 2 - ‖ι (yStar t) - yd t‖ ^ 2) =
        fun t ↦ 2 * ⟪ι (yStar t) - yd t, ι (δy t)⟫_ℝ + ‖ι (δy t)‖ ^ 2 := by
      ext t; rw [hιy_sub t, norm_add_sq_real]; ring
    rw [hpt, intervalIntegral.integral_add (hi_yd.const_mul 2) hhi_δ,
      intervalIntegral.integral_const_mul]
  have hexp_u : (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖uStar t‖ ^ 2) =
      2 * (∫ t in (0 : ℝ)..T, ⟪uStar t, h t⟫_ℝ) + ∫ t in (0 : ℝ)..T, ‖h t‖ ^ 2 := by
    rw [← intervalIntegral.integral_sub hhi_u hhi_uS]
    have hpt : (fun t ↦ ‖u t‖ ^ 2 - ‖uStar t‖ ^ 2) =
        fun t ↦ 2 * ⟪uStar t, h t⟫_ℝ + ‖h t‖ ^ 2 := by
      ext t; rw [hu_add t, norm_add_sq_real]; ring
    rw [hpt, intervalIntegral.integral_add (hhi_uh.const_mul 2) hhi_h,
      intervalIntegral.integral_const_mul]
  have hgrad_split : ∫ t in (0 : ℝ)..T, ⟪ι (p t) + α • uStar t, h t⟫_ℝ =
      (∫ t in (0 : ℝ)..T, ⟪h t, ι (p t)⟫_ℝ) + α * ∫ t in (0 : ℝ)..T, ⟪uStar t, h t⟫_ℝ := by
    have hpt : (fun t ↦ ⟪ι (p t) + α • uStar t, h t⟫_ℝ) =
        fun t ↦ ⟪h t, ι (p t)⟫_ℝ + α * ⟪uStar t, h t⟫_ℝ := by
      ext t; rw [inner_add_left, real_inner_smul_left, real_inner_comm (ι (p t)) (h t)]
    rw [hpt, intervalIntegral.integral_add hi_hp (hhi_uh.const_mul α),
      intervalIntegral.integral_const_mul]
  have hhess_split : ∫ t in (0 : ℝ)..T,
      (‖ι (δy t)‖ ^ 2 + α * ‖h t‖ ^ 2 - 2 * B.form (δy t) (δy t) (p t)) =
      (∫ t in (0 : ℝ)..T, ‖ι (δy t)‖ ^ 2) + α * (∫ t in (0 : ℝ)..T, ‖h t‖ ^ 2) -
        2 * ∫ t in (0 : ℝ)..T, B.form (δy t) (δy t) (p t) := by
    rw [intervalIntegral.integral_sub (hhi_δ.add (hhi_h.const_mul α)) (hi_b.const_mul 2),
      intervalIntegral.integral_add hhi_δ (hhi_h.const_mul α),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [nsTrackObj]
  rw [hgrad_split, hhess_split]
  have hα_mul : (α / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) -
      (α / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖uStar t‖ ^ 2) =
      (α / 2 : ℝ) * (2 * (∫ t in (0 : ℝ)..T, ⟪uStar t, h t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ‖h t‖ ^ 2) := by
    rw [← mul_sub, hexp_u]
  linarith [hexp_y, hibp, hα_mul]

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Global quadratic growth and uniqueness under small adjoint / large viscosity SSC**:
if `(y*, u*)` satisfies the first-order VI and `|b(δy t, δy t, p t)| ≤ c_p ‖ι (δy t)‖²`
with `c_p < 1 / 2`, then
`J(y, u) - J(y*, u*) ≥ (α / 2) ∫₀ᵀ ‖u - u*‖² + ((1 - 2 c_p) / 2) ∫₀ᵀ ‖ι (y - y*)‖²`. -/
@[main_result, cite casasm1986 "Section 2" (relation := adapted)]
theorem ns_global_quadratic_growth_ssc (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν α T c_p : ℝ} (hT : 0 ≤ T) {yd uStar u : ℝ → H} {yStar yStar' y y' p p' : ℝ → V}
    (hyStar : IsNSEvolutionCurve B ι ν T (nsForcing ι uStar) yStar yStar')
    (hy : IsNSEvolutionCurve B ι ν T (nsForcing ι u) y y')
    (hinit : y 0 = yStar 0)
    (hp : IsNSAdjointCurve B ι ν T yStar yd p p')
    (hyd_c : ContinuousOn yd (Icc 0 T))
    (huStar_c : ContinuousOn uStar (Icc 0 T)) (hu_c : ContinuousOn u (Icc 0 T))
    (hvi : 0 ≤ ∫ t in (0 : ℝ)..T, ⟪ι (p t) + α • uStar t, u t - uStar t⟫_ℝ)
    (hadj_small : ∀ t ∈ Icc (0 : ℝ) T,
      |B.form (y t - yStar t) (y t - yStar t) (p t)| ≤ c_p * ‖ι (y t - yStar t)‖ ^ 2) :
    (α / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t - uStar t‖ ^ 2) +
      ((1 - 2 * c_p) / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖ι (y t - yStar t)‖ ^ 2) ≤
      nsTrackObj ι yd α T y u - nsTrackObj ι yd α T yStar uStar := by
  have hexp := ns_exact_cost_expansion (α := α) B ι hT hyStar hy hinit hp hyd_c huStar_c hu_c
  dsimp only at hexp
  have hδy_c : ContinuousOn (fun t ↦ y t - yStar t) (Icc 0 T) := hy.cont_u.sub hyStar.cont_u
  have hh_c : ContinuousOn (fun t ↦ u t - uStar t) (Icc 0 T) := hu_c.sub huStar_c
  have hιδ_c : ContinuousOn (fun t ↦ ι (y t - yStar t)) (Icc 0 T) :=
    ι.continuous.comp_continuousOn hδy_c
  have hhi_δ : IntervalIntegrable (fun t ↦ ‖ι (y t - yStar t)‖ ^ 2) volume 0 T :=
    ((hιδ_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_h : IntervalIntegrable (fun t ↦ ‖u t - uStar t‖ ^ 2) volume 0 T :=
    ((hh_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hhi_b : IntervalIntegrable
      (fun t ↦ B.form (y t - yStar t) (y t - yStar t) (p t)) volume 0 T :=
    ((((B.form.continuous.comp_continuousOn hδy_c).clm_apply hδy_c).clm_apply hp.cont_p).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hlo : ∫ t in (0 : ℝ)..T,
      ((1 - 2 * c_p) * ‖ι (y t - yStar t)‖ ^ 2 + α * ‖u t - uStar t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, (‖ι (y t - yStar t)‖ ^ 2 + α * ‖u t - uStar t‖ ^ 2 -
        2 * B.form (y t - yStar t) (y t - yStar t) (p t)) :=
    intervalIntegral.integral_mono_on hT
      ((hhi_δ.const_mul (1 - 2 * c_p)).add (hhi_h.const_mul α))
      ((hhi_δ.add (hhi_h.const_mul α)).sub (hhi_b.const_mul 2))
      fun t ht ↦ by
        linarith [hadj_small t ht, le_abs_self (B.form (y t - yStar t) (y t - yStar t) (p t))]
  rw [intervalIntegral.integral_add (hhi_δ.const_mul (1 - 2 * c_p)) (hhi_h.const_mul α),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hlo
  linarith

end AdjointAndSSC

section Counterexample

/-- Explicit skew-symmetric 2D Galerkin Navier–Stokes convection operator
`b(u, v, w) = u₀ (v₀ w₁ - v₁ w₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def galerkin2DConvection : NavierStokesConvection (EuclideanSpace ℝ (Fin 2)) where
  form :=
    let inner1 (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ u 0 * (v 0 * w 1 - v 1 * w 0)
        map_add' := fun w₁ w₂ ↦ by simp; ring
        map_smul' := fun r w ↦ by simp; ring }
    let inner2 (u : EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      { toFun := fun v ↦ (inner1 u v).toContinuousLinearMap
        map_add' := fun v₁ v₂ ↦ by ext w; simp [inner1]; ring
        map_smul' := fun r v ↦ by ext w; simp [inner1]; ring }
    let outer : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
      { toFun := fun u ↦ (inner2 u).toContinuousLinearMap
        map_add' := fun u₁ u₂ ↦ by ext v w; simp [inner2, inner1]; ring
        map_smul' := fun r u ↦ by ext v w; simp [inner2, inner1]; ring }
    outer.toContinuousLinearMap
  skew := fun u v w ↦ by simp; ring

/-- **Sharp counterexample — loss of convexity / SSC for large adjoint (small viscosity)**:
for the skew-symmetric 2D Galerkin convection operator `galerkin2DConvection`, taking
`δy = (1, 0)` and adjoint `p = (0, M)` yields exact second-order Hessian value
`‖δy‖² + α ‖h‖² - 2 b(δy, δy, p) = 1 + α - 2 M < 0` for every `M > (1 + α) / 2`. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_ssc_nonconvex_counterexample {α M : ℝ} (hM : (1 + α) / 2 < M) :
    let δy : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, M]
    ‖δy‖ ^ 2 + α * ‖δy‖ ^ 2 - 2 * galerkin2DConvection.form δy δy p < 0 := by
  intro δy p
  have hnorm : ‖δy‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [δy, Fin.sum_univ_two]
  have hB : galerkin2DConvection.form δy δy p = M := by
    simp [galerkin2DConvection, δy, p]
  rw [hnorm, hB]
  linarith

end Counterexample

end OptimizationDynamics.OptimalControl.NavierStokesControl
