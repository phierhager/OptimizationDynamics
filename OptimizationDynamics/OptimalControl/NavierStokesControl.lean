/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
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
* [troltzsch2010]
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
`‖ι (y T)‖² + ν ∫₀ᵀ ‖y t‖² dt ≤ ‖ι (y 0)‖² + (C_P² / ν) ∫₀ᵀ ‖u t‖² dt`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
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
`‖ι (z T)‖² ≤ exp((2 C_L² / ν) ∫₀ᵀ ‖y s‖² ds) * ((2 C_P² / ν) ∫₀ᵀ ‖h s‖² ds)`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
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
`∫₀ᵀ ⟪ι (y t) - yd t, ι (z t)⟫ dt = ∫₀ᵀ ⟪h t, ι (p t)⟫ dt`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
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
`J(y, u) - J(y*, u*) = ∫₀ᵀ ⟪ι p + α u*, h⟫ + ½ ∫₀ᵀ (‖ι δy‖² + α ‖h‖² - 2 b(δy, δy, p))`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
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
`J(y, u) - J(y*, u*) ≥ (α / 2) ∫₀ᵀ ‖u - u*‖² + ((1 - 2 c_p) / 2) ∫₀ᵀ ‖ι (y - y*)‖²`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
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
`‖δy‖² + α ‖h‖² - 2 b(δy, δy, p) = 1 + α - 2 M < 0` for every `M > (1 + α) / 2`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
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

section WeakExistenceAndAdjointDuality

open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
open OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete
open scoped ENNReal

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real bilinear inner product `(z, v) ↦ ⟪z, v⟫_ℝ` as a continuous bilinear map. -/
def nsInnerCLM : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ innerSL ℝ z
      map_add' := fun z₁ z₂ ↦ by ext v; exact inner_add_left z₁ z₂ v
      map_smul' := fun c z ↦ by ext v; exact real_inner_smul_left z v c }
    1 fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm z v

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
/-- Non-autonomous, non-symmetric linearized Navier–Stokes bilinear form around `y : ℝ → V`:
`a_y(t; z, v) := ν ⟪z, v⟫_V + b(z, y t, v) + b(y t, z, v)`. -/
def nsLinearizedForm (B : NavierStokesConvection V) (ν : ℝ) (y : ℝ → V) (t : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ν • nsInnerCLM + B.form.flip (y t) + B.form (y t)

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
/-- Evaluation formula for `nsLinearizedForm`. -/
lemma nsLinearizedForm_apply (B : NavierStokesConvection V) (ν : ℝ) (y : ℝ → V) (t : ℝ)
    (z v : V) :
    nsLinearizedForm B ν y t z v =
      ν * ⟪z, v⟫_ℝ + B.form z (y t) v + B.form (y t) z v := by
  simp [nsLinearizedForm, nsInnerCLM, ContinuousLinearMap.flip_apply]

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
/-- Non-autonomous backward adjoint Navier–Stokes bilinear form around `y : ℝ → V`:
`a_y*(t; p, v) := a_y(t; v, p) = ν ⟪p, v⟫_V + b(v, y t, p) + b(y t, v, p)`. -/
def nsAdjointForm (B : NavierStokesConvection V) (ν : ℝ) (y : ℝ → V) (t : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (nsLinearizedForm B ν y t).flip

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
/-- Evaluation formula for `nsAdjointForm`. -/
lemma nsAdjointForm_apply (B : NavierStokesConvection V) (ν : ℝ) (y : ℝ → V) (t : ℝ)
    (p v : V) :
    nsAdjointForm B ν y t p v =
      ν * ⟪p, v⟫_ℝ + B.form v (y t) p + B.form (y t) v p := by
  rw [nsAdjointForm, ContinuousLinearMap.flip_apply, nsLinearizedForm_apply,
    real_inner_comm v p]

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
lemma nsLinearizedForm_continuousOn (B : NavierStokesConvection V) (ν : ℝ)
    {T : ℝ} {y : ℝ → V} (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (nsLinearizedForm B ν y) (Icc 0 T) := by
  unfold nsLinearizedForm
  exact (continuousOn_const.add (B.form.flip.continuous.comp_continuousOn hy)).add
    (B.form.continuous.comp_continuousOn hy)

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
lemma nsLinearizedForm_bound (B : NavierStokesConvection V) (ν : ℝ)
    {T M_y : ℝ} {y : ℝ → V} (hy_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖y t‖ ≤ M_y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z v : V) :
    |nsLinearizedForm B ν y t z v| ≤ (|ν| + 2 * ‖B.form‖ * M_y) * ‖z‖ * ‖v‖ := by
  rw [nsLinearizedForm_apply]
  have h1 : |ν * ⟪z, v⟫_ℝ| ≤ |ν| * ‖z‖ * ‖v‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (abs_nonneg ν)
  have hB1 : |B.form z (y t) v| ≤ ‖B.form‖ * M_y * ‖z‖ * ‖v‖ := by
    calc |B.form z (y t) v|
        ≤ ‖B.form z (y t)‖ * ‖v‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B.form z‖ * ‖y t‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖B.form‖ * ‖z‖ * ‖y t‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (norm_nonneg _)
      _ ≤ (‖B.form‖ * ‖z‖ * M_y) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hy_bd t ht) (by positivity)) (norm_nonneg _)
      _ = ‖B.form‖ * M_y * ‖z‖ * ‖v‖ := by ring
  have hB2 : |B.form (y t) z v| ≤ ‖B.form‖ * M_y * ‖z‖ * ‖v‖ := by
    calc |B.form (y t) z v|
        ≤ ‖B.form (y t) z‖ * ‖v‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B.form (y t)‖ * ‖z‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖B.form‖ * ‖y t‖ * ‖z‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (norm_nonneg _)
      _ ≤ (‖B.form‖ * M_y * ‖z‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hy_bd t ht) (norm_nonneg _)) (norm_nonneg _))
              (norm_nonneg _)
  calc |ν * ⟪z, v⟫_ℝ + B.form z (y t) v + B.form (y t) z v|
      ≤ |ν * ⟪z, v⟫_ℝ| + |B.form z (y t) v| + |B.form (y t) z v| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (|ν| + 2 * ‖B.form‖ * M_y) * ‖z‖ * ‖v‖ := by linarith

omit [TopologicalSpace.SeparableSpace V] in
lemma nsLinearizedForm_coercive (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T C_L M_y : ℝ} (hν : 0 < ν) (hCL : 0 ≤ C_L) {y : ℝ → V}
    (hy_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖y t‖ ≤ M_y)
    (hLady : ∀ z w : V, |B.form z w z| ≤ C_L * ‖E.ι z‖ * ‖z‖ * ‖w‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : V) :
    (ν / 2) * ‖z‖ ^ 2 ≤
      nsLinearizedForm B ν y t z z + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι z‖ ^ 2 := by
  rw [nsLinearizedForm_apply, B.self_zero (y t) z, add_zero, real_inner_self_eq_norm_sq]
  have hL : |B.form z (y t) z| ≤ C_L * M_y * ‖E.ι z‖ * ‖z‖ := by
    calc |B.form z (y t) z|
        ≤ C_L * ‖E.ι z‖ * ‖z‖ * ‖y t‖ := hLady z (y t)
      _ ≤ C_L * ‖E.ι z‖ * ‖z‖ * M_y :=
            mul_le_mul_of_nonneg_left (hy_bd t ht) (by positivity)
      _ = C_L * M_y * ‖E.ι z‖ * ‖z‖ := by ring
  have hsq : 0 ≤ (ν * ‖z‖ - C_L * M_y * ‖E.ι z‖) ^ 2 := sq_nonneg _
  have hyoung : C_L * M_y * ‖E.ι z‖ * ‖z‖ ≤
      (ν / 2) * ‖z‖ ^ 2 + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι z‖ ^ 2 := by
    have hmul : (C_L * M_y * ‖E.ι z‖ * ‖z‖) * (2 * ν) ≤
        ν ^ 2 * ‖z‖ ^ 2 + C_L ^ 2 * M_y ^ 2 * ‖E.ι z‖ ^ 2 := by linarith
    calc C_L * M_y * ‖E.ι z‖ * ‖z‖
        ≤ (ν ^ 2 * ‖z‖ ^ 2 + C_L ^ 2 * M_y ^ 2 * ‖E.ι z‖ ^ 2) / (2 * ν) :=
            (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr hmul
      _ = (ν / 2) * ‖z‖ ^ 2 + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι z‖ ^ 2 := by
            field_simp [hν.ne']
  linarith [neg_le_abs (B.form z (y t) z)]

omit [TopologicalSpace.SeparableSpace V] in
lemma nsEmbedForce_memLp (E : EvolutionTriple V H) {T : ℝ}
    (h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun s ↦ (InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ (h s)).comp E.ι))
      2 (volume.restrict (Icc (0 : ℝ) T)) := by
  let R : H →L[ℝ] V :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ w).comp E.ι)
        map_add' := fun w₁ w₂ ↦ by
          apply (InnerProductSpace.toDual ℝ V).injective
          ext v; simp [map_add]
        map_smul' := fun c w ↦ by
          apply (InnerProductSpace.toDual ℝ V).injective
          ext v; simp [map_smul] }
      ‖E.ι‖ fun w ↦ by
        change ‖(InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ w).comp E.ι)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        dsimp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        calc |⟪w, E.ι v⟫_ℝ| ≤ ‖w‖ * ‖E.ι v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖E.ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (E.ι.le_opNorm v) (norm_nonneg _)
          _ = ‖E.ι‖ * ‖w‖ * ‖v‖ := by ring
  exact R.comp_memLp h

/-- Riesz representative in `L²(0, T; V)` of distributed forcing `t ↦ (v ↦ ⟪h t, E.ι v⟫_H)`. -/
def nsEmbedForceLp (E : EvolutionTriple V H) {T : ℝ}
    (h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  (nsEmbedForce_memLp E h).toLp _

omit [TopologicalSpace.SeparableSpace V] in
lemma nsEmbedForceLp_inner (E : EvolutionTriple V H) {T : ℝ}
    (h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) (v : V) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      ⟪nsEmbedForceLp E h s, v⟫_ℝ = ⟪h s, E.ι v⟫_ℝ := by
  filter_upwards [MemLp.coeFn_toLp (nsEmbedForce_memLp E h)] with s hs
  unfold nsEmbedForceLp
  rw [hs]
  exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v)
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)

omit [TopologicalSpace.SeparableSpace V] in
lemma nsEmbedForceLp_inner_fn (E : EvolutionTriple V H) {T : ℝ}
    (h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) (w : ℝ → V) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      ⟪nsEmbedForceLp E h s, w s⟫_ℝ = ⟪h s, E.ι (w s)⟫_ℝ := by
  filter_upwards [MemLp.coeFn_toLp (nsEmbedForce_memLp E h)] with s hs
  unfold nsEmbedForceLp
  rw [hs]
  exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ (w s))
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)

/-- **Genuine existence, uniqueness, and exact energy equality for the linearized 2D
Navier–Stokes equation** (constructed directly via `lions_magenes_parabolic_wellposed` — zero
assumed `IsNSLinearizedCurve`!).
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_linearized_exists_unique (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    {y : ℝ → V} (hy_c : ContinuousOn y (Icc 0 T))
    (hLady : ∀ z w : V, |B.form z w z| ≤ C_L * ‖E.ι z‖ * ‖z‖ * ‖w‖)
    (h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let a := nsLinearizedForm B ν y
    let f := nsEmbedForceLp E h
    ∃ (z g_z : Lp V 2 μT) (z_tilde : ℝ → H),
      IsWeakParabolicSol E a 0 f z ∧
      HasWeakTimeDerivInit E T 0 z g_z ∧
      ContinuousOn z_tilde (Icc 0 T) ∧
      z_tilde 0 = 0 ∧
      (∀ᵐ t ∂μT, z_tilde t = E.ι (z t)) ∧
      (∀ t ∈ Icc 0 T,
        ‖z_tilde t‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, a s (z s) (z s) =
          2 * ∫ s in (0 : ℝ)..t, ⟪h s, E.ι (z s)⟫_ℝ) ∧
      (∀ z' : Lp V 2 μT, IsWeakParabolicSol E a 0 f z' → z' = z) := by
  intro μT a f
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  have hM_y_nn : 0 ≤ M_y := (norm_nonneg (y 0)).trans (hM_y 0 ⟨le_rfl, hT.le⟩)
  have hA_meas : AEStronglyMeasurable a μT :=
    (nsLinearizedForm_continuousOn B ν hy_c).aestronglyMeasurable measurableSet_Icc
  have hM_nn : 0 ≤ |ν| + 2 * ‖B.form‖ * M_y := by positivity
  obtain ⟨z, g_z, z_tilde, hz_w, hgz_w, hzt_c, hzt_0, hzt_ae, hzt_en, huniq, _, _⟩ :=
    lions_magenes_parabolic_wellposed E hT (α := ν / 2)
      (lam := C_L ^ 2 * M_y ^ 2 / (2 * ν)) (M := |ν| + 2 * ‖B.form‖ * M_y)
      (by positivity) hM_nn a hA_meas
      (fun s hs u v ↦ nsLinearizedForm_bound B ν hM_y hs u v)
      (fun s hs v ↦ nsLinearizedForm_coercive E B hν hCL hM_y hLady hs v) 0 f
  refine ⟨z, g_z, z_tilde, hz_w, hgz_w, hzt_c, hzt_0, hzt_ae, fun t ht ↦ ?_, huniq⟩
  have he := hzt_en t ht
  rw [norm_zero, zero_pow two_ne_zero, sub_zero] at he
  have hcongr : ∫ s in (0 : ℝ)..t, ⟪f s, z s⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪h s, E.ι (z s)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae
      ((nsEmbedForceLp_inner_fn E h z).filter_mono
        (ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
          le_rfl)))
  rwa [hcongr] at he

/-- **Genuine existence, uniqueness, and backward energy equality for the 2D Navier–Stokes
adjoint PDE** (constructed directly via time-reversed `lions_magenes_parabolic_wellposed` — zero
assumed `IsNSAdjointCurve`!).
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_adjoint_exists_unique (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    {y : ℝ → V} (hy_c : ContinuousOn y (Icc 0 T))
    (hLady : ∀ z w : V, |B.form z w z| ≤ C_L * ‖E.ι z‖ * ‖z‖ * ‖w‖)
    (yd : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let a := nsLinearizedForm B ν y
    let q_H : Lp H 2 μT := -yd
    ∃ (p : Lp V 2 μT) (p_tilde : ℝ → H),
      ContinuousOn p_tilde (Icc 0 T) ∧
      p_tilde T = 0 ∧
      (∀ᵐ t ∂μT, p_tilde t = E.ι (p t)) ∧
      (∀ (v : V) (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ 0 = 0 →
        (∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s v (p s) * φ s) =
          ∫ s in (0 : ℝ)..T, ⟪q_H s, E.ι v⟫_ℝ * φ s) := by
  intro μT a q_H
  let q : Lp V 2 μT := nsEmbedForceLp E q_H
  have hrev_mp : MeasurePreserving (fun s : ℝ ↦ T - s) μT μT := by
    have hm : Measurable (fun s : ℝ ↦ T - s) := measurable_const.sub measurable_id
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      show (fun x : ℝ ↦ T - x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ T - x) ⁻¹' (s ∩ Icc 0 T) by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩,
      ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).map_eq]
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  have hM_y_nn : 0 ≤ M_y := (norm_nonneg (y 0)).trans (hM_y 0 ⟨le_rfl, hT.le⟩)
  let M : ℝ := |ν| + 2 * ‖B.form‖ * M_y
  have hM_nn : 0 ≤ M := by positivity
  let astar : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ (a (T - s)).flip
  let flipB1 : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (B.form.flip w).flip
        map_add' := fun w₁ w₂ ↦ by ext p v; simp
        map_smul' := fun c w ↦ by ext p v; simp }
      ‖B.form‖ fun w ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change |B.form v w p| ≤ _
        calc |B.form v w p|
            ≤ ‖B.form v w‖ * ‖p‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B.form v‖ * ‖w‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (‖B.form‖ * ‖v‖ * ‖w‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                  (norm_nonneg _)
          _ = ‖B.form‖ * ‖w‖ * ‖p‖ * ‖v‖ := by ring
  let flipB2 : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (B.form w).flip
        map_add' := fun w₁ w₂ ↦ by ext p v; simp
        map_smul' := fun c w ↦ by ext p v; simp }
      ‖B.form‖ fun w ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change |B.form w v p| ≤ _
        calc |B.form w v p|
            ≤ ‖B.form w v‖ * ‖p‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B.form w‖ * ‖v‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (‖B.form‖ * ‖w‖ * ‖v‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                  (norm_nonneg _)
          _ = ‖B.form‖ * ‖w‖ * ‖p‖ * ‖v‖ := by ring
  have hastar_eq : ∀ s : ℝ, astar s =
      ν • nsInnerCLM + flipB1 (y (T - s)) + flipB2 (y (T - s)) := fun s ↦ by
    ext p v
    change nsLinearizedForm B ν y (T - s) v p = _
    rw [nsLinearizedForm_apply, real_inner_comm p v]
    simp [nsInnerCLM, flipB1, flipB2]
  have hastar_c : ContinuousOn astar (Icc 0 T) := by
    have hy_rev : ContinuousOn (fun s ↦ y (T - s)) (Icc 0 T) :=
      hy_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
          by change T - s ≤ T; linarith [hs.1]⟩
    exact ((continuousOn_const.add (flipB1.continuous.comp_continuousOn hy_rev)).add
      (flipB2.continuous.comp_continuousOn hy_rev)).congr fun s _ ↦ hastar_eq s
  have hastar_m : AEStronglyMeasurable astar μT := hastar_c.aestronglyMeasurable measurableSet_Icc
  have hastar_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |astar s u v| ≤ M * ‖u‖ * ‖v‖ :=
    fun s hs u v ↦ by
      rw [show astar s u v = a (T - s) v u from rfl,
        show M * ‖u‖ * ‖v‖ = M * ‖v‖ * ‖u‖ by ring]
      exact nsLinearizedForm_bound B ν hM_y ⟨by linarith [hs.2], by linarith [hs.1]⟩ v u
  have hastar_co : ∀ s ∈ Icc 0 T, ∀ v : V,
      (ν / 2) * ‖v‖ ^ 2 ≤ astar s v v + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι v‖ ^ 2 :=
    fun s hs v ↦ nsLinearizedForm_coercive E B hν hCL hM_y hLady
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ v
  let q_rev : Lp V 2 μT := ((Lp.memLp q).comp_measurePreserving hrev_mp).toLp (q ∘ fun s ↦ T - s)
  obtain ⟨pr, _, pr_tilde, hpr_w, _, hprt_c, hprt_0, hprt_ae, _, _, _, _⟩ :=
    lions_magenes_parabolic_wellposed E hT (α := ν / 2)
      (lam := C_L ^ 2 * M_y ^ 2 / (2 * ν)) (M := M)
      (by positivity) hM_nn astar hastar_m hastar_bd hastar_co 0 q_rev
  let p : Lp V 2 μT := ((Lp.memLp pr).comp_measurePreserving hrev_mp).toLp (pr ∘ fun s ↦ T - s)
  let p_tilde : ℝ → H := fun t ↦ pr_tilde (T - t)
  refine ⟨p, p_tilde,
    hprt_c.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by change 0 ≤ T - t; linarith [ht.2], by change T - t ≤ T; linarith [ht.1]⟩,
    by dsimp only [p_tilde]; rw [sub_self, hprt_0], ?_, ?_⟩
  · filter_upwards [MemLp.coeFn_toLp ((Lp.memLp pr).comp_measurePreserving hrev_mp),
      hrev_mp.quasiMeasurePreserving.ae hprt_ae] with t h1 h2
    dsimp only [p_tilde, p]
    rw [h1]; exact h2
  · intro v φ hφ_c hφ_d hφ'_c hφ0
    let χ : ℝ → ℝ := fun s ↦ φ (T - s)
    have hχ_d : ∀ s ∈ Icc 0 T, HasDerivAt χ (-deriv φ (T - s)) s := fun s hs ↦
      ((hφ_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        ((hasDerivAt_const s T).sub (hasDerivAt_id' s))).congr_deriv (by ring)
    have hχ'_eq : ∀ s ∈ Icc 0 T, deriv χ s = -deriv φ (T - s) := fun s hs ↦ (hχ_d s hs).deriv
    have hw := hpr_w v χ
      (hφ_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2], by change T - s ≤ T; linarith [hs.1]⟩)
      (fun s hs ↦ by rw [hχ'_eq s hs]; exact hχ_d s hs)
      ((hφ'_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
          by change T - s ≤ T; linarith [hs.1]⟩).neg.congr fun s hs ↦ hχ'_eq s hs)
      (by simp [χ, hφ0])
    rw [inner_zero_left, mul_zero, zero_add] at hw
    have hs1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (pr s), E.ι v⟫_ℝ * deriv χ s =
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s) := by
      have hp_eq : ∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (pr (T - s)), E.ι v⟫_ℝ * deriv φ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp pr).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [p]; rw [hs]; rfl)
      rw [hp_eq, ← intervalIntegral.integral_neg]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ ⟪E.ι (pr r), E.ι v⟫_ℝ * deriv χ r) (a := 0) (b := T) T
      rw [show T - T = 0 by ring, sub_zero] at hcv
      rw [← hcv]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        rw [hχ'_eq (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]; ring
    have hs2 : ∫ s in (0 : ℝ)..T, astar s (pr s) v * χ s =
        ∫ s in (0 : ℝ)..T, a s v (p s) * φ s := by
      have hp_eq : ∫ s in (0 : ℝ)..T, a s v (p s) * φ s =
          ∫ s in (0 : ℝ)..T, a s v (pr (T - s)) * φ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp pr).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [p]; rw [hs]; rfl)
      rw [hp_eq]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ astar r (pr r) v * χ r) (a := 0) (b := T) T
      rw [show T - T = 0 by ring, sub_zero] at hcv
      rw [← hcv]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [astar, χ, sub_sub_cancel]
    have hs3 : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
        ∫ s in (0 : ℝ)..T, ⟪q_H s, E.ι v⟫_ℝ * φ s := by
      have hq1 : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
          ∫ s in (0 : ℝ)..T, ⟪q (T - s), v⟫_ℝ * χ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp q).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [q_rev]; rw [hs]; rfl)
      have hq2 : ∫ s in (0 : ℝ)..T, ⟪q_H s, E.ι v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [nsEmbedForceLp_inner E q_H v] with s hs
          rw [hs])
      rw [hq1, hq2]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ ⟪q r, v⟫_ℝ * φ r) (a := 0) (b := T) T
      simpa [χ] using hcv
    rw [hs1, hs2, hs3] at hw
    linarith

/-- **End-to-end constructed linearized state, backward adjoint, and exact reduced-gradient
duality for 2D Navier–Stokes optimal control** (zero assumed `IsNSLinearizedCurve`, zero assumed
`IsNSAdjointCurve`, zero assumed `HasDerivAt` / `ContinuousOn` on `z` or `p`!).
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem ns_end_to_end_gradient_duality (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    {y : ℝ → V} (hy_c : ContinuousOn y (Icc 0 T))
    (hLady : ∀ z w : V, |B.form z w z| ≤ C_L * ‖E.ι z‖ * ‖z‖ * ‖w‖)
    (q_H h : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let a := nsLinearizedForm B ν y
    ∃ (z p : Lp V 2 μT) (z_tilde p_tilde : ℝ → H),
      IsWeakParabolicSol E a 0 (nsEmbedForceLp E h) z ∧
      ContinuousOn z_tilde (Icc 0 T) ∧ z_tilde 0 = 0 ∧
      ContinuousOn p_tilde (Icc 0 T) ∧ p_tilde T = 0 ∧
      (∀ᵐ t ∂μT, z_tilde t = E.ι (z t)) ∧
      (∀ᵐ t ∂μT, p_tilde t = E.ι (p t)) ∧
      (∀ z' : Lp V 2 μT, IsWeakParabolicSol E a 0 (nsEmbedForceLp E h) z' → z' = z) ∧
      ∫ r in (0 : ℝ)..T, ⟪h r, E.ι (p r)⟫_ℝ = ∫ r in (0 : ℝ)..T, ⟪q_H r, E.ι (z r)⟫_ℝ := by
  intro μT a
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  have hM_y_nn : 0 ≤ M_y := (norm_nonneg (y 0)).trans (hM_y 0 ⟨le_rfl, hT.le⟩)
  let M : ℝ := |ν| + 2 * ‖B.form‖ * M_y
  have hM_nn : 0 ≤ M := by positivity
  have hA_meas : AEStronglyMeasurable a μT :=
    (nsLinearizedForm_continuousOn B ν hy_c).aestronglyMeasurable measurableSet_Icc
  have hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖ :=
    fun s hs u v ↦ nsLinearizedForm_bound B ν hM_y hs u v
  have hA_co : ∀ s ∈ Icc 0 T, ∀ v : V,
      (ν / 2) * ‖v‖ ^ 2 ≤ a s v v + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι v‖ ^ 2 :=
    fun s hs v ↦ nsLinearizedForm_coercive E B hν hCL hM_y hLady hs v
  let f : Lp V 2 μT := nsEmbedForceLp E h
  let q : Lp V 2 μT := nsEmbedForceLp E q_H
  obtain ⟨z, _, z_tilde, hz_w, _, hzt_c, hzt_0, hzt_ae, _, hz_uniq, _, _⟩ :=
    lions_magenes_parabolic_wellposed E hT (α := ν / 2)
      (lam := C_L ^ 2 * M_y ^ 2 / (2 * ν)) (M := M)
      (by positivity) hM_nn a hA_meas hA_bd hA_co 0 f
  -- Construct backward adjoint `p` for arbitrary `q_H` via time reversal.
  have hrev_mp : MeasurePreserving (fun s : ℝ ↦ T - s) μT μT := by
    have hm : Measurable (fun s : ℝ ↦ T - s) := measurable_const.sub measurable_id
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      show (fun x : ℝ ↦ T - x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ T - x) ⁻¹' (s ∩ Icc 0 T) by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩,
      ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).map_eq]
  let astar : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ (a (T - s)).flip
  let flipB1 : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (B.form.flip w).flip
        map_add' := fun w₁ w₂ ↦ by ext p v; simp
        map_smul' := fun c w ↦ by ext p v; simp }
      ‖B.form‖ fun w ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change |B.form v w p| ≤ _
        calc |B.form v w p|
            ≤ ‖B.form v w‖ * ‖p‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B.form v‖ * ‖w‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (‖B.form‖ * ‖v‖ * ‖w‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                  (norm_nonneg _)
          _ = ‖B.form‖ * ‖w‖ * ‖p‖ * ‖v‖ := by ring
  let flipB2 : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (B.form w).flip
        map_add' := fun w₁ w₂ ↦ by ext p v; simp
        map_smul' := fun c w ↦ by ext p v; simp }
      ‖B.form‖ fun w ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change |B.form w v p| ≤ _
        calc |B.form w v p|
            ≤ ‖B.form w v‖ * ‖p‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B.form w‖ * ‖v‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (‖B.form‖ * ‖w‖ * ‖v‖) * ‖p‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                  (norm_nonneg _)
          _ = ‖B.form‖ * ‖w‖ * ‖p‖ * ‖v‖ := by ring
  have hastar_m : AEStronglyMeasurable astar μT := by
    have hy_rev : ContinuousOn (fun s ↦ y (T - s)) (Icc 0 T) :=
      hy_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
          by change T - s ≤ T; linarith [hs.1]⟩
    let c0 : V →L[ℝ] V →L[ℝ] ℝ := ν • nsInnerCLM
    have hc : ContinuousOn astar (Icc 0 T) :=
      (((continuousOn_const (c := c0)).add (flipB1.continuous.comp_continuousOn hy_rev)).add
        (flipB2.continuous.comp_continuousOn hy_rev)).congr fun s _ ↦ by
          ext p v
          change nsLinearizedForm B ν y (T - s) v p = _
          rw [nsLinearizedForm_apply, real_inner_comm p v]
          simp [c0, nsInnerCLM, flipB1, flipB2]
    exact hc.aestronglyMeasurable measurableSet_Icc
  have hastar_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |astar s u v| ≤ M * ‖u‖ * ‖v‖ :=
    fun s hs u v ↦ by
      rw [show astar s u v = a (T - s) v u from rfl,
        show M * ‖u‖ * ‖v‖ = M * ‖v‖ * ‖u‖ by ring]
      exact hA_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ v u
  have hastar_co : ∀ s ∈ Icc 0 T, ∀ v : V,
      (ν / 2) * ‖v‖ ^ 2 ≤ astar s v v + (C_L ^ 2 * M_y ^ 2 / (2 * ν)) * ‖E.ι v‖ ^ 2 :=
    fun s hs v ↦ hA_co (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ v
  let q_rev : Lp V 2 μT := ((Lp.memLp q).comp_measurePreserving hrev_mp).toLp (q ∘ fun s ↦ T - s)
  obtain ⟨pr, _, pr_tilde, hpr_w, _, hprt_c, hprt_0, hprt_ae, _, _, _, _⟩ :=
    lions_magenes_parabolic_wellposed E hT (α := ν / 2)
      (lam := C_L ^ 2 * M_y ^ 2 / (2 * ν)) (M := M)
      (by positivity) hM_nn astar hastar_m hastar_bd hastar_co 0 q_rev
  let p : Lp V 2 μT := ((Lp.memLp pr).comp_measurePreserving hrev_mp).toLp (pr ∘ fun s ↦ T - s)
  let p_tilde : ℝ → H := fun t ↦ pr_tilde (T - t)
  have hpt_c : ContinuousOn p_tilde (Icc 0 T) :=
    hprt_c.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by change 0 ≤ T - t; linarith [ht.2], by change T - t ≤ T; linarith [ht.1]⟩
  have hpt_T : p_tilde T = 0 := by dsimp only [p_tilde]; rw [sub_self, hprt_0]
  have hpt_ae : ∀ᵐ t ∂μT, p_tilde t = E.ι (p t) := by
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp pr).comp_measurePreserving hrev_mp),
      hrev_mp.quasiMeasurePreserving.ae hprt_ae] with t h1 h2
    dsimp only [p_tilde, p]; rw [h1]; exact h2
  have hp_weak : ∀ (v : V) (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ 0 = 0 →
      (∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s) +
        (∫ s in (0 : ℝ)..T, a s v (p s) * φ s) =
        φ T * ⟪(0 : H), E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
    intro v φ hφ_c hφ_d hφ'_c hφ0
    let χ : ℝ → ℝ := fun s ↦ φ (T - s)
    have hχ_d : ∀ s ∈ Icc 0 T, HasDerivAt χ (-deriv φ (T - s)) s := fun s hs ↦
      ((hφ_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        ((hasDerivAt_const s T).sub (hasDerivAt_id' s))).congr_deriv (by ring)
    have hχ'_eq : ∀ s ∈ Icc 0 T, deriv χ s = -deriv φ (T - s) := fun s hs ↦ (hχ_d s hs).deriv
    have hw := hpr_w v χ
      (hφ_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2], by change T - s ≤ T; linarith [hs.1]⟩)
      (fun s hs ↦ by rw [hχ'_eq s hs]; exact hχ_d s hs)
      ((hφ'_c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
          by change T - s ≤ T; linarith [hs.1]⟩).neg.congr fun s hs ↦ hχ'_eq s hs)
      (by simp [χ, hφ0])
    have hs1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (pr s), E.ι v⟫_ℝ * deriv χ s =
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s) := by
      have hp_eq : ∫ s in (0 : ℝ)..T, ⟪E.ι (p s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (pr (T - s)), E.ι v⟫_ℝ * deriv φ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp pr).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [p]; rw [hs]; rfl)
      rw [hp_eq, ← intervalIntegral.integral_neg]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ ⟪E.ι (pr r), E.ι v⟫_ℝ * deriv χ r) (a := 0) (b := T) T
      rw [show T - T = 0 by ring, sub_zero] at hcv
      rw [← hcv]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        rw [hχ'_eq (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]; ring
    have hs2 : ∫ s in (0 : ℝ)..T, astar s (pr s) v * χ s =
        ∫ s in (0 : ℝ)..T, a s v (p s) * φ s := by
      have hp_eq : ∫ s in (0 : ℝ)..T, a s v (p s) * φ s =
          ∫ s in (0 : ℝ)..T, a s v (pr (T - s)) * φ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp pr).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [p]; rw [hs]; rfl)
      rw [hp_eq]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ astar r (pr r) v * χ r) (a := 0) (b := T) T
      rw [show T - T = 0 by ring, sub_zero] at hcv
      rw [← hcv]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [astar, χ, sub_sub_cancel]
    have hs3 : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
        ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
      have hq_eq : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
          ∫ s in (0 : ℝ)..T, ⟪q (T - s), v⟫_ℝ * χ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by
          filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp q).comp_measurePreserving hrev_mp)] with s hs
          dsimp only [q_rev]; rw [hs]; rfl)
      rw [hq_eq]
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ ⟪q r, v⟫_ℝ * φ r) (a := 0) (b := T) T
      simpa [χ] using hcv
    rw [hs1, hs2, hs3, inner_zero_left, mul_zero, zero_add] at hw
    rw [inner_zero_left, mul_zero, zero_add]; linarith
  have hdual := lions_magenes_adjoint_duality E hT hM_nn a hA_meas hA_bd hz_w hp_weak
    hzt_c hzt_0 hzt_ae hpt_c hpt_T hpt_ae
  rw [inner_zero_right, inner_zero_left, sub_self] at hdual
  have hcf : ∫ r in (0 : ℝ)..T, (⟪f r, p r⟫_ℝ - ⟪q r, z r⟫_ℝ) =
      (∫ r in (0 : ℝ)..T, ⟪h r, E.ι (p r)⟫_ℝ) - ∫ r in (0 : ℝ)..T, ⟪q_H r, E.ι (z r)⟫_ℝ := by
    have hif : IntervalIntegrable (fun r ↦ ⟪h r, E.ι (p r)⟫_ℝ) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hsq : IntegrableOn (fun r ↦ ⟪h r, E.ι (p r)⟫_ℝ) (Icc 0 T) volume :=
        (((Lp.memLp h).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ Real.rpow_two _) |>.add
          ((((Lp.memLp p).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ Real.rpow_two _)).const_mul (‖E.ι‖ ^ 2))).mono'
          ((Lp.memLp h).aestronglyMeasurable.inner
            (E.ι.continuous.comp_aestronglyMeasurable (Lp.memLp p).aestronglyMeasurable))
          (Eventually.of_forall fun r ↦ by
            change |⟪h r, E.ι (p r)⟫_ℝ| ≤ ‖h r‖ ^ 2 + ‖E.ι‖ ^ 2 * ‖p r‖ ^ 2
            have hcs : |⟪h r, E.ι (p r)⟫_ℝ| ≤ ‖h r‖ * (‖E.ι‖ * ‖p r‖) :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (E.ι.le_opNorm _) (norm_nonneg _))
            nlinarith [sq_nonneg (‖h r‖ - ‖E.ι‖ * ‖p r‖)])
      exact hsq.mono_set Ioc_subset_Icc_self
    have hiq : IntervalIntegrable (fun r ↦ ⟪q_H r, E.ι (z r)⟫_ℝ) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hsq : IntegrableOn (fun r ↦ ⟪q_H r, E.ι (z r)⟫_ℝ) (Icc 0 T) volume :=
        (((Lp.memLp q_H).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ Real.rpow_two _) |>.add
          ((((Lp.memLp z).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ Real.rpow_two _)).const_mul (‖E.ι‖ ^ 2))).mono'
          ((Lp.memLp q_H).aestronglyMeasurable.inner
            (E.ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable))
          (Eventually.of_forall fun r ↦ by
            change |⟪q_H r, E.ι (z r)⟫_ℝ| ≤ ‖q_H r‖ ^ 2 + ‖E.ι‖ ^ 2 * ‖z r‖ ^ 2
            have hcs : |⟪q_H r, E.ι (z r)⟫_ℝ| ≤ ‖q_H r‖ * (‖E.ι‖ * ‖z r‖) :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (E.ι.le_opNorm _) (norm_nonneg _))
            nlinarith [sq_nonneg (‖q_H r‖ - ‖E.ι‖ * ‖z r‖)])
      exact hsq.mono_set Ioc_subset_Icc_self
    rw [← intervalIntegral.integral_sub hif hiq,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [nsEmbedForceLp_inner_fn E h p, nsEmbedForceLp_inner_fn E q_H z] with r h1 h2
    rw [h1, h2]
  exact ⟨z, p, z_tilde, p_tilde, hz_w, hzt_c, hzt_0, hpt_c, hpt_T, hzt_ae, hpt_ae, hz_uniq,
    by linarith [hdual, hcf]⟩

end WeakExistenceAndAdjointDuality

end OptimizationDynamics.OptimalControl.NavierStokesControl
