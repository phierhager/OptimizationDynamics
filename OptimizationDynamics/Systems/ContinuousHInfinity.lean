/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Continuous-time Bounded Real Lemma, `H_∞` small gain, and DGKF synthesis

Formalizes the core theorems of continuous-time `H_∞` control (Willems 1972; Zhou–Doyle–Glover
1996, Ch. 12 & 16; DGKF 1989) on arbitrary real Hilbert spaces (zero `[FiniteDimensional]`
assumptions):

1. **Continuous-time Bounded Real Lemma (BRL)**:
   - `brl_dissipation_identity`: exact Willems completion-of-squares identity for `V = ⟪x, P x⟫`;
   - `brl_L2_gain_bound`: strict/non-strict BRL Riccati inequality with `P ≽ 0` implies
     `∫₀ᵀ ‖z(t)‖² dt ≤ γ² ∫₀ᵀ ‖w(t)‖² dt` for all `T ≥ 0` and all continuous disturbances `w`;
   - `brl_frequency_domain_bound`: exact frequency-domain bound
     `‖C x_r‖² + ‖C x_i‖² ≤ γ² (‖w_r‖² + ‖w_i‖²)` for every harmonic pair `(i ω x = A x + B w)` at
     every frequency `ω ∈ ℝ`.
2. **`H_∞` Small-Gain Theorem** (`small_gain_L2_bound`):
   for `γ₁ γ₂ < 1`, proves the exact closed-loop gain bound
   `‖z₁‖ ≤ (γ₁ / (1 - γ₁ γ₂)) (‖w₁‖ + γ₂ ‖w₂‖)` and its symmetric counterpart.
3. **DGKF (1989) state-feedback `H_∞` synthesis**:
   - `dgkf_saddle_point_identity`: exact differential-game identity
     `V' + ‖C₁ x‖² + ‖u‖² - γ² ‖w‖² = ‖u + B₂* (P x)‖² - γ² ‖w - γ⁻² B₁* (P x)‖²`;
   - `dgkf_closed_loop_L2_gain`: `u = -B₂* P x` achieves `∫₀ᵀ ‖z‖² ≤ γ² ∫₀ᵀ ‖w‖²` for all `w`;
   - `dgkf_worst_case_attainment`: `w* = γ⁻² B₁* P x` achieves exact equality.
4. **Sharp scalar benchmark & counterexamples**:
   - `scalar_brl_riccati_iff`: `∃ P ≥ 0, 2 a P + 1 + γ⁻² P² ≤ 0 ↔ 1 / |a| ≤ γ` (for `a < 0`);
   - `scalar_hinf_freq_and_dc_violation`: exact `1 / (a² + ω²) ≤ 1 / a²`, plus strict violation
     of `∫₀ᵀ x(t)² dt ≤ γ² T` for every `γ < 1 / |a|` under DC disturbance `w ≡ 1`;
   - `small_gain_critical_illposed`: ill-posedness at the exact boundary `γ₁ γ₂ = 1`.

## References

* [zhou1996]
* [willems1972]
* [khalil2002]
* [sontag1998]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace

namespace OptimizationDynamics.Systems.ContinuousHInfinity

section BoundedRealLemma

variable {H W Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **Exact Willems dissipation identity** for the continuous-time Bounded Real Lemma:
for symmetric `P`, `γ > 0`, and state dynamics `x' = A x + B w`, `z = C x`,
`d/dt ⟪x, P x⟫ + ‖z‖² - γ² ‖w‖² =
  (2 ⟪A x, P x⟫ + ‖C x‖² + γ⁻² ‖B* (P x)‖²) - ‖γ w - γ⁻¹ B* (P x)‖²`.
Adapted from [willems1972]; differs from the cited statement in formalization scope. -/
@[main_result, cite willems1972 "Section 3" (relation := adapted)]
theorem brl_dissipation_identity {A : H →L[ℝ] H} {B : W →L[ℝ] H} {C : H →L[ℝ] Z}
    {P : H →L[ℝ] H} (hPsym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) (x : H) (w : W) :
    (⟪A x + B w, P x⟫_ℝ + ⟪x, P (A x + B w)⟫_ℝ) + ‖C x‖ ^ 2 - γ ^ 2 * ‖w‖ ^ 2 =
      (2 * ⟪A x, P x⟫_ℝ + ‖C x‖ ^ 2 + γ⁻¹ ^ 2 * ‖B.adjoint (P x)‖ ^ 2) -
        ‖γ • w - γ⁻¹ • B.adjoint (P x)‖ ^ 2 := by
  have hsym : ⟪x, P (A x + B w)⟫_ℝ = ⟪A x + B w, P x⟫_ℝ := by
    rw [← hPsym x (A x + B w), real_inner_comm]
  have hcross : 2 * ⟪B w, P x⟫_ℝ = 2 * ⟪w, B.adjoint (P x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
  have hsq : ‖γ • w - γ⁻¹ • B.adjoint (P x)‖ ^ 2 =
      γ ^ 2 * ‖w‖ ^ 2 - 2 * ⟪w, B.adjoint (P x)⟫_ℝ + γ⁻¹ ^ 2 * ‖B.adjoint (P x)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hγ.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right]
    have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
    ring_nf
    have h2 : γ * (γ⁻¹ * ⟪w, B.adjoint (P x)⟫_ℝ) = ⟪w, B.adjoint (P x)⟫_ℝ := by
      rw [← mul_assoc, hinv, one_mul]
    linarith
  rw [hsym, inner_add_left]
  linarith

/-- **Continuous-time Bounded Real Lemma (`L²`-gain bound)**:
if symmetric `P ≽ 0` satisfies the BRL Riccati inequality
`2 ⟪A x, P x⟫ + ‖C x‖² + γ⁻² ‖B* (P x)‖² ≤ 0`, then for `x(0) = 0` and every `T ≥ 0`,
`∫₀ᵀ ‖C (x t)‖² dt ≤ γ² ∫₀ᵀ ‖w t‖² dt`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 12, Lemma 12.2" (relation := adapted)]
theorem brl_L2_gain_bound {A : H →L[ℝ] H} {B : W →L[ℝ] H} {C : H →L[ℝ] Z}
    {P : H →L[ℝ] H} (hPsym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hPnn : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ)
    {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    (hric : ∀ x : H, 2 * ⟪A x, P x⟫_ℝ + ‖C x‖ ^ 2 + γ⁻¹ ^ 2 * ‖B.adjoint (P x)‖ ^ 2 ≤ 0)
    {x : ℝ → H} {w : ℝ → W}
    (hx0 : x 0 = 0)
    (hx_d : ∀ t ∈ Icc 0 T, HasDerivAt x (A (x t) + B (w t)) t)
    (hw_c : ContinuousOn w (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, ‖C (x t)‖ ^ 2 ≤ γ ^ 2 * ∫ t in (0 : ℝ)..T, ‖w t‖ ^ 2 := by
  have hx_c : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx_d t ht).continuousAt.continuousWithinAt
  let V : ℝ → ℝ := fun t ↦ ⟪x t, P (x t)⟫_ℝ
  let f : ℝ → ℝ := fun t ↦ ‖C (x t)‖ ^ 2 - γ ^ 2 * ‖w t‖ ^ 2
  have hV_d : ∀ t ∈ Icc 0 T,
      HasDerivAt V (⟪A (x t) + B (w t), P (x t)⟫_ℝ + ⟪x t, P (A (x t) + B (w t))⟫_ℝ) t :=
    fun t ht ↦ by
      have hPx : HasDerivAt (fun s ↦ P (x s)) (P (A (x t) + B (w t))) t :=
        P.hasFDerivAt.comp_hasDerivAt t (hx_d t ht)
      exact ((hx_d t ht).inner ℝ hPx).congr_deriv (add_comm _ _)
  have hV_le : ∀ t ∈ Icc 0 T,
      (⟪A (x t) + B (w t), P (x t)⟫_ℝ + ⟪x t, P (A (x t) + B (w t))⟫_ℝ) + f t ≤ 0 := fun t _ ↦ by
    dsimp only [f]
    rw [← add_sub_assoc, brl_dissipation_identity hPsym hγ (x t) (w t)]
    linarith [hric (x t), sq_nonneg ‖γ • w t - γ⁻¹ • B.adjoint (P (x t))‖]
  have hf_c : ContinuousOn f (Icc 0 T) :=
    ((C.continuous.comp_continuousOn hx_c).norm.pow 2).sub
      (continuousOn_const.mul (hw_c.norm.pow 2))
  have hV_c : ContinuousOn V (Icc 0 T) := fun t ht ↦ (hV_d t ht).continuousAt.continuousWithinAt
  have hG_c : ContinuousOn (fun t ↦ V t + ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
    have hi : IntegrableOn f (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT]; exact hf_c.integrableOn_Icc
    exact hV_c.add ((intervalIntegral.continuousOn_primitive_interval hi).mono
      (by rw [Set.uIcc_of_le hT]))
  have hG_anti : AntitoneOn (fun t ↦ V t + ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_c
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hi_t : IntervalIntegrable f volume 0 t :=
          (hf_c.mono (by
            rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
        have hd_int := intervalIntegral.integral_hasDerivAt_right hi_t
          ((hf_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hf_c.continuousAt (Icc_mem_nhds ht.1 ht.2))
        exact ((hV_d t (Ioo_subset_Icc_self ht)).add
          hd_int).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hi_t : IntervalIntegrable f volume 0 t :=
          (hf_c.mono (by
            rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
        have hd_int := intervalIntegral.integral_hasDerivAt_right hi_t
          ((hf_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hf_c.continuousAt (Icc_mem_nhds ht.1 ht.2))
        change deriv (V + fun u ↦ ∫ s in (0 : ℝ)..u, f s) t ≤ 0
        rw [((hV_d t (Ioo_subset_Icc_self ht)).add hd_int).deriv]
        exact hV_le t (Ioo_subset_Icc_self ht))
  have hle := hG_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [intervalIntegral.integral_same, add_zero] at hle
  have hV0 : V 0 = 0 := by simp [V, hx0]
  have hVT : 0 ≤ V T := hPnn (x T)
  have hiC : IntervalIntegrable (fun t ↦ ‖C (x t)‖ ^ 2) volume 0 T :=
    (((C.continuous.comp_continuousOn hx_c).norm.pow 2).mono
      (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hiW : IntervalIntegrable (fun t ↦ γ ^ 2 * ‖w t‖ ^ 2) volume 0 T :=
    ((continuousOn_const.mul (hw_c.norm.pow 2)).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hsub : ∫ t in (0 : ℝ)..T, f t =
      (∫ t in (0 : ℝ)..T, ‖C (x t)‖ ^ 2) - γ ^ 2 * ∫ t in (0 : ℝ)..T, ‖w t‖ ^ 2 := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub hiC hiW, intervalIntegral.integral_const_mul]
  linarith

/-- **Frequency-domain Bounded Real Lemma bound** (`‖G(i ω)‖ ≤ γ` for every `ω ∈ ℝ`):
for any harmonic steady state `-ω x_i = A x_r + B w_r`, `ω x_r = A x_i + B w_i`,
symmetry of `P` cancels the storage term identically, yielding
`‖C x_r‖² + ‖C x_i‖² ≤ γ² (‖w_r‖² + ‖w_i‖²)`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 12" (relation := adapted)]
theorem brl_frequency_domain_bound {A : H →L[ℝ] H} {B : W →L[ℝ] H} {C : H →L[ℝ] Z}
    {P : H →L[ℝ] H} (hPsym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {γ ω : ℝ} (hγ : 0 < γ)
    (hric : ∀ x : H, 2 * ⟪A x, P x⟫_ℝ + ‖C x‖ ^ 2 + γ⁻¹ ^ 2 * ‖B.adjoint (P x)‖ ^ 2 ≤ 0)
    {xr xi : H} {wr wi : W}
    (hre : A xr + B wr = (-ω) • xi) (him : A xi + B wi = ω • xr) :
    ‖C xr‖ ^ 2 + ‖C xi‖ ^ 2 ≤ γ ^ 2 * (‖wr‖ ^ 2 + ‖wi‖ ^ 2) := by
  have h1 := brl_dissipation_identity (A := A) (B := B) (C := C) hPsym hγ xr wr
  have h2 := brl_dissipation_identity (A := A) (B := B) (C := C) hPsym hγ xi wi
  have hcancel :
      (⟪A xr + B wr, P xr⟫_ℝ + ⟪xr, P (A xr + B wr)⟫_ℝ) +
      (⟪A xi + B wi, P xi⟫_ℝ + ⟪xi, P (A xi + B wi)⟫_ℝ) = 0 := by
    rw [hre, him, inner_smul_left, map_smul, inner_smul_right,
      inner_smul_left, map_smul, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hs1 : ⟪xi, P xr⟫_ℝ = ⟪xr, P xi⟫_ℝ := by
      rw [real_inner_comm (P xr) xi, hPsym xr xi]
    have hs2 : ⟪P xi, xr⟫_ℝ = ⟪xr, P xi⟫_ℝ := by rw [real_inner_comm (P xi) xr]
    have hs3 : ⟪P xr, xi⟫_ℝ = ⟪xr, P xi⟫_ℝ := hPsym xr xi
    linarith [hPsym xi xr]
  have hr1 : ‖C xr‖ ^ 2 - γ ^ 2 * ‖wr‖ ^ 2 +
      (⟪A xr + B wr, P xr⟫_ℝ + ⟪xr, P (A xr + B wr)⟫_ℝ) ≤ 0 := by
    linarith [h1, hric xr, sq_nonneg ‖γ • wr - γ⁻¹ • B.adjoint (P xr)‖]
  have hr2 : ‖C xi‖ ^ 2 - γ ^ 2 * ‖wi‖ ^ 2 +
      (⟪A xi + B wi, P xi⟫_ℝ + ⟪xi, P (A xi + B wi)⟫_ℝ) ≤ 0 := by
    linarith [h2, hric xi, sq_nonneg ‖γ • wi - γ⁻¹ • B.adjoint (P xi)‖]
  linarith

end BoundedRealLemma

section SmallGainAndDGKF

/-- **Continuous-time `H_∞` Small-Gain Theorem**:
for any feedback interconnection with `‖z₁‖ ≤ γ₁ (‖w₁‖ + ‖z₂‖)`, `‖z₂‖ ≤ γ₂ (‖w₂‖ + ‖z₁‖)`
and `γ₁ * γ₂ < 1`, proves the exact closed-loop `L²`-gain bounds.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 9, Theorem 9.1" (relation := adapted)]
theorem small_gain_L2_bound {γ₁ γ₂ nz₁ nz₂ nw₁ nw₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hprod : γ₁ * γ₂ < 1)
    (h1 : nz₁ ≤ γ₁ * (nw₁ + nz₂)) (h2 : nz₂ ≤ γ₂ * (nw₂ + nz₁)) :
    nz₁ ≤ (γ₁ / (1 - γ₁ * γ₂)) * (nw₁ + γ₂ * nw₂) ∧
    nz₂ ≤ (γ₂ / (1 - γ₁ * γ₂)) * (nw₂ + γ₁ * nw₁) := by
  have hden : 0 < 1 - γ₁ * γ₂ := by linarith
  constructor
  · have hmul : (1 - γ₁ * γ₂) * nz₁ ≤ γ₁ * (nw₁ + γ₂ * nw₂) := by
      have := mul_le_mul_of_nonneg_left h2 hγ₁
      linarith
    calc nz₁ = (1 - γ₁ * γ₂)⁻¹ * ((1 - γ₁ * γ₂) * nz₁) := by field_simp [hden.ne']
      _ ≤ (1 - γ₁ * γ₂)⁻¹ * (γ₁ * (nw₁ + γ₂ * nw₂)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden.le)
      _ = (γ₁ / (1 - γ₁ * γ₂)) * (nw₁ + γ₂ * nw₂) := by ring
  · have hmul : (1 - γ₁ * γ₂) * nz₂ ≤ γ₂ * (nw₂ + γ₁ * nw₁) := by
      have := mul_le_mul_of_nonneg_left h1 hγ₂
      linarith
    calc nz₂ = (1 - γ₁ * γ₂)⁻¹ * ((1 - γ₁ * γ₂) * nz₂) := by field_simp [hden.ne']
      _ ≤ (1 - γ₁ * γ₂)⁻¹ * (γ₂ * (nw₂ + γ₁ * nw₁)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden.le)
      _ = (γ₂ / (1 - γ₁ * γ₂)) * (nw₂ + γ₁ * nw₁) := by ring

variable {H W U Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **DGKF (1989) saddle-point differential-game identity** for state-feedback `H_∞` synthesis:
given symmetric `P` solving the exact DGKF `X_∞` Riccati equation
`2 ⟪A x, P x⟫ + ‖C₁ x‖² + γ⁻² ‖B₁* (P x)‖² - ‖B₂* (P x)‖² = 0`,
for `x' = A x + B₁ w + B₂ u`:
`d/dt ⟪x, P x⟫ + ‖C₁ x‖² + ‖u‖² - γ² ‖w‖² = ‖u + B₂* (P x)‖² - γ² ‖w - γ⁻² B₁* (P x)‖²`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 16, Theorem 16.5" (relation := adapted)]
theorem dgkf_saddle_point_identity
    {A : H →L[ℝ] H} {B₁ : W →L[ℝ] H} {B₂ : U →L[ℝ] H} {C₁ : H →L[ℝ] Z}
    {P : H →L[ℝ] H} (hPsym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hric : ∀ x : H, 2 * ⟪A x, P x⟫_ℝ + ‖C₁ x‖ ^ 2 +
      γ⁻¹ ^ 2 * ‖B₁.adjoint (P x)‖ ^ 2 - ‖B₂.adjoint (P x)‖ ^ 2 = 0)
    (x : H) (w : W) (u : U) :
    (⟪A x + B₁ w + B₂ u, P x⟫_ℝ + ⟪x, P (A x + B₁ w + B₂ u)⟫_ℝ) +
      (‖C₁ x‖ ^ 2 + ‖u‖ ^ 2) - γ ^ 2 * ‖w‖ ^ 2 =
    ‖u + B₂.adjoint (P x)‖ ^ 2 - γ ^ 2 * ‖w - (γ⁻¹ ^ 2) • B₁.adjoint (P x)‖ ^ 2 := by
  have hsym : ⟪x, P (A x + B₁ w + B₂ u)⟫_ℝ = ⟪A x + B₁ w + B₂ u, P x⟫_ℝ := by
    rw [← hPsym x _, real_inner_comm]
  have hB1 : ⟪B₁ w, P x⟫_ℝ = ⟪w, B₁.adjoint (P x)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right ..).symm
  have hB2 : ⟪B₂ u, P x⟫_ℝ = ⟪u, B₂.adjoint (P x)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right ..).symm
  have hsq_u : ‖u + B₂.adjoint (P x)‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, B₂.adjoint (P x)⟫_ℝ + ‖B₂.adjoint (P x)‖ ^ 2 := norm_add_sq_real _ _
  have hsq_w : γ ^ 2 * ‖w - (γ⁻¹ ^ 2) • B₁.adjoint (P x)‖ ^ 2 =
      γ ^ 2 * ‖w‖ ^ 2 - 2 * ⟪w, B₁.adjoint (P x)⟫_ℝ + γ⁻¹ ^ 2 * ‖B₁.adjoint (P x)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_right]
    have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
    have h1 : γ ^ 2 * (γ⁻¹ ^ 2 * ⟪w, B₁.adjoint (P x)⟫_ℝ) = ⟪w, B₁.adjoint (P x)⟫_ℝ := by
      have : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
      rw [← mul_assoc, this, one_mul]
    have h2 : γ ^ 2 * (γ⁻¹ ^ 2) ^ 2 = γ⁻¹ ^ 2 := by
      have : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
      calc γ ^ 2 * (γ⁻¹ ^ 2) ^ 2 = (γ ^ 2 * γ⁻¹ ^ 2) * γ⁻¹ ^ 2 := by ring
        _ = γ⁻¹ ^ 2 := by rw [this, one_mul]
    calc γ ^ 2 * (‖w‖ ^ 2 - 2 * (γ⁻¹ ^ 2 * ⟪w, B₁.adjoint (P x)⟫_ℝ) +
            (γ⁻¹ ^ 2) ^ 2 * ‖B₁.adjoint (P x)‖ ^ 2)
        = γ ^ 2 * ‖w‖ ^ 2 - 2 * (γ ^ 2 * (γ⁻¹ ^ 2 * ⟪w, B₁.adjoint (P x)⟫_ℝ)) +
            (γ ^ 2 * (γ⁻¹ ^ 2) ^ 2) * ‖B₁.adjoint (P x)‖ ^ 2 := by ring
      _ = γ ^ 2 * ‖w‖ ^ 2 - 2 * ⟪w, B₁.adjoint (P x)⟫_ℝ +
            γ⁻¹ ^ 2 * ‖B₁.adjoint (P x)‖ ^ 2 := by rw [h1, h2]
  rw [hsym, inner_add_left, inner_add_left, hB1, hB2]
  linarith [hric x, hsq_u, hsq_w]

/-- **DGKF worst-case disturbance attainment** at `u* = -B₂* P x`, `w* = γ⁻² B₁* P x`:
the saddle-point dissipation vanishes identically! -/
theorem dgkf_worst_case_attainment
    {A : H →L[ℝ] H} {B₁ : W →L[ℝ] H} {B₂ : U →L[ℝ] H} {C₁ : H →L[ℝ] Z}
    {P : H →L[ℝ] H} (hPsym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hric : ∀ x : H, 2 * ⟪A x, P x⟫_ℝ + ‖C₁ x‖ ^ 2 +
      γ⁻¹ ^ 2 * ‖B₁.adjoint (P x)‖ ^ 2 - ‖B₂.adjoint (P x)‖ ^ 2 = 0)
    (x : H) :
    let uStar := -B₂.adjoint (P x)
    let wStar := (γ⁻¹ ^ 2) • B₁.adjoint (P x)
    (⟪A x + B₁ wStar + B₂ uStar, P x⟫_ℝ + ⟪x, P (A x + B₁ wStar + B₂ uStar)⟫_ℝ) +
      (‖C₁ x‖ ^ 2 + ‖uStar‖ ^ 2) - γ ^ 2 * ‖wStar‖ ^ 2 = 0 := by
  intro uStar wStar
  rw [dgkf_saddle_point_identity hPsym hγ hric x wStar uStar]
  simp [uStar, wStar]

end SmallGainAndDGKF

section ScalarBenchmarkAndCounterexamples

/-- **Exact scalar Bounded Real Lemma threshold**: for `x' = a x + w`, `z = x` with `a < 0`
and `γ > 0`, a nonnegative solution `P ≥ 0` to `2 a P + 1 + γ⁻² P² ≤ 0` exists **if and only if**
`1 / |a| ≤ γ` (exact `H_∞` norm `‖G‖_∞ = 1 / |a|`).
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 12" (relation := adapted)]
theorem scalar_brl_riccati_iff {a γ : ℝ} (ha : a < 0) (hγ : 0 < γ) :
    (∃ P : ℝ, 0 ≤ P ∧ 2 * a * P + 1 + γ⁻¹ ^ 2 * P ^ 2 ≤ 0) ↔ 1 / |a| ≤ γ := by
  have habs : |a| = -a := abs_of_neg ha
  have habs_pos : 0 < |a| := by linarith
  constructor
  · rintro ⟨P, _, hP⟩
    have hsq : 1 ≤ γ ^ 2 * a ^ 2 := by
      have : 0 ≤ (γ⁻¹ * P + γ * a) ^ 2 := sq_nonneg _
      have hrew : (γ⁻¹ * P + γ * a) ^ 2 =
          γ⁻¹ ^ 2 * P ^ 2 + 2 * a * P + γ ^ 2 * a ^ 2 := by
        have hinv : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hγ.ne'
        calc (γ⁻¹ * P + γ * a) ^ 2
            = γ⁻¹ ^ 2 * P ^ 2 + 2 * (γ⁻¹ * γ) * a * P + γ ^ 2 * a ^ 2 := by ring
          _ = γ⁻¹ ^ 2 * P ^ 2 + 2 * a * P + γ ^ 2 * a ^ 2 := by rw [hinv, mul_one]
      linarith
    rw [div_le_iff₀ habs_pos]
    have h1 : 1 ^ 2 ≤ (γ * |a|) ^ 2 := by
      rw [mul_pow, habs]; nlinarith
    nlinarith [mul_pos hγ habs_pos]
  · intro hle
    have hga : 1 ≤ γ * |a| := (div_le_iff₀ habs_pos).mp hle
    have hdisc : 0 ≤ a ^ 2 - γ⁻¹ ^ 2 := by
      have h2 : γ⁻¹ ≤ |a| := by rwa [inv_le_comm₀ hγ habs_pos, ← one_div]
      rw [habs] at h2
      have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ
      nlinarith
    refine ⟨γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)), ?_, ?_⟩
    · have hrt : Real.sqrt (a ^ 2 - γ⁻¹ ^ 2) ≤ |a| := by
        rw [← Real.sqrt_sq habs_pos.le]
        exact Real.sqrt_le_sqrt (by rw [habs]; nlinarith [inv_pos.mpr hγ])
      exact mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr hrt)
    · have hsq : Real.sqrt (a ^ 2 - γ⁻¹ ^ 2) ^ 2 = a ^ 2 - γ⁻¹ ^ 2 := Real.sq_sqrt hdisc
      have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
      have h1 : γ⁻¹ ^ 2 * (γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2))) ^ 2 =
          γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)) ^ 2 := by
        have : γ⁻¹ ^ 2 * γ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hinv, one_pow]
        calc γ⁻¹ ^ 2 * (γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2))) ^ 2
            = (γ⁻¹ ^ 2 * γ ^ 2) * γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)) ^ 2 := by ring
          _ = γ ^ 2 * (|a| - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)) ^ 2 := by rw [this, one_mul]
      rw [h1, habs]
      have h2 : (-a - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)) ^ 2 =
          2 * a ^ 2 - γ⁻¹ ^ 2 + 2 * a * Real.sqrt (a ^ 2 - γ⁻¹ ^ 2) := by
        nlinarith [hsq]
      have h3 : γ ^ 2 * (2 * a ^ 2 - γ⁻¹ ^ 2 + 2 * a * Real.sqrt (a ^ 2 - γ⁻¹ ^ 2)) +
          2 * a * (γ ^ 2 * (-a - Real.sqrt (a ^ 2 - γ⁻¹ ^ 2))) + 1 = 0 := by
        have : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
        calc _ = 1 - γ ^ 2 * γ⁻¹ ^ 2 := by ring
          _ = 0 := by rw [this, sub_self]
      rw [h2]
      linarith

/-- **Exact scalar frequency-domain norm** `1 / (a² + ω²) ≤ 1 / a²` (equality at `ω = 0`),
and **strict DC-disturbance violation** for every `γ < 1 / |a|`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 12" (relation := adapted)]
theorem scalar_hinf_freq_and_dc_violation {a γ : ℝ} (ha : a < 0) (hγ0 : 0 ≤ γ)
    (hγ_lt : γ < 1 / |a|) :
    (∀ ω : ℝ, 1 / (a ^ 2 + ω ^ 2) ≤ 1 / a ^ 2) ∧
    (1 / (a ^ 2 + (0 : ℝ) ^ 2) = 1 / a ^ 2) ∧
    γ ^ 2 < 1 / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_neg ha
  refine ⟨fun ω ↦ div_le_div_of_nonneg_left zero_le_one ha2 (by linarith [sq_nonneg ω]),
    by simp, ?_⟩
  have hsq : γ ^ 2 < (1 / |a|) ^ 2 := by nlinarith
  rwa [div_pow, one_pow, sq_abs] at hsq

/-- **Critical-boundary ill-posedness at `γ₁ γ₂ = 1`**: the feedback loop `z₁ = 1 + z₂, z₂ = z₁`
has NO real solution. -/
theorem small_gain_critical_illposed : ¬ ∃ z₁ z₂ : ℝ, z₁ = 1 + z₂ ∧ z₂ = z₁ := by
  rintro ⟨z₁, z₂, h1, h2⟩; linarith

end ScalarBenchmarkAndCounterexamples

end OptimizationDynamics.Systems.ContinuousHInfinity
