/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LQR
public import OptimizationDynamics.OptimalControl.Controllability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Operator & Semigroup Infrastructure for Infinite-Horizon LQR

This module provides the operator-theoretic, semigroup, and finite-to-infinite Riccati limit
infrastructure on arbitrary complete real Hilbert spaces `H`, `U`, and `Y` supporting
`OptimizationDynamics.OptimalControl.InfiniteHorizonLQR`:

- `isPSD_inner_sq_le` and `isPSD_norm_sq_le`: Cauchy–Schwarz and norm-vs-quadratic-form bounds
  for positive semidefinite self-adjoint operators without spectral decomposition.
- `vigier_strong_convergence`: Vigier's theorem for monotone bounded families of PSD operators.
- `datko_pazy_hurwitz`: Datko–Pazy theorem (`L²` exponential semigroup bound implies `IsHurwitz`).
- `linear_variation_of_constants` and `exponential_l2_convolution_le`: variation of constants
  and the `L¹ * L² → L²` Young convolution bound via Tonelli's theorem.
- `IsAlgebraicRiccati`, `lqrInfiniteCost`, `lqrInfiniteState`, and
  `exists_algebraicRiccati_of_stabilizable`: existence of a PSD solution to the ARE as the strong
  limit of finite-horizon Differential Riccati solutions under stabilizability.
-/

@[expose] public section

namespace OptimizationDynamics
namespace OptimalControl

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

section OperatorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Generalized Cauchy–Schwarz inequality for a positive semidefinite self-adjoint operator `D`:
`⟪u, D v⟫_ℝ ^ 2 ≤ ⟪u, D u⟫_ℝ * ⟪v, D v⟫_ℝ`. -/
lemma isPSD_inner_sq_le {D : H →L[ℝ] H} (hD : IsPSD D) (u v : H) :
    ⟪u, D v⟫_ℝ ^ 2 ≤ ⟪u, D u⟫_ℝ * ⟪v, D v⟫_ℝ := by
  have hsym : ⟪v, D u⟫_ℝ = ⟪u, D v⟫_ℝ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD.1) v u).symm.trans
      (real_inner_comm (D v) u).symm
  have hquad : ∀ t : ℝ,
      0 ≤ ⟪u, D u⟫_ℝ + 2 * t * ⟪u, D v⟫_ℝ + t ^ 2 * ⟪v, D v⟫_ℝ := fun t ↦ by
    have h0 := hD.2 (u + t • v)
    have hexp : ⟪u + t • v, D (u + t • v)⟫_ℝ =
        ⟪u, D u⟫_ℝ + 2 * t * ⟪u, D v⟫_ℝ + t ^ 2 * ⟪v, D v⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hsym]
      ring
    linarith
  by_cases hv : ⟪v, D v⟫_ℝ = 0
  · by_cases huv : ⟪u, D v⟫_ℝ = 0
    · rw [huv, hv]; simp
    · exfalso
      have hbad := hquad (-(⟪u, D u⟫_ℝ + 1) / (2 * ⟪u, D v⟫_ℝ))
      rw [hv, mul_zero, add_zero] at hbad
      have h2ne : 2 * ⟪u, D v⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero huv
      have hcalc : 2 * (-(⟪u, D u⟫_ℝ + 1) / (2 * ⟪u, D v⟫_ℝ)) * ⟪u, D v⟫_ℝ =
          -(⟪u, D u⟫_ℝ + 1) := by
        field_simp [h2ne]
      rw [hcalc] at hbad
      linarith
  · have hv_pos : 0 < ⟪v, D v⟫_ℝ := lt_of_le_of_ne (hD.2 v) (Ne.symm hv)
    have hdisc := hquad (-⟪u, D v⟫_ℝ / ⟪v, D v⟫_ℝ)
    have hmul := mul_le_mul_of_nonneg_left hdisc hv_pos.le
    have hcalc : ⟪v, D v⟫_ℝ * (⟪u, D u⟫_ℝ + 2 * (-⟪u, D v⟫_ℝ / ⟪v, D v⟫_ℝ) * ⟪u, D v⟫_ℝ +
        (-⟪u, D v⟫_ℝ / ⟪v, D v⟫_ℝ) ^ 2 * ⟪v, D v⟫_ℝ) =
        ⟪u, D u⟫_ℝ * ⟪v, D v⟫_ℝ - ⟪u, D v⟫_ℝ ^ 2 := by
      field_simp [hv_pos.ne']
      ring
    rw [mul_zero, hcalc] at hmul
    linarith

/-- Norm-vs-quadratic-form bound for a positive semidefinite self-adjoint operator `D`:
`‖D x‖ ^ 2 ≤ ‖D‖ * ⟪x, D x⟫_ℝ`. -/
lemma isPSD_norm_sq_le {D : H →L[ℝ] H} (hD : IsPSD D) (x : H) :
    ‖D x‖ ^ 2 ≤ ‖D‖ * ⟪x, D x⟫_ℝ := by
  by_cases hx : ‖D x‖ = 0
  · rw [hx]; norm_num; exact mul_nonneg (norm_nonneg D) (hD.2 x)
  · have hx_pos : 0 < ‖D x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hcs := isPSD_inner_sq_le hD (D x) x
    have hleft : ⟪D x, D x⟫_ℝ ^ 2 = ‖D x‖ ^ 4 := by
      rw [real_inner_self_eq_norm_sq]; ring
    have hDDx : ⟪D x, D (D x)⟫_ℝ ≤ ‖D‖ * ‖D x‖ ^ 2 := by
      calc ⟪D x, D (D x)⟫_ℝ
          ≤ ‖D x‖ * ‖D (D x)‖ := real_inner_le_norm _ _
        _ ≤ ‖D x‖ * (‖D‖ * ‖D x‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) hx_pos.le
        _ = ‖D‖ * ‖D x‖ ^ 2 := by ring
    have h4 : ‖D x‖ ^ 4 ≤ ‖D‖ * ‖D x‖ ^ 2 * ⟪x, D x⟫_ℝ := by
      rw [← hleft]
      exact hcs.trans (mul_le_mul_of_nonneg_right hDDx (hD.2 x))
    have hsq_pos : 0 < ‖D x‖ ^ 2 := sq_pos_of_pos hx_pos
    have hcalc : ‖D x‖ ^ 2 = ‖D x‖ ^ 4 / ‖D x‖ ^ 2 := by field_simp [hsq_pos.ne']
    rw [hcalc]
    exact div_le_iff₀ hsq_pos |>.mpr (by linarith)

/-- **Vigier's Strong Convergence Theorem on Hilbert Spaces.**
Every monotone nondecreasing, uniformly bounded family `P : ℝ → H →L[ℝ] H` of positive
semidefinite self-adjoint operators converges strongly as `T → ∞` to a positive semidefinite
self-adjoint operator `P_inf : H →L[ℝ] H`. -/
theorem vigier_strong_convergence {P : ℝ → H →L[ℝ] H}
    (hpsd : ∀ T ≥ 0, IsPSD (P T))
    (hmono : ∀ ⦃T₁ T₂ : ℝ⦄, 0 ≤ T₁ → T₁ ≤ T₂ → ∀ x : H, ⟪x, P T₁ x⟫_ℝ ≤ ⟪x, P T₂ x⟫_ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ T ≥ 0, ∀ x : H, ⟪x, P T x⟫_ℝ ≤ C * ‖x‖ ^ 2) :
    ∃ P_inf : H →L[ℝ] H, IsPSD P_inf ∧
      (∀ x : H, Tendsto (fun T ↦ P T x) atTop (𝓝 (P_inf x))) ∧
      (∀ T ≥ 0, ∀ x : H, ⟪x, P T x⟫_ℝ ≤ ⟪x, P_inf x⟫_ℝ) ∧
      (∀ x : H, ⟪x, P_inf x⟫_ℝ ≤ C * ‖x‖ ^ 2) := by
  have hnorm_P : ∀ T ≥ 0, ‖P T‖ ≤ C := fun T hT ↦
    opNorm_le_of_isPSD_quad_le (hpsd T hT) hC (hbdd T hT)
  have hcauchy : ∀ x : H, Cauchy (atTop.map (fun T ↦ P T x)) := by
    intro x
    let S_x : Set ℝ := (fun T ↦ ⟪x, P T x⟫_ℝ) '' Ici 0
    have hS_ne : S_x.Nonempty := ⟨⟪x, P 0 x⟫_ℝ, 0, le_rfl, rfl⟩
    have hS_bdd : BddAbove S_x := ⟨C * ‖x‖ ^ 2, by rintro _ ⟨T, hT, rfl⟩; exact hbdd T hT x⟩
    let φ_x : ℝ := sSup S_x
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
    by_cases hC0 : C = 0
    · refine ⟨{0}, ?_, ?_⟩
      · refine Filter.mem_map.mpr ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        have hPT0 : ‖P T‖ = 0 := le_antisymm (by simpa [hC0] using hnorm_P T hT) (norm_nonneg _)
        have hPTx : P T x = 0 := norm_eq_zero.mp (le_antisymm
          ((P T).le_opNorm x |>.trans (by rw [hPT0, zero_mul])) (norm_nonneg _))
        simp [hPTx]
      · rintro a ha b hb; simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simpa
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      let δ : ℝ := ε ^ 2 / (2 * C)
      have hδ_pos : 0 < δ := by positivity
      have hlt : φ_x - δ < φ_x := by linarith
      obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hT₀_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      refine ⟨(fun T ↦ P T x) '' Ici T₀, Filter.mem_map.mpr ?_, ?_⟩
      · filter_upwards [eventually_ge_atTop T₀] with T hT
        exact ⟨T, hT, rfl⟩
      · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
        wlog h12 : T₁ ≤ T₂ generalizing T₁ T₂
        · rw [dist_comm]
          exact this T₂ hT₂ T₁ hT₁ (le_of_not_ge h12)
        have hT₁_nn : 0 ≤ T₁ := hT₀.trans hT₁
        have hT₂_nn : 0 ≤ T₂ := hT₁_nn.trans h12
        let D : H →L[ℝ] H := P T₂ - P T₁
        have hD_psd : IsPSD D := by
          refine ⟨(hpsd T₂ hT₂_nn).1.sub (hpsd T₁ hT₁_nn).1, fun y ↦ ?_⟩
          have hsub : ⟪y, D y⟫_ℝ = ⟪y, P T₂ y⟫_ℝ - ⟪y, P T₁ y⟫_ℝ := by
            simp [D, inner_sub_right]
          rw [hsub]
          linarith [hmono hT₁_nn h12 y]
        have hD_norm : ‖D‖ ≤ 2 * C :=
          (norm_sub_le (P T₂) (P T₁)).trans (by linarith [hnorm_P T₂ hT₂_nn, hnorm_P T₁ hT₁_nn])
        have hle_φ : ⟪x, P T₂ x⟫_ℝ ≤ φ_x := le_csSup hS_bdd ⟨T₂, hT₂_nn, rfl⟩
        have hgap : ⟪x, D x⟫_ℝ < δ := by
          have hsub : ⟪x, D x⟫_ℝ = ⟪x, P T₂ x⟫_ℝ - ⟪x, P T₁ x⟫_ℝ := by
            simp [D, inner_sub_right]
          rw [hsub]
          linarith [hmono hT₀ hT₁ x]
        have hdist_sq : dist (P T₁ x) (P T₂ x) ^ 2 < ε ^ 2 := by
          rw [dist_comm, dist_eq_norm]
          change ‖D x‖ ^ 2 < ε ^ 2
          calc ‖D x‖ ^ 2
              ≤ ‖D‖ * ⟪x, D x⟫_ℝ := isPSD_norm_sq_le hD_psd x
            _ ≤ (2 * C) * ⟪x, D x⟫_ℝ := mul_le_mul_of_nonneg_right hD_norm (hD_psd.2 x)
            _ < (2 * C) * δ := mul_lt_mul_of_pos_left hgap (by positivity)
            _ = ε ^ 2 := by dsimp [δ]; field_simp [hC_pos.ne']
        exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist_sq
  have hlim_ex : ∀ x : H, ∃ y : H, Tendsto (fun T ↦ P T x) atTop (𝓝 y) := fun x ↦
    CompleteSpace.complete (hcauchy x)
  choose raw hraw using hlim_ex
  have hadd : ∀ x y : H, raw (x + y) = raw x + raw y := fun x y ↦ by
    have ht1 := hraw (x + y)
    have ht2 := (hraw x).add (hraw y)
    have heq : (fun T ↦ P T (x + y)) = (fun T ↦ P T x + P T y) := funext fun T ↦ map_add (P T) x y
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hsmul : ∀ (c : ℝ) (x : H), raw (c • x) = c • raw x := fun c x ↦ by
    have ht1 := hraw (c • x)
    have ht2 := (hraw x).const_smul c
    have heq : (fun T ↦ P T (c • x)) = (fun T ↦ c • P T x) := funext fun T ↦ map_smul (P T) c x
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hnorm_raw : ∀ x : H, ‖raw x‖ ≤ C * ‖x‖ := fun x ↦ by
    refine le_of_tendsto (hraw x).norm ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (P T).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hnorm_P T hT) (norm_nonneg x))
  let L_raw : H →ₗ[ℝ] H :=
    { toFun := raw
      map_add' := hadd
      map_smul' := hsmul }
  let P_inf : H →L[ℝ] H := L_raw.mkContinuous C hnorm_raw
  have hP_lim : ∀ x : H, Tendsto (fun T ↦ P T x) atTop (𝓝 (P_inf x)) := hraw
  have hP_sa : IsSelfAdjoint P_inf := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have h1 : Tendsto (fun T ↦ ⟪P T x, y⟫_ℝ) atTop (𝓝 ⟪P_inf x, y⟫_ℝ) :=
      (hP_lim x).inner tendsto_const_nhds
    have h2 : Tendsto (fun T ↦ ⟪x, P T y⟫_ℝ) atTop (𝓝 ⟪x, P_inf y⟫_ℝ) :=
      tendsto_const_nhds.inner (hP_lim y)
    have h1' : Tendsto (fun T ↦ ⟪x, P T y⟫_ℝ) atTop (𝓝 ⟪P_inf x, y⟫_ℝ) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hpsd T hT).1) x y
      exact hsym
    exact tendsto_nhds_unique h1' h2
  have hP_nn : ∀ x : H, 0 ≤ ⟪x, P_inf x⟫_ℝ := fun x ↦ by
    refine ge_of_tendsto (tendsto_const_nhds.inner (hP_lim x)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hpsd T hT).2 x
  have hP_ge : ∀ T ≥ 0, ∀ x : H, ⟪x, P T x⟫_ℝ ≤ ⟪x, P_inf x⟫_ℝ := fun T hT x ↦ by
    refine ge_of_tendsto (tendsto_const_nhds.inner (hP_lim x)) ?_
    filter_upwards [eventually_ge_atTop T] with S hS
    exact hmono hT hS x
  have hP_ub : ∀ x : H, ⟪x, P_inf x⟫_ℝ ≤ C * ‖x‖ ^ 2 := fun x ↦ by
    refine le_of_tendsto (tendsto_const_nhds.inner (hP_lim x)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hbdd T hT x
  exact ⟨P_inf, ⟨hP_sa, hP_nn⟩, hP_lim, hP_ge, hP_ub⟩

end OperatorHelpers

section SemigroupAndConvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Datko–Pazy Exponential Stability Theorem.**
If a bounded linear operator `A : H →L[ℝ] H` satisfies `∫ t in 0..T, ‖exp (t • A) x‖² ≤ C_d ‖x‖²`
uniformly for all `x : H` and `T ≥ 0`, then `A` is exponentially stable (`IsHurwitz A`). -/
theorem datko_pazy_hurwitz (A : H →L[ℝ] H) {C_d : ℝ} (hCd : 0 < C_d)
    (hL2 : ∀ x : H, ∀ T ≥ 0,
      (∫ t in (0 : ℝ)..T, ‖NormedSpace.exp (t • A) x‖ ^ 2) ≤ C_d * ‖x‖ ^ 2) :
    IsHurwitz A := by
  let M₁ : ℝ := Real.exp ‖A‖
  have hM₁_pos : 0 < M₁ := Real.exp_pos _
  have hexp_unit : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ‖NormedSpace.exp (s • A)‖ ≤ M₁ := fun s hs ↦ by
    have hle := norm_exp_le ContinuousLinearMap.norm_id_le (s • A)
    rw [norm_smul, Real.norm_of_nonneg hs.1] at hle
    exact hle.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hs.2))
  let M₀ : ℝ := M₁ * Real.sqrt (C_d + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hunif : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M₀ := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ hM₀_pos.le fun x ↦ ?_
    by_cases ht1 : t ≤ 1
    · have h1 := (NormedSpace.exp (t • A)).le_opNorm x
      have h2 : ‖NormedSpace.exp (t • A)‖ ≤ M₁ := hexp_unit t ⟨ht, ht1⟩
      have h3 : M₁ ≤ M₀ := by
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (C_d + 1) :=
          Real.one_le_sqrt.mpr (by linarith)
        calc M₁ = M₁ * 1 := (mul_one _).symm
          _ ≤ M₁ * Real.sqrt (C_d + 1) := mul_le_mul_of_nonneg_left hsqrt hM₁_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg x))
    · push Not at ht1
      have hcont : Continuous (fun s : ℝ ↦ ‖NormedSpace.exp (s • A) x‖ ^ 2) :=
        (((continuous_exp_smul A).clm_apply continuous_const).norm).pow 2
      have hpoint : ∀ s : ℝ, s ∈ Icc (t - 1) t →
          ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ M₁ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 := by
        intro s hs
        have hsplit : NormedSpace.exp (t • A) x =
            NormedSpace.exp ((t - s) • A) (NormedSpace.exp (s • A) x) := by
          have hm : NormedSpace.exp ((t - s) • A) (NormedSpace.exp (s • A) x) =
              (NormedSpace.exp ((t - s) • A) * NormedSpace.exp (s • A)) x := rfl
          rw [hm, ← exp_smul_add, sub_add_cancel]
        have hts : t - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hnorm : ‖NormedSpace.exp (t • A) x‖ ≤ M₁ * ‖NormedSpace.exp (s • A) x‖ := by
          rw [hsplit]
          exact (NormedSpace.exp ((t - s) • A)).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (hexp_unit (t - s) hts) (norm_nonneg _))
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        simpa [mul_pow] using hpow
      have hint_sub : (∫ s in (t - 1)..t, ‖NormedSpace.exp (t • A) x‖ ^ 2) ≤
          ∫ s in (t - 1)..t, M₁ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const ((hcont.const_mul _).intervalIntegrable _ _)
          hpoint
      have hsub_le_full : (∫ s in (t - 1)..t, ‖NormedSpace.exp (s • A) x‖ ^ 2) ≤
          ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp (s • A) x‖ ^ 2 := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 (t - 1))
          (hcont.intervalIntegrable (μ := volume) (t - 1) t)
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..(t - 1), ‖NormedSpace.exp (s • A) x‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
        linarith
      have hsq : ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ (M₀ * ‖x‖) ^ 2 := by
        have h1 : ‖NormedSpace.exp (t • A) x‖ ^ 2 =
            ∫ _ in (t - 1)..t, ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
          simp
        rw [h1]
        calc (∫ _ in (t - 1)..t, ‖NormedSpace.exp (t • A) x‖ ^ 2)
            ≤ ∫ s in (t - 1)..t, M₁ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 := hint_sub
          _ = M₁ ^ 2 * ∫ s in (t - 1)..t, ‖NormedSpace.exp (s • A) x‖ ^ 2 :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ M₁ ^ 2 * ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp (s • A) x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsub_le_full (sq_nonneg M₁)
          _ ≤ M₁ ^ 2 * (C_d * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hL2 x t ht) (sq_nonneg M₁)
          _ ≤ M₁ ^ 2 * ((C_d + 1) * ‖x‖ ^ 2) := by gcongr; linarith
          _ = (M₀ * ‖x‖) ^ 2 := by
              dsimp [M₀]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
              ring
      exact le_of_sq_le_sq hsq (by positivity)
  have hdecay_inv : ∀ t : ℝ, 0 < t → ‖NormedSpace.exp (t • A)‖ ≤ M₀ * Real.sqrt (C_d / t) := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hcont : Continuous (fun s : ℝ ↦ ‖NormedSpace.exp (s • A) x‖ ^ 2) :=
      (((continuous_exp_smul A).clm_apply continuous_const).norm).pow 2
    have hpoint : ∀ s : ℝ, s ∈ Icc (0 : ℝ) t →
        ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ M₀ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 := by
      intro s hs
      have hsplit : NormedSpace.exp (t • A) x =
          NormedSpace.exp ((t - s) • A) (NormedSpace.exp (s • A) x) := by
        have hm : NormedSpace.exp ((t - s) • A) (NormedSpace.exp (s • A) x) =
            (NormedSpace.exp ((t - s) • A) * NormedSpace.exp (s • A)) x := rfl
        rw [hm, ← exp_smul_add, sub_add_cancel]
      have hnorm : ‖NormedSpace.exp (t • A) x‖ ≤ M₀ * ‖NormedSpace.exp (s • A) x‖ := by
        rw [hsplit]
        exact (NormedSpace.exp ((t - s) • A)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hunif (t - s) (by linarith [hs.2])) (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hint_t : (∫ _ in (0 : ℝ)..t, ‖NormedSpace.exp (t • A) x‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, M₀ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 :=
      intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
        ((hcont.const_mul _).intervalIntegrable _ _) hpoint
    have hlhs : ∫ _ in (0 : ℝ)..t, ‖NormedSpace.exp (t • A) x‖ ^ 2 =
        t * ‖NormedSpace.exp (t • A) x‖ ^ 2 := by simp
    have hrhs : ∫ s in (0 : ℝ)..t, M₀ ^ 2 * ‖NormedSpace.exp (s • A) x‖ ^ 2 =
        M₀ ^ 2 * ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp (s • A) x‖ ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    rw [hlhs, hrhs] at hint_t
    have hsq_t : t * ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ M₀ ^ 2 * (C_d * ‖x‖ ^ 2) :=
      hint_t.trans (mul_le_mul_of_nonneg_left (hL2 x t ht.le) (sq_nonneg M₀))
    have hsq : ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ (M₀ * Real.sqrt (C_d / t) * ‖x‖) ^ 2 := by
      have hdiv : ‖NormedSpace.exp (t • A) x‖ ^ 2 ≤ M₀ ^ 2 * (C_d / t) * ‖x‖ ^ 2 := by
        rw [← le_div_iff₀' ht] at hsq_t
        calc ‖NormedSpace.exp (t • A) x‖ ^ 2
            ≤ M₀ ^ 2 * (C_d * ‖x‖ ^ 2) / t := hsq_t
          _ = M₀ ^ 2 * (C_d / t) * ‖x‖ ^ 2 := by ring
      calc ‖NormedSpace.exp (t • A) x‖ ^ 2
          ≤ M₀ ^ 2 * (C_d / t) * ‖x‖ ^ 2 := hdiv
        _ = (M₀ * Real.sqrt (C_d / t) * ‖x‖) ^ 2 := by
            dsimp [M₀]
            simp only [mul_pow, Real.sq_sqrt (div_nonneg hCd.le ht.le),
              Real.sq_sqrt (by linarith : 0 ≤ C_d + 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  let T₀ : ℝ := 4 * M₀ ^ 2 * C_d + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hhalf : ‖NormedSpace.exp (T₀ • A)‖ ≤ (1 : ℝ) / 2 := by
    have h1 := hdecay_inv T₀ hT₀_pos
    have h2 : C_d / T₀ ≤ 1 / (4 * M₀ ^ 2) := by
      rw [div_le_div_iff₀ hT₀_pos (by positivity)]
      nlinarith [sq_nonneg M₀]
    have h3 : M₀ * Real.sqrt (C_d / T₀) ≤ 1 / 2 := by
      have hsq : (M₀ * Real.sqrt (C_d / T₀)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hCd.le hT₀_pos.le)]
        calc M₀ ^ 2 * (C_d / T₀)
            ≤ M₀ ^ 2 * (1 / (4 * M₀ ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg M₀)
          _ = (1 / 2 : ℝ) ^ 2 := by field_simp [hM₀_pos.ne']; ring
      exact le_of_sq_le_sq hsq (by positivity)
    exact h1.trans h3
  have hexp_pow : ∀ n : ℕ, NormedSpace.exp ((n : ℝ) • (T₀ • A)) =
      NormedSpace.exp (T₀ • A) ^ n := fun n ↦ by
    induction n with
    | zero => simp [NormedSpace.exp_zero]
    | succ k ih =>
      rw [Nat.cast_succ, exp_smul_add (k : ℝ) 1 (T₀ • A), one_smul, ih, pow_succ]
  let α : ℝ := Real.log 2 / T₀
  have hα_pos : 0 < α := div_pos (Real.log_pos one_lt_two) hT₀_pos
  refine ⟨2 * M₀, α, by positivity, hα_pos, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor (t / T₀)
  let r : ℝ := t - (n : ℝ) * T₀
  have hr_nn : 0 ≤ r := by
    have hfl : (n : ℝ) ≤ t / T₀ := Nat.floor_le (div_nonneg ht hT₀_pos.le)
    have hfl2 : (n : ℝ) * T₀ ≤ t := (le_div_iff₀ hT₀_pos).mp hfl
    dsimp [r]; linarith
  have hn_gt : t / T₀ - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one (t / T₀)
    dsimp [n] at *; linarith
  have hsplit : NormedSpace.exp (t • A) =
      NormedSpace.exp (r • A) * NormedSpace.exp ((n : ℝ) • (T₀ • A)) := by
    rw [show t = r + (n : ℝ) * T₀ by dsimp [r]; ring, exp_smul_add, smul_smul]
  have hpow_le : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp (-α * t) := by
    have hexp_half : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have h1 : ((1 : ℝ) / 2) ^ (n : ℝ) = Real.exp (-(n : ℝ) * Real.log 2) := by
      rw [hexp_half, ← Real.exp_mul]
      congr 1; ring
    rw [← Real.rpow_natCast ((1 : ℝ) / 2) n, h1]
    have h2 : 2 * Real.exp (-α * t) = Real.exp (Real.log 2 - α * t) := by
      rw [Real.exp_sub, Real.exp_log zero_lt_two, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    rw [h2, Real.exp_le_exp]
    have hα_mul : α * t = Real.log 2 * (t / T₀) := by dsimp [α]; ring
    nlinarith [Real.log_pos one_lt_two]
  have hnorm_pow_exp : ‖NormedSpace.exp (T₀ • A) ^ n‖ ≤ ‖NormedSpace.exp (T₀ • A)‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp only [hn0, pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' _ hn_pos
  calc ‖NormedSpace.exp (t • A)‖
      = ‖NormedSpace.exp (r • A) * NormedSpace.exp ((n : ℝ) • (T₀ • A))‖ := by rw [hsplit]
    _ ≤ ‖NormedSpace.exp (r • A)‖ * ‖NormedSpace.exp (T₀ • A) ^ n‖ := by
        rw [hexp_pow]; exact norm_mul_le _ _
    _ ≤ M₀ * ‖NormedSpace.exp (T₀ • A)‖ ^ n :=
        mul_le_mul (hunif r hr_nn) hnorm_pow_exp (norm_nonneg _) hM₀_pos.le
    _ ≤ M₀ * ((1 : ℝ) / 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhalf n) hM₀_pos.le
    _ ≤ M₀ * (2 * Real.exp (-α * t)) := mul_le_mul_of_nonneg_left hpow_le hM₀_pos.le
    _ = (2 * M₀) * Real.exp (-α * t) := by ring

/-- **Variation-of-Constants Formula for Carathéodory Linear ODEs.**
If `x` is continuous on `[0, T]`, `f ∈ L¹([0, T], H)`, and `x t = x₀ + ∫ s in 0..t, (A (x s) + f s)`
for all `t ∈ [0, T]`, then `x t = exp (t • A) x₀ + ∫ s in 0..t, exp ((t - s) • A) (f s)` on
`[0, T]`. -/
lemma linear_variation_of_constants (A : H →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) (x₀ : H)
    {x f : ℝ → H} (hx_cont : ContinuousOn x (Icc 0 T)) (hf_int : IntegrableOn f (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (A (x s) + f s)) :
    ∀ t ∈ Icc 0 T, x t =
      NormedSpace.exp (t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (f s) := by
  let g : ℝ → H := fun s ↦ A (x s) + f s
  have hg_int : IntegrableOn g (Icc 0 T) :=
    ((A.continuous.comp_continuousOn hx_cont).integrableOn_Icc).add hf_int
  have hx0 : x 0 = x₀ := by simpa using hx_eq 0 ⟨le_rfl, hT⟩
  obtain ⟨hx_ac, hx_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) (g := g) hT hg_int).mpr (fun t ht ↦ by rw [hx0]; exact hx_eq t ht)
  let ψ : ℝ → H →L[ℝ] H := fun s ↦ NormedSpace.exp (-s • A)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (-(ψ s * A)) s := fun s ↦ hasDerivAt_exp_neg_smul A s
  have hψ_cont : Continuous (fun s : ℝ ↦ -(ψ s * A)) :=
    (((continuous_exp_smul A).comp continuous_neg).mul continuous_const).neg
  have hψ_eq : ∀ t ∈ Icc 0 T, ψ t = (1 : H →L[ℝ] H) + ∫ s in (0 : ℝ)..t, -(ψ s * A) := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hψ_deriv s) (hψ_cont.intervalIntegrable 0 t)
    have h0 : ψ 0 = 1 := by simp [ψ, NormedSpace.exp_zero]
    rw [hftc, h0]
    abel
  have hψ0 : ψ 0 = 1 := by simp [ψ, NormedSpace.exp_zero]
  have hψ_int : IntegrableOn (fun s : ℝ ↦ -(ψ s * A)) (Icc 0 T) := hψ_cont.integrableOn_Icc
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 T :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := ψ) (g := fun s ↦ -(ψ s * A)) hT hψ_int).mpr
        (fun t ht ↦ by rw [hψ0]; exact hψ_eq t ht)).1
  let Φ : (H →L[ℝ] H) × H → H := fun p ↦ p.1 p.2
  have hΦ_smooth : ContDiff ℝ ⊤ Φ := contDiff_fst.clm_apply contDiff_snd
  have hz_ac : AbsolutelyContinuousOnInterval (fun s ↦ ψ s (x s)) 0 T :=
    (hψ_ac.prodMk hx_ac).comp_of_contDiffAt (φ := Φ) fun s _ ↦
      hΦ_smooth.contDiffAt.of_le le_top
  let h : ℝ → H := fun s ↦ ψ s (f s)
  have hh_int : IntegrableOn h (Icc 0 T) := by
    have hψ_cont0 : Continuous ψ := (continuous_exp_smul A).comp continuous_neg
    obtain ⟨Mψ, hMψ⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hψ_cont0.norm.continuousOn
    refine (hf_int.norm.const_mul Mψ).mono' ?_ ?_
    · exact Continuous.comp_aestronglyMeasurable₂
        isBoundedBilinearMap_apply.continuous
        (hψ_cont0.continuousOn.aestronglyMeasurable measurableSet_Icc)
        hf_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hψ_le : ‖ψ s‖ ≤ Mψ := hMψ ⟨s, hs, rfl⟩
      exact ((ψ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _))
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ ψ r (x r)) (h s) s := by
    filter_upwards [hx_deriv] with s hs
    have hprod := (hψ_deriv s).clm_apply hs
    have heq_d : (-(ψ s * A)) (x s) + ψ s (A (x s) + f s) = h s := by
      simp only [neg_apply, mul_apply_eq_comp, map_add, h]
      abel
    exact hprod.congr_deriv heq_d
  have hz_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hh_int).mp ⟨hz_ac, hz_deriv⟩
  intro t ht
  have hzt := hz_eq t ht
  have hz0 : ψ 0 (x 0) = x₀ := by
    have hx0 := hx_eq 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, add_zero] at hx0
    simp [ψ, NormedSpace.exp_zero, hx0]
  rw [hz0] at hzt
  have hmul_eq := congr_arg (fun y : H ↦ NormedSpace.exp (t • A) y) hzt
  have hleft : NormedSpace.exp (t • A) (ψ t (x t)) = x t := by
    have hm : NormedSpace.exp (t • A) (ψ t (x t)) =
        (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) (x t) := rfl
    rw [hm, exp_smul_mul_exp_neg_smul]; rfl
  have hcomm : NormedSpace.exp (t • A) (∫ s in (0 : ℝ)..t, h s) =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (t • A) (h s) := by
    have hh_ii : IntervalIntegrable h volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hh_int).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht))
    exact (ContinuousLinearMap.intervalIntegral_comp_comm (NormedSpace.exp (t • A)) hh_ii).symm
  have hint_simp : (∫ s in (0 : ℝ)..t, NormedSpace.exp (t • A) (h s)) =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (f s) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    have hm : NormedSpace.exp (t • A) (ψ s (f s)) =
        (NormedSpace.exp (t • A) * NormedSpace.exp (-s • A)) (f s) := rfl
    rw [hm, ← exp_smul_add, ← sub_eq_add_neg]
  rw [hleft, map_add, hcomm, hint_simp] at hmul_eq
  exact hmul_eq

/-- Elementary Cauchy–Schwarz inequality for integrals on an arbitrary measure space:
`(∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, f s ^ 2 ∂μ) * (∫ s, g s ^ 2 ∂μ)`. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf2 : Integrable (fun s ↦ f s ^ 2) μ) (hg2 : Integrable (fun s ↦ g s ^ 2) μ)
    (hfg : Integrable (fun s ↦ f s * g s) μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, f s ^ 2 ∂μ) * (∫ s, g s ^ 2 ∂μ) := by
  have hquad : ∀ c : ℝ,
      0 ≤ (∫ s, f s ^ 2 ∂μ) + 2 * c * (∫ s, f s * g s ∂μ) + c ^ 2 * (∫ s, g s ^ 2 ∂μ) := by
    intro c
    have hnn : 0 ≤ ∫ s, (f s + c * g s) ^ 2 ∂μ := integral_nonneg fun s ↦ sq_nonneg _
    have hid : (fun s ↦ (f s + c * g s) ^ 2) =
        (fun s ↦ f s ^ 2 + 2 * c * (f s * g s) + c ^ 2 * g s ^ 2) := funext fun s ↦ by ring
    have h1 : Integrable (fun s ↦ f s ^ 2 + 2 * c * (f s * g s)) μ :=
      hf2.add (hfg.const_mul (2 * c))
    have h_eq1 : (∫ s, f s ^ 2 + 2 * c * (f s * g s) + c ^ 2 * g s ^ 2 ∂μ) =
        (∫ s, f s ^ 2 + 2 * c * (f s * g s) ∂μ) + ∫ s, c ^ 2 * g s ^ 2 ∂μ :=
      integral_add h1 (hg2.const_mul (c ^ 2))
    have h_eq2 : (∫ s, f s ^ 2 + 2 * c * (f s * g s) ∂μ) =
        (∫ s, f s ^ 2 ∂μ) + ∫ s, 2 * c * (f s * g s) ∂μ :=
      integral_add hf2 (hfg.const_mul (2 * c))
    rw [hid, h_eq1, h_eq2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hg2_nn : 0 ≤ ∫ s, g s ^ 2 ∂μ := integral_nonneg fun s ↦ sq_nonneg _
  by_cases hg0 : ∫ s, g s ^ 2 ∂μ = 0
  · by_cases hfg0 : ∫ s, f s * g s ∂μ = 0
    · rw [hfg0, hg0]; simp
    · exfalso
      have hbad := hquad (-((∫ s, f s ^ 2 ∂μ) + 1) / (2 * ∫ s, f s * g s ∂μ))
      rw [hg0, mul_zero, add_zero] at hbad
      have h2ne : 2 * ∫ s, f s * g s ∂μ ≠ 0 := mul_ne_zero two_ne_zero hfg0
      have hcalc : 2 * (-((∫ s, f s ^ 2 ∂μ) + 1) / (2 * ∫ s, f s * g s ∂μ)) *
          (∫ s, f s * g s ∂μ) = -((∫ s, f s ^ 2 ∂μ) + 1) := by field_simp [h2ne]
      rw [hcalc] at hbad
      linarith
  · have hg2_pos : 0 < ∫ s, g s ^ 2 ∂μ := lt_of_le_of_ne hg2_nn (Ne.symm hg0)
    have hdisc := hquad (-(∫ s, f s * g s ∂μ) / (∫ s, g s ^ 2 ∂μ))
    have hmul := mul_le_mul_of_nonneg_left hdisc hg2_pos.le
    have hcalc : (∫ s, g s ^ 2 ∂μ) * ((∫ s, f s ^ 2 ∂μ) +
        2 * (-(∫ s, f s * g s ∂μ) / (∫ s, g s ^ 2 ∂μ)) * (∫ s, f s * g s ∂μ) +
        (-(∫ s, f s * g s ∂μ) / (∫ s, g s ^ 2 ∂μ)) ^ 2 * (∫ s, g s ^ 2 ∂μ)) =
        (∫ s, f s ^ 2 ∂μ) * (∫ s, g s ^ 2 ∂μ) - (∫ s, f s * g s ∂μ) ^ 2 := by
      field_simp [hg2_pos.ne']
      ring
    rw [mul_zero, hcalc] at hmul
    linarith

/-- **Young Convolution `L¹ * L² → L²` Bound for Exponential Kernels.**
For `α > 0` and `g ∈ L²([0, T], ℝ)` nonnegative, the causal exponential convolution
`h(t) = ∫ s in 0..t, exp (-α (t - s)) g(s)` satisfies
`∫ t in 0..T, h(t)² ≤ α⁻² ∫ s in 0..T, g(s)²`. -/
lemma exponential_l2_convolution_le {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg_sq : IntegrableOn (fun s ↦ g s ^ 2) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s) ^ 2) ≤
      (1 / α ^ 2) * ∫ s in (0 : ℝ)..T, g s ^ 2 := by
  have hg_int : IntegrableOn g (Icc 0 T) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 T) := continuousOn_const.integrableOn_Icc
    refine (h1.add hg_sq).mono' hg_meas ?_
    filter_upwards with s
    simp only [Real.norm_eq_abs, abs_of_nonneg (hg_nn s), Pi.add_apply]
    nlinarith [sq_nonneg (g s - 1), sq_nonneg (g s)]
  have hg_exp_int : IntegrableOn (fun s ↦ Real.exp (α * s) * g s) (Icc 0 T) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (α * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hg_int.continuousOn_mul hcont.continuousOn isCompact_Icc
  have hpoint : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s) ^ 2 ≤
        (1 / α) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2 := by
    intro t ht
    let μt : Measure ℝ := volume.restrict (Ioc 0 t)
    have hsub_t : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    let φ₁ : ℝ → ℝ := fun s ↦ Real.exp (-(α / 2) * (t - s))
    let φ₂ : ℝ → ℝ := fun s ↦ Real.exp (-(α / 2) * (t - s)) * g s
    have hφ₁_cont : Continuous φ₁ := by fun_prop
    have hφ₁_sq : Integrable (fun s ↦ φ₁ s ^ 2) μt := (hφ₁_cont.pow 2).integrableOn_Ioc
    have hφ₂_sq : Integrable (fun s ↦ φ₂ s ^ 2) μt := by
      refine (hg_sq.mono_set hsub_t).mono' ?_ ?_
      · exact ((hφ₁_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
          (hg_meas.mono_measure (Measure.restrict_mono hsub_t le_rfl))).pow 2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hle1 : Real.exp (-α * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.2]))
        have heq : φ₂ s ^ 2 = Real.exp (-α * (t - s)) * g s ^ 2 := by
          dsimp [φ₂]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        rw [heq]
        simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) hle1
    have hφ₁₂_int : Integrable (fun s ↦ φ₁ s * φ₂ s) μt := by
      refine (hg_int.mono_set hsub_t).mono' ?_ ?_
      · exact (hφ₁_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
          ((hφ₁_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
            (hg_meas.mono_measure (Measure.restrict_mono hsub_t le_rfl)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hle1 : Real.exp (-α * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.2]))
        have heq : φ₁ s * φ₂ s = Real.exp (-α * (t - s)) * g s := by
          dsimp [φ₁, φ₂]
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [heq]
        simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn s))]
        exact mul_le_of_le_one_left (hg_nn s) hle1
    have hcs := integral_mul_sq_le hφ₁_sq hφ₂_sq hφ₁₂_int
    have hL : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s) = ∫ s, φ₁ s * φ₂ s ∂μt := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp [φ₁, φ₂]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hR2 : (∫ s, φ₂ s ^ 2 ∂μt) = ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp [φ₂]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hR1 : ∫ s, φ₁ s ^ 2 ∂μt ≤ 1 / α := by
      have heq1 : ∫ s, φ₁ s ^ 2 ∂μt = ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp [φ₁]
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hderiv : ∀ s : ℝ,
          HasDerivAt (fun r ↦ (1 / α) * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s := by
        intro s
        have h1 : HasDerivAt (fun r ↦ -α * (t - r)) α s := by
          have := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
          simpa using this
        have h2 := (h1.exp).const_mul (1 / α)
        convert h2 using 1
        field_simp [hα.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hderiv s) (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [heq1, hftc, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hnn_exp : 0 ≤ (1 / α) * Real.exp (-α * (t - 0)) := by positivity
      linarith
    have hR2_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
    rw [hL]
    calc (∫ s, φ₁ s * φ₂ s ∂μt) ^ 2
        ≤ (∫ s, φ₁ s ^ 2 ∂μt) * (∫ s, φ₂ s ^ 2 ∂μt) := hcs
      _ = (∫ s, φ₁ s ^ 2 ∂μt) * (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2) := by
          rw [hR2]
      _ ≤ (1 / α) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2 :=
          mul_le_mul_of_nonneg_right hR1 hR2_nn
  let H_fun : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s
  have hH_eq : ∀ t ∈ Icc 0 T,
      H_fun t = Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * g s := fun t _ ↦ by
    dsimp [H_fun]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (α * s) * g s) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_exp_int) left_mem_uIcc
  have hH_cont : ContinuousOn H_fun (Icc 0 T) :=
    ContinuousOn.congr ((Continuous.continuousOn (by fun_prop)).mul hprim_cont) hH_eq
  have hH_sq_ii : IntervalIntegrable (fun t ↦ H_fun t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hH_cont.pow 2).integrableOn_Icc
  let F : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then Real.exp (-α * (t - s)) * g s ^ 2 else 0
  let μI : Measure ℝ := volume.restrict (Ioc 0 T)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μI.prod μI) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hmeas1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-α * (p.1 - p.2)) * g p.2 ^ 2)
        (μI.prod μI) := by
      have hexp_c : Continuous fun p : ℝ × ℝ ↦ Real.exp (-α * (p.1 - p.2)) := by fun_prop
      have hexp_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-α * (p.1 - p.2)))
          (μI.prod μI) := hexp_c.aestronglyMeasurable
      have hg2_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 ^ 2) (μI.prod μI) := by
        have hgsq : AEStronglyMeasurable (fun s ↦ g s ^ 2) μI :=
          (hg_sq.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
        exact hgsq.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact hexp_m.mul hg2_m
    have hF_ind : Function.uncurry F =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p : ℝ × ℝ ↦ Real.exp (-α * (p.1 - p.2)) * g p.2 ^ 2) := by
      ext p; simp [Function.uncurry, F, Set.indicator_apply]
    rw [hF_ind]
    exact hmeas1.indicator hset
  have hF_int : Integrable (Function.uncurry F) (μI.prod μI) := by
    have hbd_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * g p.2 ^ 2) (μI.prod μI) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μI :=
        (continuousOn_const : ContinuousOn _ (Icc 0 T)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      exact h1.mul_prod (hg_sq.mono_set Ioc_subset_Icc_self)
    refine hbd_int.mono' hF_meas ?_
    filter_upwards with p
    dsimp [Function.uncurry, F]
    split_ifs with hle
    · have hle1 : Real.exp (-α * (p.1 - p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp only [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-α * (p.1 - p.2)) * g p.2 ^ 2),
        one_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hle1
    · simp only [abs_zero, one_mul]
      exact sq_nonneg _
  have hinner_eq : ∀ t ∈ Ioc 0 T,
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s ^ 2) = ∫ s, F t s ∂μI := by
    intro t ht
    have hrest : μI.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
    rw [intervalIntegral.integral_of_le ht.1.le, ← hrest, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hst : s ≤ t
    · simp [F, hst, hs.1]
    · simp [F, hst, show s ∉ Ioc 0 t from fun h ↦ hst h.2]
  have houter_le : ∀ s ∈ Ioc 0 T, ∫ t, F t s ∂μI ≤ (1 / α) * g s ^ 2 := by
    intro s hs
    have heq_ind : ∫ t, F t s ∂μI =
        g s ^ 2 * ∫ t in s..T, Real.exp (-α * (t - s)) := by
      have hrest : μI.restrict (Ioc s T) = volume.restrict (Ioc s T) := by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_left hs.1.le)]
      rw [intervalIntegral.integral_of_le hs.2, ← hrest, ← integral_const_mul,
        ← integral_indicator (μ := μI) measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ t ∂μI, t ≠ s := ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht hts
      by_cases hst : s ≤ t
      · have hlt : s < t := lt_of_le_of_ne hst (Ne.symm hts)
        simp [F, hst, hlt, ht.2, mul_comm]
      · simp [F, hst, show t ∉ Ioc s T from fun h ↦ hst h.1.le]
    have hftc_le : ∫ t in s..T, Real.exp (-α * (t - s)) ≤ 1 / α := by
      have hderiv : ∀ r : ℝ,
          HasDerivAt (fun r ↦ -(1 / α) * Real.exp (-α * (r - s))) (Real.exp (-α * (r - s))) r := by
        intro r
        have h1 : HasDerivAt (fun r ↦ -α * (r - s)) (-α) r := by
          have := ((hasDerivAt_id r).sub (hasDerivAt_const r s)).const_mul (-α)
          simpa using this
        have h2 := (h1.exp).const_mul (-(1 / α))
        convert h2 using 1
        field_simp [hα.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hderiv r) (Continuous.intervalIntegrable (by fun_prop) s T)
      rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hnp : -(1 / α) * Real.exp (-α * (T - s)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
      linarith
    rw [heq_ind]
    calc g s ^ 2 * ∫ t in s..T, Real.exp (-α * (t - s))
        ≤ g s ^ 2 * (1 / α) := mul_le_mul_of_nonneg_left hftc_le (sq_nonneg _)
      _ = (1 / α) * g s ^ 2 := mul_comm _ _
  have hswap : ∫ t, (∫ s, F t s ∂μI) ∂μI = ∫ s, (∫ t, F t s ∂μI) ∂μI :=
    integral_integral_swap hF_int
  have hL_int : Integrable (fun t ↦ ∫ s, F t s ∂μI) μI := hF_int.integral_prod_left
  have hR_int : Integrable (fun s ↦ ∫ t, F t s ∂μI) μI := hF_int.integral_prod_right
  have hg2_muI : Integrable (fun s ↦ g s ^ 2) μI := hg_sq.mono_set Ioc_subset_Icc_self
  have hstep1 : (∫ t in (0 : ℝ)..T, H_fun t ^ 2) ≤
      (1 / α) * ∫ t, (∫ s, F t s ∂μI) ∂μI := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine integral_mono_ae (hH_sq_ii.1) (hL_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← hinner_eq t ht]
    exact hpoint t ⟨ht.1.le, ht.2⟩
  have hstep2 : ∫ s, (∫ t, F t s ∂μI) ∂μI ≤ (1 / α) * ∫ s in (0 : ℝ)..T, g s ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine integral_mono_ae hR_int (hg2_muI.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact houter_le s hs
  calc ∫ t in (0 : ℝ)..T, H_fun t ^ 2
      ≤ (1 / α) * ∫ t, (∫ s, F t s ∂μI) ∂μI := hstep1
    _ = (1 / α) * ∫ s, (∫ t, F t s ∂μI) ∂μI := by rw [hswap]
    _ ≤ (1 / α) * ((1 / α) * ∫ s in (0 : ℝ)..T, g s ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (1 / α ^ 2) * ∫ s in (0 : ℝ)..T, g s ^ 2 := by ring

end SemigroupAndConvolution

section AlgebraicRiccati

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Operator-valued Algebraic Riccati Equation (ARE):
`A† P + P A + Q - P S P = 0` where `S = B R⁻¹ B†`. -/
def IsAlgebraicRiccati (A S Q P : H →L[ℝ] H) : Prop :=
  A.adjoint.comp P + P.comp A + Q - P.comp (S.comp P) = 0

/-- Infinite-horizon quadratic LQR cost `∫_{s ∈ [0, ∞)} (⟪x(s), Q x(s)⟫ + ⟪u(s), R u(s)⟫)`. -/
noncomputable def lqrInfiniteCost (Q : H →L[ℝ] H) (R : U →L[ℝ] U)
    (x : ℝ → H) (u : ℝ → U) : ℝ :=
  ∫ s in Ici (0 : ℝ), (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)

/-- Global variation-of-constants state trajectory for the linear system `x'(t) = A x(t) + B u(t)`
with initial state `x(0) = x₀`. -/
noncomputable def lqrInfiniteState (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H)
    (u : ℝ → U) (t : ℝ) : H :=
  NormedSpace.exp (t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (B (u s))

omit [CompleteSpace U] in
/-- For any `L²([0, T], U)` control `u`, `lqrInfiniteState A B x₀ u` coincides with `lqrState`
on `[0, T]`. -/
lemma lqrInfiniteState_eqOn_lqrState (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T)) :
    EqOn (lqrInfiniteState A B x₀ u) (lqrState A B hT x₀ hu_meas hu_sq) (Icc 0 T) := by
  intro t ht
  have hvoc := linear_variation_of_constants A hT x₀
    (lqrState_continuousOn A B hT x₀ hu_meas hu_sq)
    (B.integrable_comp (integrableOn_of_sq_integrable hu_meas hu_sq))
    (lqrState_eq_add_intervalIntegral A B hT x₀ hu_meas hu_sq) t ht
  exact hvoc.symm

omit [CompleteSpace U] in
/-- Locally `L²` controls produce continuous `lqrInfiniteState` trajectories solving the integral
ODE on every `[0, T]`. -/
lemma lqrInfiniteState_eq_add_intervalIntegral (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T)) :
    ContinuousOn (lqrInfiniteState A B x₀ u) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, lqrInfiniteState A B x₀ u t =
      x₀ + ∫ s in (0 : ℝ)..t, (A (lqrInfiniteState A B x₀ u s) + B (u s)) := by
  have heq := lqrInfiniteState_eqOn_lqrState A B hT x₀ hu_meas hu_sq
  refine ⟨(lqrState_continuousOn A B hT x₀ hu_meas hu_sq).congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, lqrState_eq_add_intervalIntegral A B hT x₀ hu_meas hu_sq t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le ht.1] at hs
  rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]

private lemma isDifferentialRiccati_shift_zero (A S Q : H →L[ℝ] H) {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) {P : ℝ → H →L[ℝ] H} (hP : IsDifferentialRiccati A S Q 0 T P) :
    IsDifferentialRiccati A S Q 0 (T - t₀) (fun s ↦ P (s + t₀)) := by
  refine ⟨hP.1.comp (continuous_id.add continuous_const).continuousOn
    (fun s hs ↦ ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩), ?_, ?_⟩
  · simpa [sub_add_cancel] using hP.2.1
  · intro t ht
    have h1 := hP.2.2 (t + t₀) ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2]⟩
    have hshift := intervalIntegral.integral_comp_add_right
      (fun r ↦ A.adjoint.comp (P r) + (P r).comp A + Q - (P r).comp (S.comp (P r))) t₀
      (a := t) (b := T - t₀)
    have hT_eq : T - t₀ + t₀ = T := sub_add_cancel T t₀
    rw [hT_eq] at hshift
    dsimp only
    rw [h1, hshift]

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- **Stabilizability Existence and Strong Convergence of the Finite-Horizon DRE.**
Under stabilizability of `(A, B)`, PSD `Q`, and coercive self-adjoint `R`, the zero-terminal
finite-horizon DRE solutions `P_T(0)` are monotone nondecreasing in `T`, uniformly bounded in
operator norm, and converge strongly as `T → ∞` to a PSD solution `P_∞` of the ARE. -/
theorem exists_algebraicRiccati_of_stabilizable
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U)
    (hQ : IsPSD Q) (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    (hStab : IsStabilizable A B) :
    let S := B.comp (R_inv.comp B.adjoint)
    ∃ P_inf : H →L[ℝ] H,
      IsPSD P_inf ∧
      IsAlgebraicRiccati A S Q P_inf ∧
      (∀ (T : ℝ) (_hT : 0 ≤ T) (P_T : ℝ → H →L[ℝ] H),
        IsDifferentialRiccati A S Q 0 T P_T →
          ∀ x : H, ⟪x, P_T 0 x⟫_ℝ ≤ ⟪x, P_inf x⟫_ℝ) ∧
      (∀ x : H, Tendsto (fun T ↦
        if hT : 0 ≤ T then
          (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
            hR_sa hR_coer hR_inv)) 0 x
        else 0) atTop (𝓝 (P_inf x))) := by
  intro S
  let P_fin : ℝ → ℝ → H →L[ℝ] H := fun T t ↦
    if hT : 0 ≤ T then
      (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
        hR_sa hR_coer hR_inv)) t
    else 0
  have hP_spec : ∀ {T : ℝ} (hT : 0 ≤ T),
      IsDifferentialRiccati A S Q 0 T (P_fin T) ∧
      (∀ t ∈ Icc 0 T, IsPSD (P_fin T t)) ∧
      ∀ P' : ℝ → H →L[ℝ] H, IsDifferentialRiccati A S Q 0 T P' → EqOn P' (P_fin T) (Icc 0 T) := by
    intro T hT
    have hch := Classical.choose_spec
      (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero hR_sa hR_coer hR_inv)
    have hEq : ∀ t, P_fin T t =
        (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
          hR_sa hR_coer hR_inv)) t := fun t ↦ by simp [P_fin, hT]
    have heqfun : P_fin T = Classical.choose
        (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero hR_sa hR_coer hR_inv) :=
      funext hEq
    rw [heqfun]
    exact hch
  have hpsd0 : ∀ T ≥ 0, IsPSD (P_fin T 0) := fun T hT ↦ (hP_spec hT).2.1 0 ⟨le_rfl, hT⟩
  have hmono : ∀ ⦃T₁ T₂ : ℝ⦄, 0 ≤ T₁ → T₁ ≤ T₂ → ∀ x : H,
      ⟪x, P_fin T₁ 0 x⟫_ℝ ≤ ⟪x, P_fin T₂ 0 x⟫_ℝ := by
    intro T₁ T₂ hT₁ h12 x₀
    have hT₂ : 0 ≤ T₂ := hT₁.trans h12
    have hopt1 := lqr_finiteHorizon_optimal_control A B Q 0 R R_inv le_rfl hT₁ x₀ hQ isPSD_zero
      hR_sa hR_coer hR_inv (hP_spec hT₁).1
    have hopt2 := lqr_finiteHorizon_optimal_control A B Q 0 R R_inv le_rfl hT₂ x₀ hQ isPSD_zero
      hR_sa hR_coer hR_inv (hP_spec hT₂).1
    let x₂ := closedLoopState A S (P_fin T₂) le_rfl hT₂ (hP_spec hT₂).1.1 x₀
    let u₂ : ℝ → U := fun s ↦ -R_inv (B.adjoint (P_fin T₂ s (x₂ s)))
    have hu₂_cont1 : ContinuousOn u₂ (Icc 0 T₁) := hopt2.2.1.mono (Icc_subset_Icc_right h12)
    have hu₂_m1 : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T₁)) :=
      hu₂_cont1.aestronglyMeasurable measurableSet_Icc
    have hu₂_q1 : IntegrableOn (fun s ↦ ‖u₂ s‖ ^ 2) (Icc 0 T₁) :=
      (hu₂_cont1.norm.pow 2).integrableOn_Icc
    have hx₂_eq1 : EqOn x₂ (lqrState A B hT₁ x₀ hu₂_m1 hu₂_q1) (Icc 0 T₁) := by
      have hx₂_m := hopt2.2.2.1.choose
      have hx₂_q := hopt2.2.2.1.choose_spec.choose
      have hx₂_eq2 := hopt2.2.2.1.choose_spec.choose_spec
      have hcar1 := lqrState_caratheodory A B hT₁ hu₂_m1 hu₂_q1
      have hsol1 : ∀ t ∈ Icc 0 T₁,
          x₂ t = x₀ + ∫ s in (0 : ℝ)..t, (A (x₂ s) + B (u₂ s)) := fun t ht ↦ by
        have ht2 : t ∈ Icc 0 T₂ := ⟨ht.1, ht.2.trans h12⟩
        dsimp only [x₂]
        rw [hx₂_eq2 ht2, lqrState_eq_add_intervalIntegral A B hT₂ x₀ hx₂_m hx₂_q t ht2]
        congr 1
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht.1] at hs
        have hs2 : s ∈ Icc 0 T₂ := ⟨hs.1.le, (hs.2.trans ht.2).trans h12⟩
        dsimp only [u₂, x₂]
        rw [hx₂_eq2 hs2]
      exact fun t ht ↦ hcar1.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hopt2.1.mono (Icc_subset_Icc_right h12)) hsol1 ht
    have hle1 := (hopt1.2.2.2.2 u₂ hu₂_m1 hu₂_q1).1
    have hcost1_le2 : lqrQuadraticCost 0 Q R T₁ 0 (lqrState A B hT₁ x₀ hu₂_m1 hu₂_q1) u₂ ≤
        lqrQuadraticCost 0 Q R T₂ 0 x₂ u₂ := by
      dsimp only [lqrQuadraticCost]
      simp only [zero_apply, inner_zero_right, zero_add]
      have h_eq1 : (∫ s in (0 : ℝ)..T₁,
          (⟪lqrState A B hT₁ x₀ hu₂_m1 hu₂_q1 s,
              Q (lqrState A B hT₁ x₀ hu₂_m1 hu₂_q1 s)⟫_ℝ + ⟪u₂ s, R (u₂ s)⟫_ℝ)) =
          ∫ s in (0 : ℝ)..T₁, (⟪x₂ s, Q (x₂ s)⟫_ℝ + ⟪u₂ s, R (u₂ s)⟫_ℝ) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hT₁] at hs
        rw [← hx₂_eq1 ⟨hs.1.le, hs.2⟩]
      rw [h_eq1]
      have hcont2 : ContinuousOn (fun s ↦ ⟪x₂ s, Q (x₂ s)⟫_ℝ + ⟪u₂ s, R (u₂ s)⟫_ℝ) (Icc 0 T₂) :=
        (continuous_inner.comp_continuousOn
          (hopt2.1.prodMk (Q.continuous.comp_continuousOn hopt2.1))).add
          (continuous_inner.comp_continuousOn
            (hopt2.2.1.prodMk (R.continuous.comp_continuousOn hopt2.2.1)))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont2.mono (Icc_subset_Icc_right h12)).intervalIntegrable_of_Icc (μ := volume) hT₁)
        ((hcont2.mono (Icc_subset_Icc_left hT₁)).intervalIntegrable_of_Icc (μ := volume) h12)
      have hnn_tail : 0 ≤ ∫ s in T₁..T₂, (⟪x₂ s, Q (x₂ s)⟫_ℝ + ⟪u₂ s, R (u₂ s)⟫_ℝ) := by
        refine intervalIntegral.integral_nonneg (μ := volume) h12 fun s _ ↦ add_nonneg (hQ.2 _) ?_
        obtain ⟨μ, hμ, hRc⟩ := hR_coer
        exact (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
      linarith
    exact hle1.trans (hcost1_le2.trans hopt2.2.2.2.1.le)
  obtain ⟨K, M_s, α_s, hMs, hαs, hstab_decay⟩ := hStab
  let C_stab : ℝ := (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 / (2 * α_s)
  have hC_nn : 0 ≤ C_stab := by positivity
  have hbdd : ∀ T ≥ 0, ∀ x₀ : H, ⟪x₀, P_fin T 0 x₀⟫_ℝ ≤ C_stab * ‖x₀‖ ^ 2 := by
    intro T hT x₀
    let A_s : H →L[ℝ] H := A + B.comp K
    let xs : ℝ → H := fun t ↦ NormedSpace.exp (t • A_s) x₀
    let us : ℝ → U := fun t ↦ K (xs t)
    have hus_cont : Continuous us :=
      K.continuous.comp ((continuous_exp_smul A_s).clm_apply continuous_const)
    have hus_m : AEStronglyMeasurable us (volume.restrict (Icc 0 T)) :=
      hus_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hus_q : IntegrableOn (fun s ↦ ‖us s‖ ^ 2) (Icc 0 T) :=
      (hus_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hxs_cont : ContinuousOn xs (Icc 0 T) :=
      ((continuous_exp_smul A_s).clm_apply continuous_const).continuousOn
    have hxs_sol : ∀ t ∈ Icc 0 T, xs t = x₀ + ∫ s in (0 : ℝ)..t, (A (xs s) + B (us s)) := by
      intro t _
      have hderiv : ∀ s : ℝ, HasDerivAt xs (A (xs s) + B (us s)) s := fun s ↦ by
        have h := hasDerivAt_exp_smul_apply A_s x₀ s
        simpa [A_s, us, xs] using h
      have hcont_d : Continuous (fun s ↦ A (xs s) + B (us s)) :=
        (A.continuous.comp ((continuous_exp_smul A_s).clm_apply continuous_const)).add
          (B.continuous.comp hus_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont_d.intervalIntegrable 0 t)
      have hx0 : xs 0 = x₀ := by simp [xs, NormedSpace.exp_zero]
      rw [hftc, hx0]; abel
    have hxs_eq : EqOn xs (lqrState A B hT x₀ hus_m hus_q) (Icc 0 T) := fun t ht ↦
      (lqrState_caratheodory A B hT hus_m hus_q).eqOn_forwardSol_of_eq_add_intervalIntegral
        hxs_cont hxs_sol ht
    have hopt := lqr_finiteHorizon_optimal_control A B Q 0 R R_inv le_rfl hT x₀ hQ isPSD_zero
      hR_sa hR_coer hR_inv (hP_spec hT).1
    have hle := (hopt.2.2.2.2 us hus_m hus_q).1
    have hcost_eq : lqrQuadraticCost 0 Q R T 0 (lqrState A B hT x₀ hus_m hus_q) us =
        ∫ s in (0 : ℝ)..T, (⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ) := by
      dsimp only [lqrQuadraticCost]
      simp only [zero_apply, inner_zero_right, zero_add]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT] at hs
      rw [← hxs_eq ⟨hs.1.le, hs.2⟩]
    have hpoint : ∀ s ∈ Icc 0 T,
        ⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ ≤
          (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 := by
      intro s hs
      have hx_bd : ‖xs s‖ ≤ M_s * Real.exp (-α_s * s) * ‖x₀‖ :=
        (NormedSpace.exp (s • A_s)).le_opNorm x₀ |>.trans
          (mul_le_mul_of_nonneg_right (hstab_decay s hs.1) (norm_nonneg _))
      have hx_sq : ‖xs s‖ ^ 2 ≤ M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 := by
        calc ‖xs s‖ ^ 2
            ≤ (M_s * Real.exp (-α_s * s) * ‖x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_bd 2
          _ = M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 := by
              rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hu_sq : ‖us s‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖xs s‖ ^ 2 := by
        calc ‖K (xs s)‖ ^ 2
            ≤ (‖K‖ * ‖xs s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
          _ = ‖K‖ ^ 2 * ‖xs s‖ ^ 2 := by ring
      have hQ_bd : ⟪xs s, Q (xs s)⟫_ℝ ≤ ‖Q‖ * ‖xs s‖ ^ 2 := by
        calc ⟪xs s, Q (xs s)⟫_ℝ
            ≤ ‖xs s‖ * ‖Q (xs s)‖ := real_inner_le_norm _ _
          _ ≤ ‖xs s‖ * (‖Q‖ * ‖xs s‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
          _ = ‖Q‖ * ‖xs s‖ ^ 2 := by ring
      have hR_bd : ⟪us s, R (us s)⟫_ℝ ≤ ‖R‖ * ‖us s‖ ^ 2 := by
        calc ⟪us s, R (us s)⟫_ℝ
            ≤ ‖us s‖ * ‖R (us s)‖ := real_inner_le_norm _ _
          _ ≤ ‖us s‖ * (‖R‖ * ‖us s‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
          _ = ‖R‖ * ‖us s‖ ^ 2 := by ring
      have hcost_bound : ⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ ≤
          (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 := by
        calc ⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ
            ≤ ‖Q‖ * ‖xs s‖ ^ 2 + ‖R‖ * ‖us s‖ ^ 2 := add_le_add hQ_bd hR_bd
          _ ≤ ‖Q‖ * ‖xs s‖ ^ 2 + ‖R‖ * (‖K‖ ^ 2 * ‖xs s‖ ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_sq (norm_nonneg R))
          _ = (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * ‖xs s‖ ^ 2 := by ring
          _ ≤ (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * (M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hx_sq (by positivity)
          _ = (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 := by ring
      exact hcost_bound
    let xs_cont : Continuous xs := (continuous_exp_smul A_s).clm_apply continuous_const
    have hcont_cost : Continuous (fun s ↦ ⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ) :=
      (xs_cont.inner (Q.continuous.comp xs_cont)).add
        (hus_cont.inner (R.continuous.comp hus_cont))
    have hint_bd : (∫ s in (0 : ℝ)..T, (⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ)) ≤
        C_stab * ‖x₀‖ ^ 2 := by
      let c₀ : ℝ := (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 * ‖x₀‖ ^ 2
      have hderiv : ∀ r : ℝ,
          HasDerivAt (fun r ↦ -(c₀ / (2 * α_s)) * Real.exp (-2 * α_s * r))
            (c₀ * Real.exp (-2 * α_s * r)) r := by
        intro r
        have h1 : HasDerivAt (fun r ↦ -2 * α_s * r) (-2 * α_s) r := by
          simpa using (hasDerivAt_id r).const_mul (-2 * α_s)
        have h2 := (h1.exp).const_mul (-(c₀ / (2 * α_s)))
        convert h2 using 1
        field_simp [hαs.ne']
      have hint_exp : ∫ s in (0 : ℝ)..T, c₀ * Real.exp (-2 * α_s * s) ≤ C_stab * ‖x₀‖ ^ 2 := by
        have hcont_exp : Continuous (fun r : ℝ ↦ c₀ * Real.exp (-2 * α_s * r)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ hderiv r) (hcont_exp.intervalIntegrable 0 T)
        rw [hftc, mul_zero, Real.exp_zero, mul_one]
        have hnp : -(c₀ / (2 * α_s)) * Real.exp (-2 * α_s * T) ≤ 0 := by
          have hc0 : 0 ≤ c₀ := by positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc0 (by positivity)))
            (Real.exp_pos _).le
        have hCeq : c₀ / (2 * α_s) = C_stab * ‖x₀‖ ^ 2 := by dsimp [c₀, C_stab]; ring
        linarith
      have hcont_exp : Continuous (fun r : ℝ ↦ c₀ * Real.exp (-2 * α_s * r)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hmono_int := intervalIntegral.integral_mono_on (μ := volume) hT
        (hcont_cost.intervalIntegrable (μ := volume) 0 T)
        (hcont_exp.intervalIntegrable (μ := volume) 0 T) (fun s hs ↦ by
          calc ⟪xs s, Q (xs s)⟫_ℝ + ⟪us s, R (us s)⟫_ℝ
              ≤ (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * M_s ^ 2 * Real.exp (-2 * α_s * s) * ‖x₀‖ ^ 2 :=
                hpoint s hs
            _ = c₀ * Real.exp (-2 * α_s * s) := by dsimp [c₀]; ring)
      exact hmono_int.trans hint_exp
    exact hle.trans (by rw [hcost_eq]; exact hint_bd)
  obtain ⟨P_inf, hP_inf_psd, hP_lim, hP_ge, _⟩ :=
    vigier_strong_convergence hpsd0 hmono hC_nn hbdd
  have hP_fin_norm : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ‖P_fin T t‖ ≤ C_stab := by
    intro T hT t ht
    have hshift := isDifferentialRiccati_shift_zero A S Q ht (hP_spec hT).1
    have heq_shift : EqOn (fun s ↦ P_fin T (s + t)) (P_fin (T - t)) (Icc 0 (T - t)) :=
      (hP_spec (sub_nonneg.mpr ht.2)).2.2 _ hshift
    have hpt : P_fin T t = P_fin (T - t) 0 := by
      simpa using heq_shift ⟨le_rfl, sub_nonneg.mpr ht.2⟩
    rw [hpt]
    exact opNorm_le_of_isPSD_quad_le (hpsd0 (T - t) (sub_nonneg.mpr ht.2)) hC_nn
      (hbdd (T - t) (sub_nonneg.mpr ht.2))
  have hP_inf_norm : ‖P_inf‖ ≤ C_stab :=
    opNorm_le_of_isPSD_quad_le hP_inf_psd hC_nn fun x ↦ by
      refine le_of_tendsto (tendsto_const_nhds.inner (hP_lim x)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact hbdd T hT x
  have hARE : IsAlgebraicRiccati A S Q P_inf := by
    dsimp only [IsAlgebraicRiccati]
    ext x
    rw [zero_apply]
    let RHS_inf : H := (A.adjoint.comp P_inf + P_inf.comp A + Q - P_inf.comp (S.comp P_inf)) x
    let F : ℝ → ℝ → H := fun T s ↦
      (A.adjoint.comp (P_fin T s) + (P_fin T s).comp A + Q -
        (P_fin T s).comp (S.comp (P_fin T s))) x
    have hF_lim : ∀ s ∈ Ioc (0 : ℝ) 1, Tendsto (fun T ↦ F T s) atTop (𝓝 RHS_inf) := by
      intro s hs
      have hPTs_at : ∀ y : H, Tendsto (fun T ↦ P_fin T s y) atTop (𝓝 (P_inf y)) := fun y ↦ by
        have heq_ev : ∀ᶠ T in atTop, P_fin T s y = P_fin (T - s) 0 y := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hT⟩
          have hTs : 0 ≤ T - s := by linarith [hs.2]
          have hshift := isDifferentialRiccati_shift_zero A S Q hsT (hP_spec (by linarith [hs.1])).1
          have heq_shift := (hP_spec hTs).2.2 _ hshift
          simpa using congr_arg (fun L : H →L[ℝ] H ↦ L y) (heq_shift ⟨le_rfl, hTs⟩)
        exact ((hP_lim y).comp (tendsto_id.atTop_add tendsto_const_nhds)).congr'
          (heq_ev.mono fun _ h ↦ h.symm)
      have hPTs : Tendsto (fun T ↦ P_fin T s x) atTop (𝓝 (P_inf x)) := hPTs_at x
      have h1 : Tendsto (fun T ↦ A.adjoint (P_fin T s x)) atTop (𝓝 (A.adjoint (P_inf x))) :=
        A.adjoint.continuous.tendsto _ |>.comp hPTs
      have hPTs_Ax : Tendsto (fun T ↦ P_fin T s (A x)) atTop (𝓝 (P_inf (A x))) := hPTs_at (A x)
      have hPTs_SP : Tendsto (fun T ↦ P_fin T s (S (P_fin T s x))) atTop
          (𝓝 (P_inf (S (P_inf x)))) := by
        have hSP_inf : Tendsto (fun T ↦ P_fin T s (S (P_inf x))) atTop (𝓝 (P_inf (S (P_inf x)))) :=
          hPTs_at (S (P_inf x))
        have hdiff_zero : Tendsto (fun T ↦ P_fin T s (S (P_fin T s x - P_inf x))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (g := fun T ↦ (C_stab * ‖S‖) * ‖P_fin T s x - P_inf x‖)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hT⟩
            calc ‖P_fin T s (S (P_fin T s x - P_inf x))‖
                ≤ ‖P_fin T s‖ * ‖S (P_fin T s x - P_inf x)‖ := (P_fin T s).le_opNorm _
              _ ≤ C_stab * (‖S‖ * ‖P_fin T s x - P_inf x‖) :=
                  mul_le_mul (hP_fin_norm T (by linarith) s hsT) (S.le_opNorm _)
                    (norm_nonneg _) hC_nn
              _ = (C_stab * ‖S‖) * ‖P_fin T s x - P_inf x‖ := by ring
          · have hPTs_sub : Tendsto (fun T ↦ P_fin T s x - P_inf x) atTop (𝓝 0) := by
              simpa [sub_self] using hPTs.sub (tendsto_const_nhds : Tendsto (fun _ ↦ P_inf x) _ _)
            have hnorm_z : Tendsto (fun T ↦ ‖P_fin T s x - P_inf x‖) atTop (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mp hPTs_sub
            simpa using hnorm_z.const_mul (C_stab * ‖S‖)
        have heq_sum : (fun T ↦ P_fin T s (S (P_fin T s x))) =
            fun T ↦ P_fin T s (S (P_fin T s x - P_inf x)) + P_fin T s (S (P_inf x)) := by
          ext T; simp only [map_sub, sub_add_cancel]
        rw [heq_sum]
        simpa using hdiff_zero.add hSP_inf
      have hconstQ : Tendsto (fun _ : ℝ ↦ Q x) atTop (𝓝 (Q x)) := tendsto_const_nhds
      have hcomb := ((h1.add hPTs_Ax).add hconstQ).sub hPTs_SP
      simpa [F, RHS_inf] using hcomb
    let M_bd : ℝ := (2 * ‖A‖ * C_stab + ‖Q‖ + C_stab ^ 2 * ‖S‖) * ‖x‖
    have hF_meas : ∀ᶠ T in atTop,
        AEStronglyMeasurable (F T) (volume.restrict (Ioc 0 1)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hP_c : ContinuousOn (P_fin T) (Icc 0 1) :=
        (hP_spec (by linarith)).1.1.mono (Icc_subset_Icc_right hT)
      have hcont_F : ContinuousOn (F T) (Icc 0 1) := by
        have h1c : ContinuousOn (fun s ↦ A.adjoint (P_fin T s x)) (Icc 0 1) :=
          A.adjoint.continuous.comp_continuousOn
            (isBoundedBilinearMap_apply.continuous.comp_continuousOn
              (hP_c.prodMk continuousOn_const))
        have h2c : ContinuousOn (fun s ↦ P_fin T s (A x)) (Icc 0 1) :=
          isBoundedBilinearMap_apply.continuous.comp_continuousOn (hP_c.prodMk continuousOn_const)
        have h4c : ContinuousOn (fun s ↦ P_fin T s (S (P_fin T s x))) (Icc 0 1) :=
          isBoundedBilinearMap_apply.continuous.comp_continuousOn
            (hP_c.prodMk (S.continuous.comp_continuousOn
              (isBoundedBilinearMap_apply.continuous.comp_continuousOn
                (hP_c.prodMk continuousOn_const))))
        exact (((h1c.add h2c).add continuousOn_const).sub h4c)
      exact (hcont_F.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_bd : ∀ᶠ T in atTop, ∀ᵐ s ∂volume.restrict (Ioc 0 1), ‖F T s‖ ≤ M_bd := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hT⟩
      have hPs := hP_fin_norm T (by linarith) s hsT
      have h1 : ‖A.adjoint (P_fin T s x)‖ ≤ ‖A‖ * C_stab * ‖x‖ := by
        calc ‖A.adjoint (P_fin T s x)‖
            ≤ ‖A.adjoint‖ * ‖P_fin T s x‖ := A.adjoint.le_opNorm _
          _ = ‖A‖ * ‖P_fin T s x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ ‖A‖ * (‖P_fin T s‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((P_fin T s).le_opNorm x) (norm_nonneg _)
          _ ≤ ‖A‖ * (C_stab * ‖x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPs (norm_nonneg _))
                (norm_nonneg _)
          _ = ‖A‖ * C_stab * ‖x‖ := by ring
      have h2 : ‖P_fin T s (A x)‖ ≤ ‖A‖ * C_stab * ‖x‖ := by
        calc ‖P_fin T s (A x)‖
            ≤ ‖P_fin T s‖ * ‖A x‖ := (P_fin T s).le_opNorm _
          _ ≤ C_stab * (‖A‖ * ‖x‖) := mul_le_mul hPs (A.le_opNorm x) (norm_nonneg _) hC_nn
          _ = ‖A‖ * C_stab * ‖x‖ := by ring
      have h3 : ‖Q x‖ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm x
      have h4 : ‖P_fin T s (S (P_fin T s x))‖ ≤ C_stab ^ 2 * ‖S‖ * ‖x‖ := by
        calc ‖P_fin T s (S (P_fin T s x))‖
            ≤ ‖P_fin T s‖ * ‖S (P_fin T s x)‖ := (P_fin T s).le_opNorm _
          _ ≤ C_stab * (‖S‖ * ‖P_fin T s x‖) :=
              mul_le_mul hPs (S.le_opNorm _) (norm_nonneg _) hC_nn
          _ ≤ C_stab * (‖S‖ * (C_stab * ‖x‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((P_fin T s).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right hPs (norm_nonneg _)))
                (norm_nonneg _)) hC_nn
          _ = C_stab ^ 2 * ‖S‖ * ‖x‖ := by ring
      dsimp only [F, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply]
      calc ‖A.adjoint (P_fin T s x) + P_fin T s (A x) + Q x - P_fin T s (S (P_fin T s x))‖
          ≤ ‖A.adjoint (P_fin T s x) + P_fin T s (A x) + Q x‖ + ‖P_fin T s (S (P_fin T s x))‖ :=
              norm_sub_le _ _
        _ ≤ (‖A.adjoint (P_fin T s x)‖ + ‖P_fin T s (A x)‖) + ‖Q x‖ +
              ‖P_fin T s (S (P_fin T s x))‖ := by
              gcongr; exact norm_add_le _ _ |>.trans (by gcongr; exact norm_add_le _ _)
        _ ≤ (‖A‖ * C_stab * ‖x‖ + ‖A‖ * C_stab * ‖x‖) + ‖Q‖ * ‖x‖ + C_stab ^ 2 * ‖S‖ * ‖x‖ := by
              gcongr
        _ = M_bd := by dsimp [M_bd]; ring
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun _ ↦ M_bd) hF_meas hF_bd
      ((continuousOn_const : ContinuousOn _ (Icc (0 : ℝ) 1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hF_lim))
    have hRHS_eq : ∫ _ in Ioc (0 : ℝ) 1, RHS_inf = RHS_inf := by
      rw [setIntegral_const]
      simp [Measure.real, Real.volume_Ioc]
    have hLHS_zero : Tendsto (fun T ↦ ∫ s in Ioc (0 : ℝ) 1, F T s) atTop (𝓝 0) := by
      have hev_eq : ∀ᶠ T in atTop, ∫ s in Ioc (0 : ℝ) 1, F T s = P_fin T 0 x - P_fin T 1 x := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hdre := (hP_spec (by linarith)).1
        have h0 := hdre.2.2 0 ⟨le_rfl, by linarith⟩
        have h1 := hdre.2.2 1 ⟨zero_le_one, hT⟩
        have hcont_op : ContinuousOn
            (fun s ↦ A.adjoint.comp (P_fin T s) + (P_fin T s).comp A + Q -
              (P_fin T s).comp (S.comp (P_fin T s))) (Icc 0 T) := by
          have hP_c := hdre.1
          have h1c : ContinuousOn (fun s ↦ A.adjoint.comp (P_fin T s)) (Icc 0 T) :=
            isBoundedBilinearMap_comp.continuous.comp_continuousOn (continuousOn_const.prodMk hP_c)
          have h2c : ContinuousOn (fun s ↦ (P_fin T s).comp A) (Icc 0 T) :=
            isBoundedBilinearMap_comp.continuous.comp_continuousOn (hP_c.prodMk continuousOn_const)
          have h4c : ContinuousOn (fun s ↦ (P_fin T s).comp (S.comp (P_fin T s))) (Icc 0 T) :=
            isBoundedBilinearMap_comp.continuous.comp_continuousOn
              (hP_c.prodMk (isBoundedBilinearMap_comp.continuous.comp_continuousOn
                (continuousOn_const.prodMk hP_c)))
          exact ((h1c.add h2c).add continuousOn_const).sub h4c
        have hii : IntervalIntegrable
            (fun s ↦ A.adjoint.comp (P_fin T s) + (P_fin T s).comp A + Q -
              (P_fin T s).comp (S.comp (P_fin T s))) volume 0 T :=
          hcont_op.intervalIntegrable_of_Icc (μ := volume) (by linarith)
        have h1_mem : (1 : ℝ) ∈ uIcc 0 T := uIcc_of_le (zero_le_one.trans hT) ▸ ⟨zero_le_one, hT⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc h1_mem))
          (hii.mono_set (uIcc_subset_uIcc h1_mem right_mem_uIcc))
        have hsub_op : P_fin T 0 - P_fin T 1 =
            ∫ s in (0 : ℝ)..1, (A.adjoint.comp (P_fin T s) + (P_fin T s).comp A + Q -
              (P_fin T s).comp (S.comp (P_fin T s))) := by
          rw [h0, h1, zero_add, zero_add, ← hsplit]; abel
        have hsub_x : P_fin T 0 x - P_fin T 1 x =
            ∫ s in (0 : ℝ)..1, F T s := by
          have := congr_arg (fun L : H →L[ℝ] H ↦ L x) hsub_op
          rw [sub_apply, intervalIntegral.integral_of_le zero_le_one,
            ContinuousLinearMap.integral_apply
              ((hii.mono_set (uIcc_subset_uIcc left_mem_uIcc h1_mem)).1),
            ← intervalIntegral.integral_of_le zero_le_one] at this
          exact this
        rw [hsub_x, intervalIntegral.integral_of_le zero_le_one]
      have hP1_lim : Tendsto (fun T ↦ P_fin T 1 x) atTop (𝓝 (P_inf x)) := by
        have heq_ev : ∀ᶠ T in atTop, P_fin T 1 x = P_fin (T - 1) 0 x := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          have hshift := isDifferentialRiccati_shift_zero A S Q ⟨zero_le_one, hT⟩
            (hP_spec (by linarith)).1
          have heq_shift := (hP_spec (sub_nonneg.mpr hT)).2.2 _ hshift
          simpa using congr_arg (fun L : H →L[ℝ] H ↦ L x) (heq_shift ⟨le_rfl, sub_nonneg.mpr hT⟩)
        exact ((hP_lim x).comp (tendsto_id.atTop_add tendsto_const_nhds)).congr'
          (heq_ev.mono fun _ h ↦ h.symm)
      have hdiff_lim : Tendsto (fun T ↦ P_fin T 0 x - P_fin T 1 x) atTop (𝓝 0) := by
        simpa [sub_self] using (hP_lim x).sub hP1_lim
      exact hdiff_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
    rw [hRHS_eq] at hdct
    exact tendsto_nhds_unique hdct hLHS_zero
  refine ⟨P_inf, hP_inf_psd, hARE, ?_, fun x ↦ (hP_lim x).congr (fun T ↦ by
    dsimp [P_fin]; split_ifs <;> rfl)⟩
  intro T hT P_T hP_T x
  have heq := (hP_spec hT).2.2 P_T hP_T ⟨le_rfl, hT⟩
  rw [heq]
  exact hP_ge T hT x

end AlgebraicRiccati


end OptimalControl
end OptimizationDynamics
