/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.PassivitySmallGain
import OptimizationDynamics.Meta.Provenance

/-!
# Kalman–Yakubovich–Popov (KYP) lemma

Formalizes the continuous- and discrete-time Kalman–Yakubovich–Popov (KYP) lemma (`25.11`)
on arbitrary complete real Hilbert spaces `H, U, Y`, reusing `IsPassive` from
`OptimizationDynamics.Systems.PassivitySmallGain` and `dissipative_iff_lmi_quadratic` /
`discrete_dissipative_quadratic_lmi` from `OptimizationDynamics.Systems.Dissipativity`:

- `kyp_positive_real_lmi_iff_passive`: exact Hilbert-space Positive Real Lemma (PRL) equating
  quadratic-storage passivity to the KYP operator LMI, plus the exact `D = 0` Kalman–Yakubovich
  characterization `A† P + P A ≤ 0 ∧ P ∘ B = C†`.
- `kyp_bounded_real_lmi_iff`: exact Hilbert-space Bounded Real Lemma (BRL) equating quadratic-
  storage `L²`-gain `≤ γ` dissipativity to the BRL operator LMI.
- `kyp_implies_frequency_positive_real`: frequency-domain positive-realness (`Re ⟪u, G(i ω) u⟫ ≥ 0`
  and strict margin `ε ‖u‖²`) on real-pair complexifications `H × H`, `U × U`.
- `kyp_implies_frequency_bounded_real`: frequency-domain `H∞` bound `‖G(i ω) u‖ ≤ γ ‖u‖`
  (and strict `< γ ‖u‖` under strict BRL) from the BRL LMI.
- `kyp_discrete_positive_and_bounded_real_iff`: discrete-time KYP positive-real and bounded-real
  LMI equivalences.
- `kyp_unit_circle_bounded_real`: unit-circle frequency-domain bound `‖G(e^{i θ}) u‖ ≤ γ ‖u‖`
  from the discrete-time BRL LMI.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Continuous-time KYP positive-real lemma (`25.11`, `[rantzer1996]`).**
Let `sys : LTISystem H U U` and let `P : H →L[ℝ] H` be self-adjoint and PSD.
1. `V(x) = (1 / 2) * ⟪x, P x⟫_ℝ` certifies passivity (`IsPassive sys V`) if and only if the KYP
   operator inequality `⟪x, (A† P + P A) x⟫ + 2 ⟪u, (B† P - C) x⟫ - 2 ⟪u, D u⟫ ≤ 0` holds for all
   `(x, u) ∈ H × U`.
2. When `sys.D = 0`, this KYP inequality holds if and only if
   `(∀ x, ⟪x, (A† P + P A) x⟫ ≤ 0) ∧ P.comp sys.B = sys.C.adjoint`.
This differs from `[rantzer1996]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite rantzer1996 "Theorem 1 (Positive-real KYP lemma)" (relation := adapted)]
theorem kyp_positive_real_lmi_iff_passive (sys : LTISystem H U U)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) (hP_psd : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ) :
    (IsPassive sys (fun x ↦ (1 / 2 : ℝ) * ⟪x, P x⟫_ℝ) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ +
          2 * ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ - 2 * ⟪u, sys.D u⟫_ℝ ≤ 0) ∧
    (sys.D = 0 →
      (IsPassive sys (fun x ↦ (1 / 2 : ℝ) * ⟪x, P x⟫_ℝ) ↔
        (∀ x : H, ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ ≤ 0) ∧
          P.comp sys.B = sys.C.adjoint)) := by
  have hprl : IsPassive sys (fun x ↦ (1 / 2 : ℝ) * ⟪x, P x⟫_ℝ) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ +
          2 * ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ - 2 * ⟪u, sys.D u⟫_ℝ ≤ 0 := by
    have hscale : IsPassive sys (fun x ↦ (1 / 2 : ℝ) * ⟪x, P x⟫_ℝ) ↔
        IsLTIDissipative sys (fun u y ↦ 2 * ⟪u, y⟫_ℝ) (fun x ↦ ⟪x, P x⟫_ℝ) := by
      constructor
      · rintro ⟨hnn, h0, hint⟩
        refine ⟨hP_psd, by simp, fun x₀ u hu T hT ↦ ?_⟩
        have hd := hint x₀ u hu T hT
        rw [intervalIntegral.integral_const_mul]
        linarith
      · rintro ⟨_, _, hint⟩
        refine ⟨fun x ↦ by linarith [hP_psd x], by simp, fun x₀ u hu T hT ↦ ?_⟩
        have hd := hint x₀ u hu T hT
        rw [intervalIntegral.integral_const_mul] at hd
        linarith
    have hq := dissipative_iff_lmi_quadratic sys hP_sa hP_psd 0 (ContinuousLinearMap.id ℝ U) 0
    have hsupply : (fun u y : U ↦
        ⟪u, (0 : U →L[ℝ] U) u⟫_ℝ + 2 * ⟪u, ContinuousLinearMap.id ℝ U y⟫_ℝ +
          ⟪y, (0 : U →L[ℝ] U) y⟫_ℝ) = fun u y ↦ 2 * ⟪u, y⟫_ℝ := by
      funext u y
      simp only [zero_apply, inner_zero_right, zero_add, add_zero, ContinuousLinearMap.id_apply]
    dsimp only at hq
    rw [hsupply] at hq
    rw [hscale, hq]
    refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
    have h1 : ⟪P x, sys.B u⟫_ℝ = ⟪u, sys.B.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, h1,
      zero_apply, inner_zero_right, zero_add, add_zero,
      ContinuousLinearMap.id_apply, inner_add_right]
    constructor <;> intro h <;> linarith
  refine ⟨hprl, fun hD ↦ ?_⟩
  rw [hprl]
  constructor
  · intro hkyp
    refine ⟨fun x ↦ ?_, ?_⟩
    · have := hkyp x 0
      simpa [hD] using this
    · apply ContinuousLinearMap.ext; intro u
      have hzero (x : H) : ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ = 0 := by
        by_contra hne
        let a := ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ
        let b := ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ
        have hlin (t : ℝ) : a + 2 * t * b ≤ 0 := by
          have := hkyp x (t • u)
          rw [hD, zero_apply, inner_zero_right, mul_zero, sub_zero, real_inner_smul_left] at this
          linarith
        have h1 := hlin ((1 - a) / (2 * b))
        have hb : b ≠ 0 := hne
        have heq : 2 * ((1 - a) / (2 * b)) * b = 1 - a := by
          field_simp [hb]
        linarith
      have hinner (x : H) : ⟪x, P (sys.B u)⟫_ℝ = ⟪x, sys.C.adjoint u⟫_ℝ := by
        have h0 := hzero x
        simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right] at h0
        have h1 : ⟪u, sys.B.adjoint (P x)⟫_ℝ = ⟪x, P (sys.B u)⟫_ℝ := by
          rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
          have := ContinuousLinearMap.adjoint_inner_right P x (sys.B u)
          rw [show P.adjoint = P from hP_sa] at this
          exact this.symm
        have h2 : ⟪u, sys.C x⟫_ℝ = ⟪x, sys.C.adjoint u⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        linarith
      have heq_zero : ⟪P (sys.B u) - sys.C.adjoint u, P (sys.B u) - sys.C.adjoint u⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hinner (P (sys.B u)), hinner (sys.C.adjoint u)]
        ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp heq_zero)
  · rintro ⟨hA, hPB⟩ x u
    have hbal : (sys.B.adjoint.comp P - sys.C) x = 0 := by
      have hinner (v : U) : ⟪v, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ = 0 := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
        have h1 : ⟪v, sys.B.adjoint (P x)⟫_ℝ = ⟪x, P (sys.B v)⟫_ℝ := by
          rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
          have := ContinuousLinearMap.adjoint_inner_right P x (sys.B v)
          rw [show P.adjoint = P from hP_sa] at this
          exact this.symm
        have hPBv : P (sys.B v) = sys.C.adjoint v :=
          congrArg (fun T : U →L[ℝ] H ↦ T v) hPB
        have h2 : ⟪v, sys.C x⟫_ℝ = ⟪x, sys.C.adjoint v⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        rw [h1, hPBv, h2, sub_self]
      exact inner_self_eq_zero.mp (hinner _)
    rw [hD, hbal]
    simpa using hA x

/-- **Continuous-time KYP bounded-real lemma (`25.11`, `[zhou1996]`).**
Let `sys : LTISystem H U Y`, `γ ≥ 0`, and let `P : H →L[ℝ] H` be self-adjoint and PSD.
Then `V(x) = ⟪x, P x⟫_ℝ` certifies `L²`-gain `≤ γ` dissipativity
(`IsLTIDissipative sys (fun u y ↦ γ² ‖u‖² - ‖y‖²) V`) if and only if the exact bounded-real
KYP operator inequality holds for all `(x, u) ∈ H × U`:
`⟪x, (A† P + P A + C† C) x⟫ + 2 ⟪u, (B† P + D† C) x⟫ + ⟪u, (D† D - γ² 1) u⟫ ≤ 0`.
This differs from `[zhou1996]` by working on arbitrary complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite zhou1996 "Corollary 13.13 (Bounded-real lemma)" (relation := adapted)]
theorem kyp_bounded_real_lmi_iff (sys : LTISystem H U Y) {γ : ℝ}
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) (hP_psd : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ) :
    IsLTIDissipative sys (fun u y ↦ γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2) (fun x ↦ ⟪x, P x⟫_ℝ) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A + sys.C.adjoint.comp sys.C) x⟫_ℝ +
          2 * ⟪u, (sys.B.adjoint.comp P + sys.D.adjoint.comp sys.C) x⟫_ℝ +
          ⟪u, (sys.D.adjoint.comp sys.D - γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ ≤ 0 := by
  have hq := dissipative_iff_lmi_quadratic sys hP_sa hP_psd
    (-ContinuousLinearMap.id ℝ Y) 0 (γ ^ 2 • ContinuousLinearMap.id ℝ U)
  have hsupply : (fun (u : U) (y : Y) ↦
      ⟪u, (γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ +
        2 * ⟪u, (0 : Y →L[ℝ] U) y⟫_ℝ + ⟪y, (-ContinuousLinearMap.id ℝ Y) y⟫_ℝ) =
      fun u y ↦ γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2 := by
    funext u y
    simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply, neg_apply,
      inner_zero_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  dsimp only at hq
  rw [hsupply] at hq
  rw [hq]
  refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
  have h1 : ⟪P x, sys.B u⟫_ℝ = ⟪u, sys.B.adjoint (P x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have h2 : ⟪sys.C x, sys.D u⟫_ℝ = ⟪u, sys.D.adjoint (sys.C x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have h3 : ‖sys.C x‖ ^ 2 = ⟪x, sys.C.adjoint (sys.C x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h4 : ‖sys.D u‖ ^ 2 = ⟪u, sys.D.adjoint (sys.D u)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h5 : ‖sys.C x + sys.D u‖ ^ 2 = ‖sys.C x‖ ^ 2 + 2 * ⟪sys.C x, sys.D u⟫_ℝ + ‖sys.D u‖ ^ 2 :=
    norm_add_sq_real _ _
  have h6 : γ ^ 2 * ‖u‖ ^ 2 = ⟪u, (γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    inner_sub_right, zero_apply, neg_apply, inner_zero_right, inner_neg_right,
    ContinuousLinearMap.id_apply, smul_apply, real_inner_smul_right]
  rw [h1, ← inner_add_right (sys.C x + sys.D u) (sys.C x) (sys.D u),
    real_inner_self_eq_norm_sq (sys.C x + sys.D u), h5, h3, h2, h4, real_inner_self_eq_norm_sq u]
  constructor <;> intro h <;> linarith

/-- **Frequency-domain positive realness from the KYP inequality (`25.11`, `[rantzer1996]`).**
Representing complex state-input vectors `(x_r + i x_i, u_r + i u_i)` as real pairs on
`H × H` and `U × U`, the resolvent equation `(i ω I - A) (x_r + i x_i) = B (u_r + i u_i)` reads
`A x_r + B u_r = -ω x_i` and `A x_i + B u_i = ω x_r`, with output `y_r = C x_r + D u_r` and
`y_i = C x_i + D u_i`. For any self-adjoint `P`, the skew-symmetric frequency term cancels
identically (`⟪x_r, P (-ω x_i)⟫ + ⟪x_i, P (ω x_r)⟫ = 0`), so the KYP inequality implies
`Re ⟪u, G(i ω) u⟫ = ⟪u_r, y_r⟫ + ⟪u_i, y_i⟫ ≥ 0` (and `≥ ε (‖u_r‖² + ‖u_i‖²)` under strict KYP).
This differs from `[rantzer1996]` by working on arbitrary complete real Hilbert spaces. -/
@[main_result, cite rantzer1996 "Theorem 1 (KYP implies frequency-domain positive realness)"
    (relation := adapted)]
theorem kyp_implies_frequency_positive_real (sys : LTISystem H U U)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) {ε : ℝ}
    (hkyp : ∀ (x : H) (u : U),
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ +
        2 * ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ - 2 * ⟪u, sys.D u⟫_ℝ ≤ -2 * ε * ‖u‖ ^ 2)
    (ω : ℝ) (xr xi : H) (ur ui : U)
    (hres_r : sys.A xr + sys.B ur = -ω • xi)
    (hres_i : sys.A xi + sys.B ui = ω • xr) :
    ε * (‖ur‖ ^ 2 + ‖ui‖ ^ 2) ≤
      ⟪ur, sys.C xr + sys.D ur⟫_ℝ + ⟪ui, sys.C xi + sys.D ui⟫_ℝ := by
  have hident (x : H) (u : U) :
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ +
        2 * ⟪u, (sys.B.adjoint.comp P - sys.C) x⟫_ℝ - 2 * ⟪u, sys.D u⟫_ℝ =
      2 * ⟪P x, sys.A x + sys.B u⟫_ℝ - 2 * ⟪u, sys.C x + sys.D u⟫_ℝ := by
    have h1 : ⟪P x, sys.A x⟫_ℝ = ⟪x, sys.A.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪P x, sys.A x⟫_ℝ = ⟪x, P (sys.A x)⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P x (sys.A x)
      rw [show P.adjoint = P from hP_sa] at this
      exact this.symm
    have h3 : ⟪P x, sys.B u⟫_ℝ = ⟪u, sys.B.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_sub_right]
    linarith
  have hr := hkyp xr ur
  have hi := hkyp xi ui
  rw [hident xr ur, hres_r] at hr
  rw [hident xi ui, hres_i] at hi
  have hsym : ⟪P xr, xi⟫_ℝ = ⟪P xi, xr⟫_ℝ := by
    have := ContinuousLinearMap.adjoint_inner_right P xr xi
    rw [show P.adjoint = P from hP_sa] at this
    rw [← this, real_inner_comm]
  have hcancel : ⟪P xr, -ω • xi⟫_ℝ + ⟪P xi, ω • xr⟫_ℝ = 0 := by
    rw [neg_smul, inner_neg_right, real_inner_smul_right, real_inner_smul_right, hsym]
    ring
  linarith

/-- **Frequency-domain bounded realness from the BRL inequality (`25.11`, `[zhou1996]`).**
Representing `(i ω I - A) (x_r + i x_i) = B (u_r + i u_i)` as real pairs on `H × H` and `U × U`,
the continuous-time bounded-real KYP inequality with margin `ε ≥ 0` implies the exact `H∞`
frequency-domain bound `‖y_r‖² + ‖y_i‖² ≤ (γ² - ε) (‖u_r‖² + ‖u_i‖²)` for every `ω : ℝ`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite zhou1996 "Corollary 13.13 (Frequency-domain bounded realness)"
    (relation := adapted)]
theorem kyp_implies_frequency_bounded_real (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) {γ ε : ℝ}
    (hbrl : ∀ (x : H) (u : U),
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A + sys.C.adjoint.comp sys.C) x⟫_ℝ +
        2 * ⟪u, (sys.B.adjoint.comp P + sys.D.adjoint.comp sys.C) x⟫_ℝ +
        ⟪u, (sys.D.adjoint.comp sys.D - γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ ≤
          -ε * ‖u‖ ^ 2)
    (ω : ℝ) (xr xi : H) (ur ui : U)
    (hres_r : sys.A xr + sys.B ur = -ω • xi)
    (hres_i : sys.A xi + sys.B ui = ω • xr) :
    ‖sys.C xr + sys.D ur‖ ^ 2 + ‖sys.C xi + sys.D ui‖ ^ 2 ≤
      (γ ^ 2 - ε) * (‖ur‖ ^ 2 + ‖ui‖ ^ 2) := by
  have hident (x : H) (u : U) :
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A + sys.C.adjoint.comp sys.C) x⟫_ℝ +
        2 * ⟪u, (sys.B.adjoint.comp P + sys.D.adjoint.comp sys.C) x⟫_ℝ +
        ⟪u, (sys.D.adjoint.comp sys.D - γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ =
      2 * ⟪P x, sys.A x + sys.B u⟫_ℝ + ‖sys.C x + sys.D u‖ ^ 2 - γ ^ 2 * ‖u‖ ^ 2 := by
    have h1 : ⟪P x, sys.A x⟫_ℝ = ⟪x, sys.A.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪P x, sys.A x⟫_ℝ = ⟪x, P (sys.A x)⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P x (sys.A x)
      rw [show P.adjoint = P from hP_sa] at this
      exact this.symm
    have h3 : ⟪P x, sys.B u⟫_ℝ = ⟪u, sys.B.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h4 : ⟪sys.C x, sys.D u⟫_ℝ = ⟪u, sys.D.adjoint (sys.C x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h5 : ‖sys.C x‖ ^ 2 = ⟪x, sys.C.adjoint (sys.C x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h6 : ‖sys.D u‖ ^ 2 = ⟪u, sys.D.adjoint (sys.D u)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h7 : ‖sys.C x + sys.D u‖ ^ 2 = ‖sys.C x‖ ^ 2 + 2 * ⟪sys.C x, sys.D u⟫_ℝ + ‖sys.D u‖ ^ 2 :=
      norm_add_sq_real _ _
    have h8 : γ ^ 2 * ‖u‖ ^ 2 = ⟪u, (γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ := by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_sub_right]
    rw [h7, h5, h4, h6, h8]
    linarith
  have hr := hbrl xr ur
  have hi := hbrl xi ui
  rw [hident xr ur, hres_r] at hr
  rw [hident xi ui, hres_i] at hi
  have hsym : ⟪P xr, xi⟫_ℝ = ⟪P xi, xr⟫_ℝ := by
    have := ContinuousLinearMap.adjoint_inner_right P xr xi
    rw [show P.adjoint = P from hP_sa] at this
    rw [← this, real_inner_comm]
  have hcancel : ⟪P xr, -ω • xi⟫_ℝ + ⟪P xi, ω • xr⟫_ℝ = 0 := by
    rw [neg_smul, inner_neg_right, real_inner_smul_right, real_inner_smul_right, hsym]
    ring
  linarith

/-- **Discrete-time KYP positive-real and bounded-real lemma (`25.11`, `[rantzer1996]`).**
On arbitrary complete real Hilbert spaces `H, U, Y`, for any self-adjoint `P : H →L[ℝ] H`:
1. The one-step discrete passivity inequality holds iff the discrete positive-real KYP LMI
   `⟪x, (A† P A - P) x⟫ + 2 ⟪u, (B† P A - C) x⟫ + ⟪u, (B† P B - D - D†) u⟫ ≤ 0` holds.
2. The one-step discrete `ℓ²`-gain `≤ γ` inequality holds iff the discrete bounded-real KYP LMI
   holds for all `(x, u) ∈ H × U`.
This differs from `[rantzer1996]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite rantzer1996 "Theorem 2 (Discrete-time KYP lemma)" (relation := adapted)]
theorem kyp_discrete_positive_and_bounded_real_iff (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) :
    (∀ (sys₀ : LTISystem H U U),
      (∀ (x : H) (u : U),
        ⟪sys₀.A x + sys₀.B u, P (sys₀.A x + sys₀.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤
          2 * ⟪u, sys₀.C x + sys₀.D u⟫_ℝ) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys₀.A.adjoint.comp (P.comp sys₀.A) - P) x⟫_ℝ +
          2 * ⟪u, (sys₀.B.adjoint.comp (P.comp sys₀.A) - sys₀.C) x⟫_ℝ +
          ⟪u, (sys₀.B.adjoint.comp (P.comp sys₀.B) - (sys₀.D + sys₀.D.adjoint)) u⟫_ℝ ≤ 0) ∧
    (∀ γ : ℝ,
      (∀ (x : H) (u : U),
        ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤
          γ ^ 2 * ‖u‖ ^ 2 - ‖sys.C x + sys.D u‖ ^ 2) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys.A.adjoint.comp (P.comp sys.A) - P + sys.C.adjoint.comp sys.C) x⟫_ℝ +
          2 * ⟪u, (sys.B.adjoint.comp (P.comp sys.A) + sys.D.adjoint.comp sys.C) x⟫_ℝ +
          ⟪u, (sys.B.adjoint.comp (P.comp sys.B) + sys.D.adjoint.comp sys.D -
            γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ ≤ 0) := by
  constructor
  · intro sys₀
    have hd := (discrete_dissipative_quadratic_lmi sys₀ hP_sa 0 (ContinuousLinearMap.id ℝ U) 0)
    have hsupply : (fun u y : U ↦
        ⟪u, (0 : U →L[ℝ] U) u⟫_ℝ + 2 * ⟪u, ContinuousLinearMap.id ℝ U y⟫_ℝ +
          ⟪y, (0 : U →L[ℝ] U) y⟫_ℝ) = fun u y ↦ 2 * ⟪u, y⟫_ℝ := by
      funext u y; simp
    have hiff : (∀ (x : H) (u : U),
          ⟪sys₀.A x + sys₀.B u, P (sys₀.A x + sys₀.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤
            2 * ⟪u, sys₀.C x + sys₀.D u⟫_ℝ) ↔
        ∀ (x : H) (u : U),
          ⟪x, (sys₀.A.adjoint.comp (P.comp sys₀.A) - P) x⟫_ℝ +
            2 * ⟪P (sys₀.A x), sys₀.B u⟫_ℝ + ⟪sys₀.B u, P (sys₀.B u)⟫_ℝ ≤
            2 * ⟪u, sys₀.C x + sys₀.D u⟫_ℝ := by
      dsimp only at hd
      simp_rw [congrFun₂ hsupply] at hd
      exact ⟨fun h ↦ (hd.mp h).1, fun h ↦ hd.mpr ⟨h, fun hs x₀ u N ↦ by
        induction N with
        | zero => simp [LTISystem.discreteState]
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have := hs (sys₀.discreteState x₀ u N) (u N)
          change ⟪sys₀.discreteState x₀ u (N + 1), P (sys₀.discreteState x₀ u (N + 1))⟫_ℝ -
            ⟪sys₀.discreteState x₀ u N, P (sys₀.discreteState x₀ u N)⟫_ℝ ≤ _ at this
          dsimp only [LTISystem.discreteOutput] at ih ⊢
          linarith⟩⟩
    rw [hiff]
    refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
    have h1 : ⟪P (sys₀.A x), sys₀.B u⟫_ℝ = ⟪u, sys₀.B.adjoint (P (sys₀.A x))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪sys₀.B u, P (sys₀.B u)⟫_ℝ = ⟪u, sys₀.B.adjoint (P (sys₀.B u))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    have h3 : ⟪u, sys₀.D.adjoint u⟫_ℝ = ⟪u, sys₀.D u⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_sub_right]
    rw [h1, h2, h3]
    constructor <;> intro h <;> linarith
  · intro γ
    have hd := (discrete_dissipative_quadratic_lmi sys hP_sa
      (-ContinuousLinearMap.id ℝ Y) 0 (γ ^ 2 • ContinuousLinearMap.id ℝ U))
    have hsupply : (fun (u : U) (y : Y) ↦
        ⟪u, (γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ +
          2 * ⟪u, (0 : Y →L[ℝ] U) y⟫_ℝ + ⟪y, (-ContinuousLinearMap.id ℝ Y) y⟫_ℝ) =
        fun u y ↦ γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2 := by
      funext u y
      simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply, neg_apply,
        inner_zero_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hiff : (∀ (x : H) (u : U),
          ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤
            γ ^ 2 * ‖u‖ ^ 2 - ‖sys.C x + sys.D u‖ ^ 2) ↔
        ∀ (x : H) (u : U),
          ⟪x, (sys.A.adjoint.comp (P.comp sys.A) - P) x⟫_ℝ +
            2 * ⟪P (sys.A x), sys.B u⟫_ℝ + ⟪sys.B u, P (sys.B u)⟫_ℝ ≤
            γ ^ 2 * ‖u‖ ^ 2 - ‖sys.C x + sys.D u‖ ^ 2 := by
      dsimp only at hd
      simp_rw [congrFun₂ hsupply] at hd
      exact ⟨fun h ↦ (hd.mp h).1, fun h ↦ by
        refine hd.mpr ⟨h, fun hs x₀ u N ↦ ?_⟩
        induction N with
        | zero => simp [LTISystem.discreteState]
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have := hs (sys.discreteState x₀ u N) (u N)
          change ⟪sys.discreteState x₀ u (N + 1), P (sys.discreteState x₀ u (N + 1))⟫_ℝ -
            ⟪sys.discreteState x₀ u N, P (sys.discreteState x₀ u N)⟫_ℝ ≤ _ at this
          dsimp only [LTISystem.discreteOutput] at ih ⊢
          linarith⟩
    rw [hiff]
    refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
    have h1 : ⟪P (sys.A x), sys.B u⟫_ℝ = ⟪u, sys.B.adjoint (P (sys.A x))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪sys.B u, P (sys.B u)⟫_ℝ = ⟪u, sys.B.adjoint (P (sys.B u))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    have h3 : ‖sys.C x‖ ^ 2 = ⟪x, sys.C.adjoint (sys.C x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h4 : ‖sys.D u‖ ^ 2 = ⟪u, sys.D.adjoint (sys.D u)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h5 : ⟪sys.C x, sys.D u⟫_ℝ = ⟪u, sys.D.adjoint (sys.C x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h6 : ‖sys.C x + sys.D u‖ ^ 2 = ‖sys.C x‖ ^ 2 + 2 * ⟪sys.C x, sys.D u⟫_ℝ + ‖sys.D u‖ ^ 2 :=
      norm_add_sq_real _ _
    have h7 : γ ^ 2 * ‖u‖ ^ 2 = ⟪u, (γ ^ 2 • ContinuousLinearMap.id ℝ U) u⟫_ℝ := by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_sub_right]
    rw [h1, h2, h6, h3, h5, h4, h7]
    constructor <;> intro h <;> linarith

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Unit-circle `H∞` bound from the discrete-time bounded-real KYP lemma (`25.11`,
`[zhou1996]`).**
Representing `(e^{i θ} I - A) (x_r + i x_i) = B (u_r + i u_i)` on real pairs `H × H`, `U × U`
as `A x_r + B u_r = cos θ • x_r - sin θ • x_i` and `A x_i + B u_i = sin θ • x_r + cos θ • x_i`,
the state quadratic energy satisfies `‖x'‖_P² = ‖x_r‖_P² + ‖x_i‖_P²` identically, so the
discrete-time bounded-real inequality implies `‖y_r‖² + ‖y_i‖² ≤ γ² (‖u_r‖² + ‖u_i‖²)`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite zhou1996 "Chapter 21, Discrete-time unit-circle bounded realness"
    (relation := adapted)]
theorem kyp_unit_circle_bounded_real (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) {γ : ℝ}
    (hbrl : ∀ (x : H) (u : U),
      ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤
        γ ^ 2 * ‖u‖ ^ 2 - ‖sys.C x + sys.D u‖ ^ 2)
    (θ : ℝ) (xr xi : H) (ur ui : U)
    (hres_r : sys.A xr + sys.B ur = Real.cos θ • xr - Real.sin θ • xi)
    (hres_i : sys.A xi + sys.B ui = Real.sin θ • xr + Real.cos θ • xi) :
    ‖sys.C xr + sys.D ur‖ ^ 2 + ‖sys.C xi + sys.D ui‖ ^ 2 ≤
      γ ^ 2 * (‖ur‖ ^ 2 + ‖ui‖ ^ 2) := by
  have hr := hbrl xr ur
  have hi := hbrl xi ui
  rw [hres_r] at hr
  rw [hres_i] at hi
  have hsym : ⟪xr, P xi⟫_ℝ = ⟪xi, P xr⟫_ℝ := by
    have := ContinuousLinearMap.adjoint_inner_right P xr xi
    rw [show P.adjoint = P from hP_sa] at this
    exact this.trans (real_inner_comm _ _)
  have henergy :
      ⟪Real.cos θ • xr - Real.sin θ • xi, P (Real.cos θ • xr - Real.sin θ • xi)⟫_ℝ +
        ⟪Real.sin θ • xr + Real.cos θ • xi, P (Real.sin θ • xr + Real.cos θ • xi)⟫_ℝ =
      ⟪xr, P xr⟫_ℝ + ⟪xi, P xi⟫_ℝ := by
    simp only [map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
      inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, hsym]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have h1 : Real.cos θ * (Real.cos θ * ⟪xr, P xr⟫_ℝ) +
        Real.sin θ * (Real.sin θ * ⟪xr, P xr⟫_ℝ) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ⟪xr, P xr⟫_ℝ := by ring
    have h2 : Real.sin θ * (Real.sin θ * ⟪xi, P xi⟫_ℝ) +
        Real.cos θ * (Real.cos θ * ⟪xi, P xi⟫_ℝ) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ⟪xi, P xi⟫_ℝ := by ring
    rw [htrig, one_mul] at h1 h2
    linarith
  linarith

end OptimizationDynamics.Systems
