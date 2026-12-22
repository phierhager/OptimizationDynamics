/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Horizon LQR and Differential Riccati Equations on Hilbert Spaces

This module formalizes finite-horizon Linear-Quadratic Regulator (LQR) control and the
operator-valued Differential Riccati Equation (DRE) on arbitrary complete real Hilbert spaces `H`
and `U`:

- **Operator-theoretic building blocks**:
  - `coercive_selfAdjoint_inv`: Lax–Milgram two-sided bounded inverse `R_inv : U →L[ℝ] U` for a
    coercive self-adjoint control-weight operator `R : U →L[ℝ] U` on an arbitrary complete real
    Hilbert space `U`.
  - `opNorm_le_of_isPSD_quad_le` and `opNorm_le_of_isPSD_le`: elementary polarization-based operator
    norm bounds for positive semidefinite self-adjoint operators on arbitrary real Hilbert spaces.
  - `clampOp`: radial retraction onto the operator ball of radius `M` (`2`-Lipschitz, adjoint-
    commuting), enabling global backward ODE existence for the Riccati equation via
    `ODE.IsCaratheodoryLipschitzOn.backwardSol`.
- **13.23–13.24 Differential Riccati Equation and Finite-Horizon Optimal LQR Feedback**:
  - `existsUnique_differentialRiccati`: global existence and uniqueness on `[0, T]` of the positive
    semidefinite self-adjoint operator solution `P : ℝ → H →L[ℝ] H` to
    `-P'(t) = A† P(t) + P(t) A + Q - P(t) B R⁻¹ B† P(t)`, `P(T) = Q_f`, proved via radial clamping
    and an `sInf` continuity-bootstrap inside the zero-control Lyapunov cost bound.
  - `lqr_finiteHorizon_optimal_control`: closed-loop feedback trajectory `x*`, continuous optimal
    feedback `u*(t) = -R⁻¹ B† P(t) x*(t)`, optimal value `⟪x₀, P(t₀) x₀⟫_ℝ`, global optimality
    over all measurable `L²([t₀, T], U)` controls, and a.e. uniqueness of `u*`.
-/

@[expose] public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace OptimizationDynamics
namespace OptimalControl

/-! ### Operator Positivity, Coercivity Inversion, and Radial Clamping -/

section HilbertOperators

variable {H U : Type*}

/-- Positive semidefiniteness of a bounded linear operator on a real Hilbert space:
self-adjointness together with nonnegativity of the quadratic form `x ↦ ⟪x, P x⟫_ℝ`. -/
def IsPSD [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) : Prop :=
  IsSelfAdjoint P ∧ ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ

/-- Uniform coercivity of a bounded linear operator `R : U →L[ℝ] U` on a real Hilbert space:
`∃ μ > 0, ∀ u, μ * ‖u‖ ^ 2 ≤ ⟪u, R u⟫_ℝ`. -/
def IsCoerciveOp [NormedAddCommGroup U] [InnerProductSpace ℝ U] (R : U →L[ℝ] U) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ u : U, μ * ‖u‖ ^ 2 ≤ ⟪u, R u⟫_ℝ

lemma isPSD_zero [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsPSD (0 : H →L[ℝ] H) :=
  ⟨IsSelfAdjoint.zero _, fun _ ↦ by simp⟩

lemma IsPSD.add [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P Q : H →L[ℝ] H} (hP : IsPSD P) (hQ : IsPSD Q) : IsPSD (P + Q) :=
  ⟨hP.1.add hQ.1, fun x ↦ by
    simp only [add_apply, inner_add_right]
    exact add_nonneg (hP.2 x) (hQ.2 x)⟩

lemma IsPSD.smul_nonneg [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {c : ℝ} (hc : 0 ≤ c) {P : H →L[ℝ] H} (hP : IsPSD P) : IsPSD (c • P) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change (c • P).adjoint = c • P
    rw [map_smul, hP.1.adjoint_eq]
  · simp only [smul_apply, inner_smul_right]
    exact mul_nonneg hc (hP.2 x)

lemma IsPSD.conj [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (T : H →L[ℝ] U) {Q : U →L[ℝ] U} (hQ : IsPSD Q) :
    IsPSD (T.adjoint.comp (Q.comp T)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change (T.adjoint.comp (Q.comp T)).adjoint = T.adjoint.comp (Q.comp T)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hQ.1.adjoint_eq, ContinuousLinearMap.comp_assoc]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hQ.2 (T x)

/-- Lax–Milgram two-sided bounded inverse for a coercive self-adjoint operator on an arbitrary
complete real Hilbert space `U`. -/
theorem coercive_selfAdjoint_inv [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {R : U →L[ℝ] U} (hsa : IsSelfAdjoint R) (hcoer : IsCoerciveOp R) :
    ∃ R_inv : U →L[ℝ] U, R.comp R_inv = 1 ∧ R_inv.comp R = 1 ∧
      IsSelfAdjoint R_inv ∧ IsCoerciveOp R_inv := by
  obtain ⟨μ, hμ, hR_coer⟩ := hcoer
  let B_map : U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪R u, v⟫_ℝ
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun c v ↦ by simp [inner_smul_right] }
      map_add' := fun _ _ ↦ by
        ext v; simp [inner_add_left]
      map_smul' := fun c u ↦ by
        ext v; simp [inner_smul_left] }
  let B_R : U →L[ℝ] U →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ B_map ‖R‖ fun u v ↦ by
      change |⟪R u, v⟫_ℝ| ≤ ‖R‖ * ‖u‖ * ‖v‖
      exact (abs_real_inner_le_norm (R u) v).trans
        (mul_le_mul_of_nonneg_right (R.le_opNorm u) (norm_nonneg v))
  have hB_coer : IsCoercive B_R := by
    refine ⟨μ, hμ, fun u ↦ ?_⟩
    change μ * ‖u‖ * ‖u‖ ≤ ⟪R u, u⟫_ℝ
    rw [real_inner_comm, mul_assoc, ← sq]
    exact hR_coer u
  let e : U ≃L[ℝ] U := hB_coer.continuousLinearEquivOfBilin
  have he_eq : ∀ u : U, e u = R u := fun u ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    exact hB_coer.continuousLinearEquivOfBilin_apply u v
  let R_inv : U →L[ℝ] U := e.symm.toContinuousLinearMap
  have hcomp1 : R.comp R_inv = 1 := by
    ext u
    change R (R_inv u) = u
    rw [← he_eq]
    exact e.apply_symm_apply u
  have hcomp2 : R_inv.comp R = 1 := by
    ext u
    change R_inv (R u) = u
    rw [← he_eq]
    exact e.symm_apply_apply u
  have hsa_inv : IsSelfAdjoint R_inv := by
    change R_inv.adjoint = R_inv
    ext x
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hx : x = R (R_inv x) := by
      have := congrArg (fun L : U →L[ℝ] U ↦ L x) hcomp1
      simpa using this.symm
    have hy : y = R (R_inv y) := by
      have := congrArg (fun L : U →L[ℝ] U ↦ L y) hcomp1
      simpa using this.symm
    calc ⟪R_inv y, x⟫_ℝ
        = ⟪R_inv y, R (R_inv x)⟫_ℝ := by nth_rw 1 [hx]
      _ = ⟪R.adjoint (R_inv y), R_inv x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left R _ _).symm
      _ = ⟪R (R_inv y), R_inv x⟫_ℝ := by rw [hsa.adjoint_eq]
      _ = ⟪y, R_inv x⟫_ℝ := by rw [← hy]
  have hinv_coer : IsCoerciveOp R_inv := by
    refine ⟨μ / (‖R‖ + 1) ^ 2, div_pos hμ (by positivity), fun u ↦ ?_⟩
    have hu_eq : R (R_inv u) = u := congrArg (fun L : U →L[ℝ] U ↦ L u) hcomp1
    have hnorm_u : ‖u‖ ≤ (‖R‖ + 1) * ‖R_inv u‖ := by
      calc ‖u‖ = ‖R (R_inv u)‖ := by rw [hu_eq]
        _ ≤ ‖R‖ * ‖R_inv u‖ := R.le_opNorm _
        _ ≤ (‖R‖ + 1) * ‖R_inv u‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hsq_u : ‖u‖ ^ 2 ≤ (‖R‖ + 1) ^ 2 * ‖R_inv u‖ ^ 2 := by
      calc ‖u‖ ^ 2 ≤ ((‖R‖ + 1) * ‖R_inv u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
        _ = (‖R‖ + 1) ^ 2 * ‖R_inv u‖ ^ 2 := by ring
    have hinner_eq : ⟪u, R_inv u⟫_ℝ = ⟪R_inv u, R (R_inv u)⟫_ℝ := by
      rw [real_inner_comm, hu_eq]
    rw [hinner_eq]
    calc (μ / (‖R‖ + 1) ^ 2) * ‖u‖ ^ 2
        ≤ (μ / (‖R‖ + 1) ^ 2) * ((‖R‖ + 1) ^ 2 * ‖R_inv u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_u (by positivity)
      _ = μ * ‖R_inv u‖ ^ 2 := by field_simp
      _ ≤ ⟪R_inv u, R (R_inv u)⟫_ℝ := hR_coer (R_inv u)
  exact ⟨R_inv, hcomp1, hcomp2, hsa_inv, hinv_coer⟩

/-- Elementary Rayleigh-quotient operator norm bound on arbitrary real Hilbert spaces:
if `P : H →L[ℝ] H` is self-adjoint, positive semidefinite, and `⟪x, P x⟫_ℝ ≤ M * ‖x‖ ^ 2` for
all `x : H` (`0 ≤ M`), then `‖P‖ ≤ M`. -/
theorem opNorm_le_of_isPSD_quad_le [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsPSD P) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x : H, ⟪x, P x⟫_ℝ ≤ M * ‖x‖ ^ 2) : ‖P‖ ≤ M := by
  have hunit : ∀ x y : H, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪P x, y⟫_ℝ ≤ M := by
    intro x y hx hy
    have hpol : 4 * ⟪P x, y⟫_ℝ = ⟪x + y, P (x + y)⟫_ℝ - ⟪x - y, P (x - y)⟫_ℝ := by
      have hsym : ⟪y, P x⟫_ℝ = ⟪x, P y⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left P y x, hP.1.adjoint_eq, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]
      rw [real_inner_comm y (P x), hsym]
      ring
    have hnorm_sum : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans (by linarith)
    have hsq_sum : ‖x + y‖ ^ 2 ≤ 4 := by
      calc ‖x + y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
        _ = 4 := by norm_num
    have hup : ⟪x + y, P (x + y)⟫_ℝ ≤ 4 * M :=
      (hle (x + y)).trans ((mul_le_mul_of_nonneg_left hsq_sum hM).trans_eq (mul_comm _ _))
    have hlo : 0 ≤ ⟪x - y, P (x - y)⟫_ℝ := hP.2 (x - y)
    linarith
  refine ContinuousLinearMap.opNorm_le_bound P hM fun z ↦ ?_
  by_cases hPz : P z = 0
  · rw [hPz, norm_zero]
    exact mul_nonneg hM (norm_nonneg z)
  · have hz_ne : z ≠ 0 := by
      intro hz0
      apply hPz
      rw [hz0, map_zero]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz
    let xn : H := ‖z‖⁻¹ • z
    let yn : H := ‖P z‖⁻¹ • (P z)
    have hxn : ‖xn‖ ≤ 1 := by
      simp only [xn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne', le_rfl]
    have hyn : ‖yn‖ ≤ 1 := by
      simp only [yn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPz_pos.le),
        inv_mul_cancel₀ hPz_pos.ne', le_rfl]
    have hxy := hunit xn yn hxn hyn
    have heval : ⟪P xn, yn⟫_ℝ = ‖z‖⁻¹ * ‖P z‖ := by
      simp only [xn, yn, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp [hz_pos.ne', hPz_pos.ne']
    rw [heval] at hxy
    calc ‖P z‖ = ‖z‖ * (‖z‖⁻¹ * ‖P z‖) := by field_simp [hz_pos.ne']
      _ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left hxy hz_pos.le
      _ = M * ‖z‖ := mul_comm _ _

/-- Positive semidefinite operator comparison implies operator norm inequality on arbitrary real
Hilbert spaces: `0 ≤ P ≤ P₀` (in Loewner order) implies `‖P‖ ≤ ‖P₀‖`. -/
theorem opNorm_le_of_isPSD_le [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P P₀ : H →L[ℝ] H} (hP : IsPSD P) (_hP₀ : IsPSD P₀)
    (hle : ∀ x : H, ⟪x, P x⟫_ℝ ≤ ⟪x, P₀ x⟫_ℝ) : ‖P‖ ≤ ‖P₀‖ := by
  refine opNorm_le_of_isPSD_quad_le hP (norm_nonneg P₀) fun x ↦ ?_
  calc ⟪x, P x⟫_ℝ ≤ ⟪x, P₀ x⟫_ℝ := hle x
    _ ≤ ‖x‖ * ‖P₀ x‖ := real_inner_le_norm x (P₀ x)
    _ ≤ ‖x‖ * (‖P₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P₀.le_opNorm x) (norm_nonneg x)
    _ = ‖P₀‖ * ‖x‖ ^ 2 := by ring

/-- Radial metric retraction onto the closed ball of radius `M` in a normed space. -/
noncomputable def clampOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ) (X : E) : E :=
  if ‖X‖ ≤ M then X else (M / ‖X‖) • X

lemma norm_clampOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) (X : E) : ‖clampOp M X‖ ≤ M := by
  dsimp only [clampOp]
  split_ifs with h
  · exact h
  · have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hM (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hX_pos.le),
      div_mul_cancel₀ _ hX_pos.ne']

lemma clampOp_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} {X : E} (hX : ‖X‖ ≤ M) : clampOp M X = X := by
  simp [clampOp, hX]

lemma clampOp_adjoint [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : ℝ) (X : H →L[ℝ] H) : (clampOp M X).adjoint = clampOp M X.adjoint := by
  dsimp only [clampOp]
  rw [ContinuousLinearMap.adjoint.norm_map]
  split_ifs with h
  · rfl
  · rw [map_smul]

lemma norm_clampOp_sub_clampOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) (X Y : E) : ‖clampOp M X - clampOp M Y‖ ≤ 2 * ‖X - Y‖ := by
  have hsingle : ∀ A B : E, ‖A‖ ≤ M → M < ‖B‖ →
      ‖A - (M / ‖B‖) • B‖ ≤ 2 * ‖A - B‖ := by
    intro A B hA hB
    have hB_pos : 0 < ‖B‖ := lt_of_le_of_lt hM hB
    have h_rad : ‖B - (M / ‖B‖) • B‖ ≤ ‖A - B‖ := by
      have hsub : B - (M / ‖B‖) • B = (1 - M / ‖B‖) • B := by
        rw [sub_smul, one_smul]
      have hnn : 0 ≤ 1 - M / ‖B‖ := sub_nonneg.mpr ((div_le_one hB_pos).mpr hB.le)
      rw [hsub, norm_smul, Real.norm_of_nonneg hnn]
      calc (1 - M / ‖B‖) * ‖B‖ = ‖B‖ - M := by field_simp [hB_pos.ne']
        _ ≤ ‖B‖ - ‖A‖ := by linarith
        _ ≤ ‖B - A‖ := norm_sub_norm_le B A
        _ = ‖A - B‖ := norm_sub_rev B A
    calc ‖A - (M / ‖B‖) • B‖ = ‖(A - B) + (B - (M / ‖B‖) • B)‖ := by abel_nf
      _ ≤ ‖A - B‖ + ‖B - (M / ‖B‖) • B‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + ‖A - B‖ := by linarith [h_rad]
      _ = 2 * ‖A - B‖ := by ring
  by_cases hX : ‖X‖ ≤ M <;> by_cases hY : ‖Y‖ ≤ M <;> simp only [clampOp, hX, hY, ↓reduceIte]
  · linarith [norm_nonneg (X - Y)]
  · exact hsingle X Y hX (lt_of_not_ge hY)
  · rw [norm_sub_rev]
    calc ‖Y - (M / ‖X‖) • X‖ ≤ 2 * ‖Y - X‖ := hsingle Y X hY (lt_of_not_ge hX)
      _ = 2 * ‖X - Y‖ := by rw [norm_sub_rev]
  · have hX_gt : M < ‖X‖ := lt_of_not_ge hX
    have hY_gt : M < ‖Y‖ := lt_of_not_ge hY
    have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hM hX_gt
    have hY_pos : 0 < ‖Y‖ := lt_of_le_of_lt hM hY_gt
    have hsplit : (M / ‖X‖) • X - (M / ‖Y‖) • Y =
        (M / ‖X‖) • (X - Y) + (M / ‖X‖ - M / ‖Y‖) • Y := by
      rw [smul_sub, sub_smul]; abel
    have hratio : M / ‖X‖ ≤ 1 := (div_le_one hX_pos).mpr hX_gt.le
    have hdiff : |M / ‖X‖ - M / ‖Y‖| * ‖Y‖ ≤ ‖X - Y‖ := by
      have h_eq : (M / ‖X‖ - M / ‖Y‖) * ‖Y‖ = (M / ‖X‖) * (‖Y‖ - ‖X‖) := by
        field_simp [hX_pos.ne', hY_pos.ne']
      have h_abs : |M / ‖X‖ - M / ‖Y‖| * ‖Y‖ = (M / ‖X‖) * |‖Y‖ - ‖X‖| := by
        calc |M / ‖X‖ - M / ‖Y‖| * ‖Y‖
            = |(M / ‖X‖ - M / ‖Y‖) * ‖Y‖| := by
                rw [abs_mul, abs_of_nonneg hY_pos.le]
          _ = |(M / ‖X‖) * (‖Y‖ - ‖X‖)| := by rw [h_eq]
          _ = (M / ‖X‖) * |‖Y‖ - ‖X‖| := by
                rw [abs_mul, abs_of_nonneg (div_nonneg hM hX_pos.le)]
      rw [h_abs]
      calc (M / ‖X‖) * |‖Y‖ - ‖X‖| ≤ 1 * ‖Y - X‖ :=
            mul_le_mul hratio (abs_norm_sub_norm_le Y X) (abs_nonneg _) zero_le_one
        _ = ‖X - Y‖ := by rw [one_mul, norm_sub_rev]
    rw [hsplit]
    calc ‖(M / ‖X‖) • (X - Y) + (M / ‖X‖ - M / ‖Y‖) • Y‖
        ≤ ‖(M / ‖X‖) • (X - Y)‖ + ‖(M / ‖X‖ - M / ‖Y‖) • Y‖ := norm_add_le _ _
      _ = (M / ‖X‖) * ‖X - Y‖ + |M / ‖X‖ - M / ‖Y‖| * ‖Y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hM hX_pos.le),
              Real.norm_eq_abs]
      _ ≤ 1 * ‖X - Y‖ + ‖X - Y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)) hdiff
      _ = 2 * ‖X - Y‖ := by ring

end HilbertOperators

/-! ### Finite-Horizon LQR Problem, Differential Riccati Equation, and Completion of Squares -/

section FiniteHorizonLQR

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Finite-horizon quadratic Bolza cost functional on `[t₀, T]` along `(x, u)`:
`J(t₀, x; u) = ⟪x(T), Q_f x(T)⟫_ℝ + ∫ s in t₀..T, (⟪x(s), Q x(s)⟫_ℝ + ⟪u(s), R u(s)⟫_ℝ)`. -/
noncomputable def lqrQuadraticCost (Q_f Q : H →L[ℝ] H) (R : U →L[ℝ] U)
    (T t₀ : ℝ) (x : ℝ → H) (u : ℝ → U) : ℝ :=
  ⟪x T, Q_f (x T)⟫_ℝ + ∫ s in t₀..T, (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)

/-- Operator-valued Differential Riccati Equation (DRE) on `[0, T]` with terminal weight `Q_f`:
`P` is continuous on `[0, T]`, satisfies `P(T) = Q_f`, and solves
`P(t) = Q_f + ∫ s in t..T, (A† P(s) + P(s) A + Q - P(s) S P(s))` for all `t ∈ [0, T]`. -/
def IsDifferentialRiccati (A : H →L[ℝ] H) (S Q Q_f : H →L[ℝ] H)
    (T : ℝ) (P : ℝ → H →L[ℝ] H) : Prop :=
  ContinuousOn P (Icc 0 T) ∧ P T = Q_f ∧
    ∀ t ∈ Icc 0 T,
      P t = Q_f +
        ∫ s in t..T, (A.adjoint.comp (P s) + (P s).comp A + Q - (P s).comp (S.comp (P s)))

omit [InnerProductSpace ℝ U] [CompleteSpace U] in
/-- Any `L²([t₀, T], U)` measurable control is `L¹([t₀, T], U)` on a finite interval. -/
lemma integrableOn_of_sq_integrable {t₀ T : ℝ} {u : ℝ → U}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) :
    IntegrableOn u (Icc t₀ T) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc t₀ T) :=
    continuousOn_const.integrableOn_Icc
  refine (hconst.add hu_sq).mono' hu_meas ?_
  filter_upwards with s
  have h1 : 0 ≤ (‖u s‖ - 1) ^ 2 := sq_nonneg _
  have h2 : ‖u s‖ ≤ 1 + ‖u s‖ ^ 2 := by
    have := sub_sq ‖u s‖ (1 : ℝ)
    linarith [norm_nonneg (u s)]
  simpa only [Pi.add_apply, Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖u s‖ ^ 2)] using h2

omit [CompleteSpace H] [CompleteSpace U] in
/-- Carathéodory-Lipschitz structure for linear state dynamics `x'(s) = A x(s) + B u(s)` on
`[t₀, T]` with `L²` control `u`. -/
lemma lqrState_caratheodory (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ} (htT : t₀ ≤ T)
    {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) :
    ODE.IsCaratheodoryLipschitzOn (fun s z ↦ A z + B (u s)) t₀ T (fun _ ↦ ‖A‖) :=
  ODE.isCaratheodoryLipschitzOn_linear htT aestronglyMeasurable_const
    continuousOn_const.integrableOn_Icc
    (B.integrable_comp (integrableOn_of_sq_integrable hu_meas hu_sq))

/-- Unique continuous state trajectory on `[t₀, T]` solving `x'(s) = A (x s) + B (u s)` a.e.
with `x(t₀) = x₀`, for an `L²([t₀, T], U)` control `u`. -/
noncomputable def lqrState (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ} (htT : t₀ ≤ T)
    (x₀ : H) {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) : ℝ → H :=
  (lqrState_caratheodory A B htT hu_meas hu_sq).forwardSol x₀

omit [CompleteSpace U] in
lemma lqrState_initial (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ} (htT : t₀ ≤ T)
    (x₀ : H) {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) :
    lqrState A B htT x₀ hu_meas hu_sq t₀ = x₀ :=
  (lqrState_caratheodory A B htT hu_meas hu_sq).forwardSol_initial x₀

omit [CompleteSpace U] in
lemma lqrState_continuousOn (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ} (htT : t₀ ≤ T)
    (x₀ : H) {u : ℝ → U} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) :
    ContinuousOn (lqrState A B htT x₀ hu_meas hu_sq) (Icc t₀ T) :=
  (lqrState_caratheodory A B htT hu_meas hu_sq).continuousOn_forwardSol x₀

omit [CompleteSpace U] in
lemma lqrState_eq_add_intervalIntegral (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ}
    (htT : t₀ ≤ T) (x₀ : H) {u : ℝ → U}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) (t : ℝ) (ht : t ∈ Icc t₀ T) :
    lqrState A B htT x₀ hu_meas hu_sq t =
      x₀ + ∫ s in t₀..t, (A (lqrState A B htT x₀ hu_meas hu_sq s) + B (u s)) :=
  (lqrState_caratheodory A B htT hu_meas hu_sq).forwardSol_eq_add_intervalIntegral x₀ t ht

omit [CompleteSpace U] in
lemma lqrState_zero_norm_le (A : H →L[ℝ] H) (B : U →L[ℝ] H) {t₀ T : ℝ} (htT : t₀ ≤ T)
    (x₀ : H) (s : ℝ) (hs : s ∈ Icc t₀ T) :
    ‖lqrState A B htT x₀
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (0 : U)) _)
        (by simp) s‖ ≤ ‖x₀‖ * Real.exp ((T - t₀) * ‖A‖) := by
  let hu_m : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : U)) (volume.restrict (Icc t₀ T)) :=
    aestronglyMeasurable_const
  let hu_q : IntegrableOn (fun _ : ℝ ↦ ‖(0 : U)‖ ^ 2) (Icc t₀ T) := by simp
  have hcar := lqrState_caratheodory A B htT hu_m hu_q
  have hx_cont := hcar.continuousOn_forwardSol x₀
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun _ _ ↦ (0 : H)) hcar hx_cont
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : H)) (Icc t₀ T))
    integrableOn_zero
    (fun r hr ↦ by
      rw [hcar.forwardSol_initial x₀]
      exact hcar.forwardSol_eq_add_intervalIntegral x₀ r hr)
    (fun _ _ ↦ by simp) s hs
  have hinit : hcar.forwardSol x₀ t₀ = x₀ := hcar.forwardSol_initial x₀
  have hsim : ‖hcar.forwardSol x₀ s‖ ≤ ‖x₀‖ * Real.exp (∫ r in t₀..s, ‖A‖) := by
    have hgr0 :
        ‖hcar.forwardSol x₀ s‖ ≤ ‖hcar.forwardSol x₀ t₀‖ * Real.exp (∫ r in t₀..s, ‖A‖) := by
      simpa only [sub_zero, map_zero, add_zero, norm_zero, intervalIntegral.integral_zero] using hgr
    simpa only [hinit] using hgr0
  have hint : (∫ _r in t₀..s, ‖A‖) = (s - t₀) * ‖A‖ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hexp : Real.exp ((s - t₀) * ‖A‖) ≤ Real.exp ((T - t₀) * ‖A‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg A))
  calc ‖lqrState A B htT x₀ hu_m hu_q s‖
      = ‖hcar.forwardSol x₀ s‖ := rfl
    _ ≤ ‖x₀‖ * Real.exp ((s - t₀) * ‖A‖) := by simpa only [hint] using hsim
    _ ≤ ‖x₀‖ * Real.exp ((T - t₀) * ‖A‖) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg x₀)

omit [CompleteSpace U] in
/-- Integrability of the LQR running quadratic cost `s ↦ ⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ`
on `[t₀, T]`. -/
lemma lqrCost_integrableOn (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H) (R : U →L[ℝ] U)
    {t₀ T : ℝ} (htT : t₀ ≤ T) (x₀ : H) {u : ℝ → U}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)) :
    IntegrableOn (fun s ↦ ⟪lqrState A B htT x₀ hu_meas hu_sq s,
      Q (lqrState A B htT x₀ hu_meas hu_sq s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) (Icc t₀ T) := by
  let x := lqrState A B htT x₀ hu_meas hu_sq
  have hx_cont : ContinuousOn x (Icc t₀ T) := lqrState_continuousOn A B htT x₀ hu_meas hu_sq
  have hxQ_cont : ContinuousOn (fun s ↦ ⟪x s, Q (x s)⟫_ℝ) (Icc t₀ T) :=
    continuous_inner.comp_continuousOn (hx_cont.prodMk (Q.continuous.comp_continuousOn hx_cont))
  have hxQ_int : IntegrableOn (fun s ↦ ⟪x s, Q (x s)⟫_ℝ) (Icc t₀ T) :=
    hxQ_cont.integrableOn_Icc
  have huR_int : IntegrableOn (fun s ↦ ⟪u s, R (u s)⟫_ℝ) (Icc t₀ T) := by
    refine (hu_sq.const_mul ‖R‖).mono' ?_ ?_
    · exact continuous_inner.comp_aestronglyMeasurable₂ hu_meas
        (R.continuous.comp_aestronglyMeasurable hu_meas)
    · filter_upwards with s
      rw [Real.norm_eq_abs]
      calc |⟪u s, R (u s)⟫_ℝ|
          ≤ ‖u s‖ * ‖R (u s)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u s‖ * (‖R‖ * ‖u s‖) :=
            mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
        _ = ‖R‖ * ‖u s‖ ^ 2 := by ring
  exact hxQ_int.add huR_int

/-- Exact completion-of-squares identity along any Riccati curve `P` solving the DRE on `[t₁, T]`.
Works for arbitrary complete real Hilbert spaces `H, U` and all `L²([t, T], U)` controls `u`. -/
lemma lqr_completion_of_squares_on
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q Q_f : H →L[ℝ] H) (R R_inv : U →L[ℝ] U)
    (hR_sa : IsSelfAdjoint R) (hR_inv : R.comp R_inv = 1)
    {t₁ T : ℝ} (ht₁T : t₁ ≤ T) {P : ℝ → H →L[ℝ] H}
    (hP_cont : ContinuousOn P (Icc t₁ T))
    (hP_sa : ∀ t ∈ Icc t₁ T, IsSelfAdjoint (P t))
    (hP_eq : ∀ t ∈ Icc t₁ T,
      P t = Q_f + ∫ s in t..T, (A.adjoint.comp (P s) + (P s).comp A + Q -
        (P s).comp ((B.comp (R_inv.comp B.adjoint)).comp (P s))))
    {t : ℝ} (ht₁ : t₁ ≤ t) (htT : t ≤ T) (x₀ : H) {u : ℝ → U}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t T)) :
    let x := lqrState A B htT x₀ hu_meas hu_sq
    let v : ℝ → U := fun s ↦ u s + R_inv (B.adjoint (P s (x s)))
    lqrQuadraticCost Q_f Q R T t x u =
      ⟪x₀, P t x₀⟫_ℝ + ∫ s in t..T, ⟪v s, R (v s)⟫_ℝ := by
  intro x v
  let S := B.comp (R_inv.comp B.adjoint)
  have hsub : Icc t T ⊆ Icc t₁ T := Icc_subset_Icc_left ht₁
  let G : ℝ → H →L[ℝ] H := fun s ↦
    -(A.adjoint.comp (P s) + (P s).comp A + Q - (P s).comp (S.comp (P s)))
  have hP_cont_sub : ContinuousOn P (Icc t T) := hP_cont.mono hsub
  have hG_cont : ContinuousOn G (Icc t T) := by
    have h1 : ContinuousOn (fun s ↦ A.adjoint.comp (P s)) (Icc t T) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (continuousOn_const.prodMk hP_cont_sub)
    have h2 : ContinuousOn (fun s ↦ (P s).comp A) (Icc t T) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (hP_cont_sub.prodMk continuousOn_const)
    have h3 : ContinuousOn (fun _ : ℝ ↦ Q) (Icc t T) := continuousOn_const
    have hSP : ContinuousOn (fun s ↦ S.comp (P s)) (Icc t T) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (continuousOn_const.prodMk hP_cont_sub)
    have h4 : ContinuousOn (fun s ↦ (P s).comp (S.comp (P s))) (Icc t T) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (hP_cont_sub.prodMk hSP)
    exact (((h1.add h2).add h3).sub h4).neg
  have hG_int : IntegrableOn G (Icc t T) := hG_cont.integrableOn_Icc
  have hP_sub_int : ∀ r ∈ Icc t T, P r = P T - ∫ s in r..T, G s := by
    intro r hr
    have hr' := hP_eq r (hsub hr)
    have hT' := hP_eq T ⟨ht₁T, le_rfl⟩
    rw [intervalIntegral.integral_same, add_zero] at hT'
    have hint_neg : (∫ s in r..T, G s) =
        -∫ s in r..T, (A.adjoint.comp (P s) + (P s).comp A + Q - (P s).comp (S.comp (P s))) := by
      dsimp only [G]; exact intervalIntegral.integral_neg
    rw [hT', hint_neg, sub_neg_eq_add]
    exact hr'
  obtain ⟨hP_ac, hP_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right htT
      hG_int).mpr hP_sub_int
  have hcar_x := lqrState_caratheodory A B htT hu_meas hu_sq
  have hx_ac : AbsolutelyContinuousOnInterval x t T :=
    hcar_x.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_ae : ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt x (A (x s) + B (u s)) s :=
    hcar_x.forwardSol_ae_hasDerivAt x₀
  have hx_cont : ContinuousOn x (Icc t T) := hcar_x.continuousOn_forwardSol x₀
  have hPx_ac : AbsolutelyContinuousOnInterval (fun s ↦ ⟪x s, P s (x s)⟫_ℝ) t T := by
    let Φ : H × (H →L[ℝ] H) → ℝ := fun q ↦ ⟪q.1, q.2 q.1⟫_ℝ
    have hΦ_c1 : ContDiff ℝ 1 Φ :=
      ContDiff.inner ℝ contDiff_fst (contDiff_snd.clm_apply contDiff_fst)
    have h_pair := AbsolutelyContinuousOnInterval.prodMk hx_ac hP_ac
    have h_comp := h_pair.comp_of_contDiffAt (φ := Φ) fun _ _ ↦ hΦ_c1.contDiffAt
    exact h_comp.congr fun _ _ ↦ rfl
  have hw_cont : ContinuousOn (fun s ↦ R_inv (B.adjoint (P s (x s)))) (Icc t T) :=
    R_inv.continuous.comp_continuousOn
      (B.adjoint.continuous.comp_continuousOn
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hP_cont_sub.prodMk hx_cont)))
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc t T)) :=
    hu_meas.add (hw_cont.aestronglyMeasurable measurableSet_Icc)
  have hv_sq : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Icc t T) := by
    have hw_sq : IntegrableOn (fun s ↦ ‖R_inv (B.adjoint (P s (x s)))‖ ^ 2) (Icc t T) :=
      (hw_cont.norm.pow 2).integrableOn_Icc
    refine ((hu_sq.add hw_sq).const_mul 2).mono' (hv_meas.norm.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖v s‖ ≤ ‖u s‖ + ‖R_inv (B.adjoint (P s (x s)))‖ := norm_add_le _ _
    have hpow : ‖v s‖ ^ 2 ≤ (‖u s‖ + ‖R_inv (B.adjoint (P s (x s)))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq : 0 ≤ (‖u s‖ - ‖R_inv (B.adjoint (P s (x s)))‖) ^ 2 := sq_nonneg _
    have hsub := sub_sq ‖u s‖ ‖R_inv (B.adjoint (P s (x s)))‖
    have hadd := add_sq ‖u s‖ ‖R_inv (B.adjoint (P s (x s)))‖
    change _ ≤ 2 * (‖u s‖ ^ 2 + ‖R_inv (B.adjoint (P s (x s)))‖ ^ 2)
    linarith
  have hvR_int : IntegrableOn (fun s ↦ ⟪v s, R (v s)⟫_ℝ) (Icc t T) := by
    refine (hv_sq.const_mul ‖R‖).mono' ?_ ?_
    · exact continuous_inner.comp_aestronglyMeasurable₂ hv_meas
        (R.continuous.comp_aestronglyMeasurable hv_meas)
    · filter_upwards with s
      rw [Real.norm_eq_abs]
      calc |⟪v s, R (v s)⟫_ℝ|
          ≤ ‖v s‖ * ‖R (v s)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v s‖ * (‖R‖ * ‖v s‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
        _ = ‖R‖ * ‖v s‖ ^ 2 := by ring
  have hcost_int := lqrCost_integrableOn A B Q R htT x₀ hu_meas hu_sq
  have hdiff_int : IntegrableOn
      (fun s ↦ ⟪v s, R (v s)⟫_ℝ - (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) (Icc t T) :=
    hvR_int.sub hcost_int
  have hPx_ae : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt (fun r ↦ ⟪x r, P r (x r)⟫_ℝ)
        (⟪v s, R (v s)⟫_ℝ - (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) s := by
    filter_upwards [hP_ae, hx_ae, ae_restrict_mem measurableSet_Icc] with s hPs hxs hs_mem
    have h1 := hxs.inner ℝ (hPs.clm_apply hxs)
    have hsa_s : (P s).adjoint = P s := (hP_sa s (hsub hs_mem)).adjoint_eq
    have hident : ⟪x s, G s (x s) + P s (A (x s) + B (u s))⟫_ℝ +
        ⟪A (x s) + B (u s), P s (x s)⟫_ℝ =
        ⟪v s, R (v s)⟫_ℝ - (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) := by
      have hPA_sym : ⟪x s, P s (A (x s))⟫_ℝ = ⟪A (x s), P s (x s)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left (P s), hsa_s, real_inner_comm]
      have hPB_sym : ⟪x s, P s (B (u s))⟫_ℝ = ⟪B (u s), P s (x s)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left (P s), hsa_s, real_inner_comm]
      have hG_eval : ⟪x s, G s (x s)⟫_ℝ =
          -2 * ⟪A (x s), P s (x s)⟫_ℝ - ⟪x s, Q (x s)⟫_ℝ + ⟪x s, P s (S (P s (x s)))⟫_ℝ := by
        simp only [G, neg_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
          inner_neg_right, inner_sub_right, inner_add_right]
        rw [ContinuousLinearMap.adjoint_inner_right A (x s) (P s (x s)), hPA_sym]
        ring
      have hRw : R (R_inv (B.adjoint (P s (x s)))) = B.adjoint (P s (x s)) := by
        have := congrArg (fun L : U →L[ℝ] U ↦ L (B.adjoint (P s (x s)))) hR_inv
        simpa using this
      have hv_eval : ⟪v s, R (v s)⟫_ℝ =
          ⟪u s, R (u s)⟫_ℝ + 2 * ⟪B (u s), P s (x s)⟫_ℝ + ⟪x s, P s (S (P s (x s)))⟫_ℝ := by
        dsimp only [v]
        rw [map_add, hRw, inner_add_left, inner_add_right, inner_add_right]
        have h2_adj : ⟪u s, B.adjoint (P s (x s))⟫_ℝ = ⟪B (u s), P s (x s)⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
        have h1_sym : ⟪R_inv (B.adjoint (P s (x s))), R (u s)⟫_ℝ =
            ⟪B (u s), P s (x s)⟫_ℝ := by
          calc ⟪R_inv (B.adjoint (P s (x s))), R (u s)⟫_ℝ
              = ⟪R.adjoint (R_inv (B.adjoint (P s (x s)))), u s⟫_ℝ :=
                  (ContinuousLinearMap.adjoint_inner_left R _ _).symm
            _ = ⟪R (R_inv (B.adjoint (P s (x s)))), u s⟫_ℝ := by rw [hR_sa.adjoint_eq]
            _ = ⟪B.adjoint (P s (x s)), u s⟫_ℝ := by rw [hRw]
            _ = ⟪u s, B.adjoint (P s (x s))⟫_ℝ := real_inner_comm _ _
            _ = ⟪B (u s), P s (x s)⟫_ℝ := h2_adj
        have h3_adj : ⟪R_inv (B.adjoint (P s (x s))), B.adjoint (P s (x s))⟫_ℝ =
            ⟪x s, P s (S (P s (x s)))⟫_ℝ := by
          calc ⟪R_inv (B.adjoint (P s (x s))), B.adjoint (P s (x s))⟫_ℝ
              = ⟪B.adjoint (P s (x s)), R_inv (B.adjoint (P s (x s)))⟫_ℝ := real_inner_comm _ _
            _ = ⟪P s (x s), S (P s (x s))⟫_ℝ :=
                  ContinuousLinearMap.adjoint_inner_left B _ _
            _ = ⟪(P s).adjoint (x s), S (P s (x s))⟫_ℝ := by rw [hsa_s]
            _ = ⟪x s, P s (S (P s (x s)))⟫_ℝ :=
                  ContinuousLinearMap.adjoint_inner_left (P s) _ _
        rw [h1_sym, h2_adj, h3_adj]
        ring
      rw [map_add, inner_add_right, inner_add_right, inner_add_left, hG_eval, hPA_sym, hPB_sym,
        hv_eval]
      ring
    simpa only [hident] using h1
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htT hdiff_int).mp ⟨hPx_ac, hPx_ae⟩ T ⟨htT, le_rfl⟩
  have hx_init : x t = x₀ := lqrState_initial A B htT x₀ hu_meas hu_sq
  have hPT_eq : P T = Q_f := by
    have := hP_eq T ⟨ht₁T, le_rfl⟩
    simpa only [intervalIntegral.integral_same, add_zero] using this
  have hvR_ii : IntervalIntegrable (fun s ↦ ⟪v s, R (v s)⟫_ℝ) volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hvR_int
  have hcost_ii : IntervalIntegrable (fun s ↦ ⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)
      volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hcost_int
  rw [hx_init, hPT_eq, intervalIntegral.integral_sub hvR_ii hcost_ii] at hftc
  dsimp only [lqrQuadraticCost]
  linarith

/-- Clamped Riccati vector field on `H →L[ℝ] H`:
`F(X) = -(A† X + X A + Q - clamp_M(X) S clamp_M(X))`. -/
private noncomputable def clampedRiccatiField (A S Q : H →L[ℝ] H) (M : ℝ)
    (X : H →L[ℝ] H) : H →L[ℝ] H :=
  -(A.adjoint.comp X + X.comp A + Q - (clampOp M X).comp (S.comp (clampOp M X)))

private lemma clampedRiccatiField_adjoint (A S Q : H →L[ℝ] H) (hS : IsSelfAdjoint S)
    (hQ : IsSelfAdjoint Q) (M : ℝ) (X : H →L[ℝ] H) :
    (clampedRiccatiField A S Q M X).adjoint = clampedRiccatiField A S Q M X.adjoint := by
  dsimp only [clampedRiccatiField]
  rw [map_neg, map_sub, map_add, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hQ.adjoint_eq,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS.adjoint_eq,
    clampOp_adjoint, ContinuousLinearMap.comp_assoc]
  abel

private lemma clampedRiccatiField_caratheodory (A S Q : H →L[ℝ] H) {M : ℝ} (hM : 0 ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun _ X ↦ clampedRiccatiField A S Q M X) 0 T
      (fun _ ↦ 2 * ‖A‖ + 4 * M * ‖S‖) := by
  let L : ℝ := 2 * ‖A‖ + 4 * M * ‖S‖
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨hT, continuousOn_const.integrableOn_Icc,
    Eventually.of_forall fun _ ↦ hL_nn, fun X ↦ aestronglyMeasurable_const,
    continuousOn_const.integrableOn_Icc, Eventually.of_forall fun _ X Y ↦ ?_⟩
  have h1 : ‖A.adjoint.comp (X - Y)‖ ≤ ‖A‖ * ‖X - Y‖ := by
    calc ‖A.adjoint.comp (X - Y)‖ ≤ ‖A.adjoint‖ * ‖X - Y‖ := opNorm_comp_le _ _
      _ = ‖A‖ * ‖X - Y‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have h2 : ‖(X - Y).comp A‖ ≤ ‖A‖ * ‖X - Y‖ := by
    calc ‖(X - Y).comp A‖ ≤ ‖X - Y‖ * ‖A‖ := opNorm_comp_le _ _
      _ = ‖A‖ * ‖X - Y‖ := mul_comm _ _
  have h3 : ‖(clampOp M X).comp (S.comp (clampOp M X)) -
      (clampOp M Y).comp (S.comp (clampOp M Y))‖ ≤ 4 * M * ‖S‖ * ‖X - Y‖ := by
    have hsplit : (clampOp M X).comp (S.comp (clampOp M X)) -
        (clampOp M Y).comp (S.comp (clampOp M Y)) =
        (clampOp M X - clampOp M Y).comp (S.comp (clampOp M X)) +
          (clampOp M Y).comp (S.comp (clampOp M X - clampOp M Y)) := by
      ext v; simp [sub_eq_add_neg]
    rw [hsplit]
    have ha : ‖(clampOp M X - clampOp M Y).comp (S.comp (clampOp M X))‖ ≤
        (2 * ‖X - Y‖) * (‖S‖ * M) := by
      calc ‖(clampOp M X - clampOp M Y).comp (S.comp (clampOp M X))‖
          ≤ ‖clampOp M X - clampOp M Y‖ * ‖S.comp (clampOp M X)‖ := opNorm_comp_le _ _
        _ ≤ (2 * ‖X - Y‖) * (‖S‖ * ‖clampOp M X‖) :=
            mul_le_mul (norm_clampOp_sub_clampOp_le hM X Y) (opNorm_comp_le _ _)
              (norm_nonneg _) (by positivity)
        _ ≤ (2 * ‖X - Y‖) * (‖S‖ * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_clampOp_le hM X) (norm_nonneg _)) (by positivity)
    have hb : ‖(clampOp M Y).comp (S.comp (clampOp M X - clampOp M Y))‖ ≤
        M * (‖S‖ * (2 * ‖X - Y‖)) := by
      calc ‖(clampOp M Y).comp (S.comp (clampOp M X - clampOp M Y))‖
          ≤ ‖clampOp M Y‖ * ‖S.comp (clampOp M X - clampOp M Y)‖ := opNorm_comp_le _ _
        _ ≤ M * (‖S‖ * ‖clampOp M X - clampOp M Y‖) :=
            mul_le_mul (norm_clampOp_le hM Y) (opNorm_comp_le _ _) (norm_nonneg _) hM
        _ ≤ M * (‖S‖ * (2 * ‖X - Y‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_clampOp_sub_clampOp_le hM X Y) (norm_nonneg _)) hM
    exact (norm_add_le _ _).trans (by linarith)
  have hdiff : clampedRiccatiField A S Q M X - clampedRiccatiField A S Q M Y =
      -(A.adjoint.comp (X - Y) + (X - Y).comp A) +
        ((clampOp M X).comp (S.comp (clampOp M X)) -
          (clampOp M Y).comp (S.comp (clampOp M Y))) := by
    ext v; simp [clampedRiccatiField, sub_eq_add_neg]; abel
  rw [hdiff]
  calc ‖-(A.adjoint.comp (X - Y) + (X - Y).comp A) +
        ((clampOp M X).comp (S.comp (clampOp M X)) -
          (clampOp M Y).comp (S.comp (clampOp M Y)))‖
      ≤ ‖-(A.adjoint.comp (X - Y) + (X - Y).comp A)‖ +
          ‖(clampOp M X).comp (S.comp (clampOp M X)) -
            (clampOp M Y).comp (S.comp (clampOp M Y))‖ := norm_add_le _ _
    _ = ‖A.adjoint.comp (X - Y) + (X - Y).comp A‖ +
          ‖(clampOp M X).comp (S.comp (clampOp M X)) -
            (clampOp M Y).comp (S.comp (clampOp M Y))‖ := by rw [norm_neg]
    _ ≤ (‖A.adjoint.comp (X - Y)‖ + ‖(X - Y).comp A‖) + 4 * M * ‖S‖ * ‖X - Y‖ :=
          add_le_add (norm_add_le _ _) h3
    _ ≤ (‖A‖ * ‖X - Y‖ + ‖A‖ * ‖X - Y‖) + 4 * M * ‖S‖ * ‖X - Y‖ := by linarith
    _ = L * ‖X - Y‖ := by dsimp only [L]; ring

/-- Closed-loop feedback trajectory solving `x'(s) = (A - S ∘ P(s)) x(s)` on `[t, T]` with
`x(t) = x₀`, for any continuous operator family `P` on `[0, T]`. -/
noncomputable def closedLoopState (A S : H →L[ℝ] H) (P : ℝ → H →L[ℝ] H)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hP_cont : ContinuousOn P (Icc 0 T)) (x₀ : H) : ℝ → H :=
  let G : ℝ → H →L[ℝ] H := fun s ↦ A - S.comp (P s)
  have hG_cont : ContinuousOn G (Icc t T) :=
    continuousOn_const.sub (isBoundedBilinearMap_comp.continuous.comp_continuousOn
      (continuousOn_const.prodMk (hP_cont.mono (Icc_subset_Icc_left ht0))))
  have hcar := ODE.isCaratheodoryLipschitzOn_linear htT
    (hG_cont.aestronglyMeasurable measurableSet_Icc)
    hG_cont.norm.integrableOn_Icc integrableOn_zero
  hcar.forwardSol x₀

private lemma closedLoopState_matches_lqrState
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (R_inv : U →L[ℝ] U)
    (P : ℝ → H →L[ℝ] H) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hP_cont : ContinuousOn P (Icc 0 T)) (x₀ : H) :
    let S := B.comp (R_inv.comp B.adjoint)
    let x := closedLoopState A S P ht0 htT hP_cont x₀
    let u : ℝ → U := fun s ↦ -R_inv (B.adjoint (P s (x s)))
    ∃ (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t T)))
      (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t T)),
      ContinuousOn u (Icc t T) ∧
      EqOn x (lqrState A B htT x₀ hu_meas hu_sq) (Icc t T) := by
  intro S x u
  let G : ℝ → H →L[ℝ] H := fun s ↦ A - S.comp (P s)
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht0
  have hG_cont : ContinuousOn G (Icc t T) :=
    continuousOn_const.sub (isBoundedBilinearMap_comp.continuous.comp_continuousOn
      (continuousOn_const.prodMk (hP_cont.mono hsub)))
  have hcar := ODE.isCaratheodoryLipschitzOn_linear htT
    (hG_cont.aestronglyMeasurable measurableSet_Icc)
    hG_cont.norm.integrableOn_Icc integrableOn_zero
  have hx_cont : ContinuousOn x (Icc t T) := hcar.continuousOn_forwardSol x₀
  have hu_cont : ContinuousOn u (Icc t T) :=
    (R_inv.continuous.comp_continuousOn
      (B.adjoint.continuous.comp_continuousOn
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((hP_cont.mono hsub).prodMk hx_cont)))).neg
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t T)) :=
    hu_cont.aestronglyMeasurable measurableSet_Icc
  have hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t T) :=
    (hu_cont.norm.pow 2).integrableOn_Icc
  refine ⟨hu_meas, hu_sq, hu_cont, fun r hr ↦ ?_⟩
  have hcar_x := lqrState_caratheodory A B htT hu_meas hu_sq
  refine hcar_x.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont (fun s hs ↦ ?_) hr
  have hx_sol := hcar.forwardSol_eq_add_intervalIntegral x₀ s hs
  have heq_f : (∫ q in t..s, (G q (x q) + (0 : H))) =
      ∫ q in t..s, (A (x q) + B (u q)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun q _ ↦ ?_)
    dsimp only [G, S, u]
    simp [sub_eq_add_neg]
  change x s = x₀ + ∫ q in t..s, (A (x q) + B (u q))
  rw [← heq_f]
  exact hx_sol

private lemma closedLoopState_eqOn_of_eq
    (A S : H →L[ℝ] H) (P : ℝ → H →L[ℝ] H)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hP_cont : ContinuousOn P (Icc 0 T)) (x₀ : H)
    {y : ℝ → H} (hy_cont : ContinuousOn y (Icc t T))
    (hy_sol : ∀ r ∈ Icc t T, y r = x₀ + ∫ s in t..r, ((A - S.comp (P s)) (y s) + (0 : H))) :
    EqOn y (closedLoopState A S P ht0 htT hP_cont x₀) (Icc t T) := by
  let G : ℝ → H →L[ℝ] H := fun s ↦ A - S.comp (P s)
  have hG_cont : ContinuousOn G (Icc t T) :=
    continuousOn_const.sub (isBoundedBilinearMap_comp.continuous.comp_continuousOn
      (continuousOn_const.prodMk (hP_cont.mono (Icc_subset_Icc_left ht0))))
  have hcar := ODE.isCaratheodoryLipschitzOn_linear htT
    (hG_cont.aestronglyMeasurable measurableSet_Icc)
    hG_cont.norm.integrableOn_Icc integrableOn_zero
  exact fun r hr ↦ hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_sol hr

/-- **13.23–13.24 Global Existence and Uniqueness of the Operator Differential Riccati Equation.**
On arbitrary complete real Hilbert spaces `H, U`, given bounded linear `A : H →L[ℝ] H`,
`B : U →L[ℝ] H`, positive semidefinite self-adjoint state/terminal weights `Q, Q_f : H →L[ℝ] H`,
and a coercive self-adjoint control weight `R : U →L[ℝ] U` with inverse `R_inv`, there exists
a solution `P : ℝ → H →L[ℝ] H` to `IsDifferentialRiccati A (B ∘ R⁻¹ ∘ B†) Q Q_f T P` which is
positive semidefinite (`IsPSD (P t)`) for all `t ∈ [0, T]` and unique on `[0, T]` among all
continuous DRE solutions. -/
@[main_result, folklore]
theorem existsUnique_differentialRiccati
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q Q_f : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U) {T : ℝ} (hT : 0 ≤ T)
    (hQ : IsPSD Q) (hQf : IsPSD Q_f)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1) :
    let S := B.comp (R_inv.comp B.adjoint)
    ∃ P : ℝ → H →L[ℝ] H, IsDifferentialRiccati A S Q Q_f T P ∧
      (∀ t ∈ Icc 0 T, IsPSD (P t)) ∧
      ∀ P' : ℝ → H →L[ℝ] H, IsDifferentialRiccati A S Q Q_f T P' → EqOn P' P (Icc 0 T) := by
  intro S
  obtain ⟨R_inv', _, h2', hsa', _⟩ := coercive_selfAdjoint_inv hR_sa hR_coer
  have hR_inv_eq : R_inv = R_inv' := by
    have h1 : (1 : U →L[ℝ] U).comp R_inv = R_inv := by ext u; rfl
    have h2 : R_inv'.comp (1 : U →L[ℝ] U) = R_inv' := by ext u; rfl
    calc R_inv = (1 : U →L[ℝ] U).comp R_inv := h1.symm
      _ = (R_inv'.comp R).comp R_inv := by rw [h2']
      _ = R_inv'.comp (R.comp R_inv) := ContinuousLinearMap.comp_assoc _ _ _
      _ = R_inv'.comp (1 : U →L[ℝ] U) := by rw [hR_inv]
      _ = R_inv' := h2
  have hRinv_sa : IsSelfAdjoint R_inv := hR_inv_eq ▸ hsa'
  have hS_sa : IsSelfAdjoint S := by
    change S.adjoint = S
    dsimp only [S]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hRinv_sa.adjoint_eq, ContinuousLinearMap.comp_assoc]
  obtain ⟨M_P, hMP_eq⟩ :
      ∃ M_P : ℝ, M_P = (‖Q_f‖ + T * ‖Q‖) * Real.exp (2 * T * ‖A‖) + 1 := ⟨_, rfl⟩
  have hMP_pos : 0 < M_P := by rw [hMP_eq]; positivity
  obtain ⟨M_clamp, hMc_eq⟩ : ∃ M_clamp : ℝ, M_clamp = M_P + 1 := ⟨_, rfl⟩
  have hMc_pos : 0 < M_clamp := by rw [hMc_eq]; positivity
  have hcar := clampedRiccatiField_caratheodory A S Q hMc_pos.le hT
  let P : ℝ → H →L[ℝ] H := hcar.backwardSol Q_f
  have hP_cont : ContinuousOn P (Icc 0 T) := hcar.continuousOn_backwardSol Q_f
  have hP_term : P T = Q_f := hcar.backwardSol_terminal Q_f
  have hP_int : ∀ t ∈ Icc 0 T,
      P t = Q_f - ∫ s in t..T, clampedRiccatiField A S Q M_clamp (P s) :=
    hcar.backwardSol_eq_sub_intervalIntegral Q_f
  have hP_sa : ∀ t ∈ Icc 0 T, IsSelfAdjoint (P t) := by
    intro t ht
    change (P t).adjoint = P t
    have hPadj_cont : ContinuousOn (fun s ↦ (P s).adjoint) (Icc 0 T) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn hP_cont
    have hPadj_eq : ∀ s ∈ Icc 0 T,
        (P s).adjoint = Q_f - ∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r).adjoint := by
      intro s hs
      have hPs := hP_int s hs
      have hint_adj :
          (∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)).adjoint =
            ∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r).adjoint := by
        have hint : IntervalIntegrable (fun r ↦ clampedRiccatiField A S Q M_clamp (P r))
            volume s T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
            ((hcar.integrableOn_comp hP_cont).mono_set (Icc_subset_Icc_left hs.1))
        let adjCLM : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
          (ContinuousLinearMap.adjoint :
            (H →L[ℝ] H) ≃ₗᵢ⋆[ℝ] (H →L[ℝ] H)).toLinearIsometry.toContinuousLinearMap
        have hadj_comm :
            (∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)).adjoint =
              ∫ r in s..T, (clampedRiccatiField A S Q M_clamp (P r)).adjoint :=
          (adjCLM.intervalIntegral_comp_comm hint).symm
        rw [hadj_comm]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
        exact clampedRiccatiField_adjoint A S Q hS_sa hQ.1 M_clamp (P r)
      have hPs_adj : (P s).adjoint =
          (Q_f - ∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)).adjoint :=
        congrArg (fun X : H →L[ℝ] H ↦ X.adjoint) hPs
      calc (P s).adjoint
          = (Q_f - ∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)).adjoint := hPs_adj
        _ = Q_f.adjoint - (∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)).adjoint :=
              map_sub _ _ _
        _ = Q_f - ∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r).adjoint := by
              rw [show Q_f.adjoint = Q_f from hQf.1.adjoint_eq, hint_adj]
    exact hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral hPadj_cont hPadj_eq ht
  let S_good : Set ℝ := { t ∈ Icc 0 T | ∀ s ∈ Icc t T, ‖P s‖ ≤ M_P }
  have hT_mem : T ∈ S_good := by
    refine ⟨⟨hT, le_rfl⟩, fun s hs ↦ ?_⟩
    have hsT : s = T := le_antisymm hs.2 hs.1
    rw [hsT, hP_term]
    have h1 : ‖Q_f‖ ≤ ‖Q_f‖ * Real.exp (2 * T * ‖A‖) :=
      le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hT) (norm_nonneg _)))
    have h2 : 0 ≤ (T * ‖Q‖) * Real.exp (2 * T * ‖A‖) := by positivity
    rw [hMP_eq]; linarith
  have hS_ne : S_good.Nonempty := ⟨T, hT_mem⟩
  have hS_bdd : BddBelow S_good := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t_star : ℝ := sInf S_good
  have ht_star_Icc : t_star ∈ Icc 0 T :=
    ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1, csInf_le hS_bdd hT_mem⟩
  have ht_star_mem : t_star ∈ S_good := by
    refine ⟨ht_star_Icc, fun s hs ↦ ?_⟩
    have hioc : ∀ r ∈ Ioc t_star T, ‖P r‖ ≤ M_P := by
      intro r hr
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hr.1
      exact ht₁_mem.2 r ⟨ht₁_lt.le, hr.2⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rcases eq_or_lt_of_le hs.2 with hTT | hs_lt
      · rw [hTT]
        exact hT_mem.2 T ⟨le_rfl, le_rfl⟩
      · have hcont_at : ContinuousWithinAt (fun r ↦ ‖P r‖) (Ioc t_star T) t_star :=
          ((hP_cont.norm).continuousWithinAt ht_star_Icc).mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht_star_Icc.1))
        let seq : ℕ → ℝ := fun n ↦ t_star + (T - t_star) / (n + 2)
        have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc t_star T := fun n ↦ by
          have hn : (0 : ℝ) < n + 2 := by positivity
          have hgap : 0 < T - t_star := sub_pos.mpr hs_lt
          refine ⟨by dsimp [seq]; linarith [div_pos hgap hn], ?_⟩
          have hle1 : (T - t_star) / (n + 2) ≤ T - t_star :=
            div_le_self hgap.le (by linarith : (1 : ℝ) ≤ n + 2)
          dsimp [seq]; linarith
        have hseq_tend : Tendsto seq atTop (𝓝[Ioc t_star T] t_star) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_
            (Eventually.of_forall hseq_mem)
          have h_div : Tendsto (fun n : ℕ ↦ (T - t_star) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq] using tendsto_const_nhds.add h_div
        exact le_of_tendsto (hcont_at.tendsto.comp hseq_tend)
          (Eventually.of_forall fun n ↦ hioc (seq n) (hseq_mem n))
    · exact hioc s ⟨hlt, hs.2⟩
  have ht_star_zero : t_star = 0 := by
    by_contra hne
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_Icc.1 (Ne.symm hne)
    have hnorm_lt : ‖P t_star‖ < M_clamp := by
      have := ht_star_mem.2 t_star ⟨le_rfl, ht_star_Icc.2⟩
      rw [hMc_eq]; linarith
    have hcont_at := Metric.continuousWithinAt_iff.mp
      ((hP_cont.norm).continuousWithinAt ht_star_Icc) (1 : ℝ) zero_lt_one
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := hcont_at
    let t_low : ℝ := max 0 (t_star - δ / 2)
    have ht_low_Icc : t_low ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (by linarith [ht_star_Icc.2])⟩
    have ht_low_lt : t_low < t_star :=
      max_lt ht_star_pos (by linarith)
    have hP_unclamped : ∀ s ∈ Icc t_low T,
        P s = Q_f + ∫ r in s..T, (A.adjoint.comp (P r) + (P r).comp A + Q -
          (P r).comp (S.comp (P r))) := by
      intro s hs
      have hsub_all : ∀ r ∈ Icc s T, ‖P r‖ ≤ M_clamp := by
        intro r hr
        by_cases hr_star : t_star ≤ r
        · exact (ht_star_mem.2 r ⟨hr_star, hr.2⟩).trans (by rw [hMc_eq]; linarith)
        · push Not at hr_star
          have hr_Icc : r ∈ Icc 0 T := ⟨ht_low_Icc.1.trans (hs.1.trans hr.1), hr.2⟩
          have hr_dist : dist r t_star < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_star)]
            have h1 : t_star - δ / 2 ≤ r := (le_max_right _ _).trans (hs.1.trans hr.1)
            linarith
          have hbd := hδ_spec hr_Icc hr_dist
          rw [Real.dist_eq] at hbd
          have hstar_bd := ht_star_mem.2 t_star ⟨le_rfl, ht_star_Icc.2⟩
          have := (le_abs_self _).trans hbd.le
          rw [hMc_eq]; linarith
      have hs_Icc : s ∈ Icc 0 T := ⟨ht_low_Icc.1.trans hs.1, hs.2⟩
      have hPs := hP_int s hs_Icc
      have hint_eq : (∫ r in s..T, clampedRiccatiField A S Q M_clamp (P r)) =
          -∫ r in s..T, (A.adjoint.comp (P r) + (P r).comp A + Q -
            (P r).comp (S.comp (P r))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le hs.2] at hr
        have hcr := clampOp_eq_self (hsub_all r ⟨hr.1.le, hr.2⟩)
        dsimp only [clampedRiccatiField]
        rw [hcr]
      rw [hint_eq, sub_neg_eq_add] at hPs
      exact hPs
    have hlow_good : t_low ∈ S_good := by
      refine ⟨ht_low_Icc, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := ht_low_Icc.1.trans hs.1
      have hsT : s ≤ T := hs.2
      have hP_cont_low : ContinuousOn P (Icc t_low T) :=
        hP_cont.mono (Icc_subset_Icc_left ht_low_Icc.1)
      have hP_sa_low : ∀ r ∈ Icc t_low T, IsSelfAdjoint (P r) :=
        fun r hr ↦ hP_sa r ⟨ht_low_Icc.1.trans hr.1, hr.2⟩
      have hquad_nn : ∀ x₀ : H, 0 ≤ ⟪x₀, P s x₀⟫_ℝ := by
        intro x₀
        obtain ⟨hu_m, hu_q, _, hx_eq⟩ :=
          closedLoopState_matches_lqrState A B R_inv P hs0 hsT hP_cont x₀
        let x_cl := closedLoopState A S P hs0 hsT hP_cont x₀
        let u_cl : ℝ → U := fun r ↦ -R_inv (B.adjoint (P r (x_cl r)))
        let x := lqrState A B hsT x₀ hu_m hu_q
        have hcos := lqr_completion_of_squares_on A B Q Q_f R R_inv hR_sa hR_inv ht_low_Icc.2
          hP_cont_low hP_sa_low hP_unclamped hs.1 hsT x₀ hu_m hu_q
        have hv_zero : (∫ r in s..T,
            ⟪u_cl r + R_inv (B.adjoint (P r (x r))),
              R (u_cl r + R_inv (B.adjoint (P r (x r))))⟫_ℝ) = 0 := by
          refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)).trans
            intervalIntegral.integral_zero
          rw [uIoc_of_le hsT] at hr
          have hxr : x r = x_cl r := (hx_eq ⟨hr.1.le, hr.2⟩).symm
          have hv0 : u_cl r + R_inv (B.adjoint (P r (x r))) = 0 := by
            dsimp only [u_cl]; rw [hxr, neg_add_cancel]
          rw [hv0, map_zero, inner_zero_right]
        have hcost_nn : 0 ≤ lqrQuadraticCost Q_f Q R T s x u_cl := by
          dsimp only [lqrQuadraticCost]
          refine add_nonneg (hQf.2 _) (intervalIntegral.integral_nonneg hsT fun r _ ↦ ?_)
          exact add_nonneg (hQ.2 _) (by
            obtain ⟨μ, hμ, hRc⟩ := hR_coer
            exact (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _))
        dsimp only [S] at hcos
        rw [hcos, hv_zero, add_zero] at hcost_nn
        exact hcost_nn
      have hquad_up : ∀ x₀ : H, ⟪x₀, P s x₀⟫_ℝ ≤ M_P * ‖x₀‖ ^ 2 := by
        intro x₀
        let hu0_m : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : U)) (volume.restrict (Icc s T)) :=
          aestronglyMeasurable_const
        let hu0_q : IntegrableOn (fun _ : ℝ ↦ ‖(0 : U)‖ ^ 2) (Icc s T) := by simp
        let x₀_traj := lqrState A B hsT x₀ hu0_m hu0_q
        have hcos := lqr_completion_of_squares_on A B Q Q_f R R_inv hR_sa hR_inv ht_low_Icc.2
          hP_cont_low hP_sa_low hP_unclamped hs.1 hsT x₀ hu0_m hu0_q
        have hrem_nn : 0 ≤ ∫ r in s..T,
            ⟪0 + R_inv (B.adjoint (P r (x₀_traj r))),
              R (0 + R_inv (B.adjoint (P r (x₀_traj r))))⟫_ℝ := by
          refine intervalIntegral.integral_nonneg hsT fun r _ ↦ ?_
          obtain ⟨μ, hμ, hRc⟩ := hR_coer
          exact (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
        have hbd_state : ∀ r ∈ Icc s T, ‖x₀_traj r‖ ≤ ‖x₀‖ * Real.exp (T * ‖A‖) := by
          intro r hr
          have hb := lqrState_zero_norm_le A B hsT x₀ r hr
          have hexp : Real.exp ((T - s) * ‖A‖) ≤ Real.exp (T * ‖A‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          exact hb.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
        have hterm_bd : ⟪x₀_traj T, Q_f (x₀_traj T)⟫_ℝ ≤
            ‖Q_f‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by
          have hT_bd := hbd_state T ⟨hsT, le_rfl⟩
          calc ⟪x₀_traj T, Q_f (x₀_traj T)⟫_ℝ
              ≤ ‖x₀_traj T‖ * ‖Q_f (x₀_traj T)‖ := real_inner_le_norm _ _
            _ ≤ ‖x₀_traj T‖ * (‖Q_f‖ * ‖x₀_traj T‖) :=
                  mul_le_mul_of_nonneg_left (Q_f.le_opNorm _) (norm_nonneg _)
            _ = ‖Q_f‖ * ‖x₀_traj T‖ ^ 2 := by ring
            _ ≤ ‖Q_f‖ * (‖x₀‖ * Real.exp (T * ‖A‖)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT_bd 2)
                    (norm_nonneg _)
            _ = ‖Q_f‖ * (Real.exp (T * ‖A‖)) ^ 2 * ‖x₀‖ ^ 2 := by ring
            _ = ‖Q_f‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by
                  rw [← Real.exp_nat_mul]; congr 2; ring_nf
        have hint_bd : (∫ r in s..T, (⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ + ⟪(0 : U), R 0⟫_ℝ)) ≤
            T * ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by
          have hpt : ∀ r ∈ Icc s T, ⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ + ⟪(0 : U), R 0⟫_ℝ ≤
              ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by
            intro r hr
            have hr_bd := hbd_state r hr
            simp only [map_zero, inner_zero_right, add_zero]
            calc ⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ
                ≤ ‖x₀_traj r‖ * ‖Q (x₀_traj r)‖ := real_inner_le_norm _ _
              _ ≤ ‖x₀_traj r‖ * (‖Q‖ * ‖x₀_traj r‖) :=
                    mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
              _ = ‖Q‖ * ‖x₀_traj r‖ ^ 2 := by ring
              _ ≤ ‖Q‖ * (‖x₀‖ * Real.exp (T * ‖A‖)) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr_bd 2)
                      (norm_nonneg _)
              _ = ‖Q‖ * (Real.exp (T * ‖A‖)) ^ 2 * ‖x₀‖ ^ 2 := by ring
              _ = ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by
                    rw [← Real.exp_nat_mul]; congr 2; ring_nf
          have hcost_ii : IntervalIntegrable
              (fun r ↦ ⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ + ⟪(0 : U), R 0⟫_ℝ) volume s T :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hsT).mpr
              (lqrCost_integrableOn A B Q R hsT x₀ hu0_m hu0_q)
          calc ∫ r in s..T, (⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ + ⟪(0 : U), R 0⟫_ℝ)
              ≤ ∫ _r in s..T, (‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2) :=
                intervalIntegral.integral_mono_on hsT hcost_ii intervalIntegrable_const hpt
            _ = (T - s) * (‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ T * (‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith [hs0]) (by positivity)
            _ = T * ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := by ring
        dsimp only [S] at hcos
        have hJ := hcos
        dsimp only [lqrQuadraticCost] at hJ
        calc ⟪x₀, P s x₀⟫_ℝ
            ≤ ⟪x₀, P s x₀⟫_ℝ + ∫ r in s..T,
                ⟪0 + R_inv (B.adjoint (P r (x₀_traj r))),
                  R (0 + R_inv (B.adjoint (P r (x₀_traj r))))⟫_ℝ := le_add_of_nonneg_right hrem_nn
          _ = ⟪x₀_traj T, Q_f (x₀_traj T)⟫_ℝ +
                ∫ r in s..T, (⟪x₀_traj r, Q (x₀_traj r)⟫_ℝ + ⟪(0 : U), R 0⟫_ℝ) := hJ.symm
          _ ≤ ‖Q_f‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 +
                T * ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x₀‖ ^ 2 := add_le_add hterm_bd hint_bd
          _ ≤ M_P * ‖x₀‖ ^ 2 := by
                rw [hMP_eq]
                linarith [sq_nonneg ‖x₀‖]
      exact opNorm_le_of_isPSD_quad_le ⟨hP_sa s ⟨hs0, hsT⟩, hquad_nn⟩ hMP_pos.le hquad_up
    exact absurd (csInf_le hS_bdd hlow_good) (not_le.mpr ht_low_lt)
  have ht_star_all : ∀ s ∈ Icc 0 T, ‖P s‖ ≤ M_P := fun s hs ↦ by
    rw [← ht_star_zero] at hs
    exact ht_star_mem.2 s hs
  have hP_dre : IsDifferentialRiccati A S Q Q_f T P := by
    refine ⟨hP_cont, hP_term, fun t ht ↦ ?_⟩
    have hPs := hP_int t ht
    have hint_eq : (∫ s in t..T, clampedRiccatiField A S Q M_clamp (P s)) =
        -∫ s in t..T, (A.adjoint.comp (P s) + (P s).comp A + Q - (P s).comp (S.comp (P s))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ht.2] at hs
      have hs_Icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
      have hcs := clampOp_eq_self (show ‖P s‖ ≤ M_clamp from
        (ht_star_all s hs_Icc).trans (by rw [hMc_eq]; linarith))
      dsimp only [clampedRiccatiField]
      rw [hcs]
    rw [hint_eq, sub_neg_eq_add] at hPs
    exact hPs
  have hP_psd : ∀ t ∈ Icc 0 T, IsPSD (P t) := by
    intro t ht
    refine ⟨hP_sa t ht, fun x₀ ↦ ?_⟩
    obtain ⟨hu_m, hu_q, _, hx_eq⟩ :=
      closedLoopState_matches_lqrState A B R_inv P ht.1 ht.2 hP_cont x₀
    let x_cl := closedLoopState A S P ht.1 ht.2 hP_cont x₀
    let u_cl : ℝ → U := fun r ↦ -R_inv (B.adjoint (P r (x_cl r)))
    let x := lqrState A B ht.2 x₀ hu_m hu_q
    have hcos := lqr_completion_of_squares_on A B Q Q_f R R_inv hR_sa hR_inv hT
      hP_cont hP_sa hP_dre.2.2 ht.1 ht.2 x₀ hu_m hu_q
    have hv_zero : (∫ r in t..T,
        ⟪u_cl r + R_inv (B.adjoint (P r (x r))),
          R (u_cl r + R_inv (B.adjoint (P r (x r))))⟫_ℝ) = 0 := by
      refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIoc_of_le ht.2] at hr
      have hxr : x r = x_cl r := (hx_eq ⟨hr.1.le, hr.2⟩).symm
      have hv0 : u_cl r + R_inv (B.adjoint (P r (x r))) = 0 := by
        dsimp only [u_cl]; rw [hxr, neg_add_cancel]
      rw [hv0, map_zero, inner_zero_right]
    have hcost_nn : 0 ≤ lqrQuadraticCost Q_f Q R T t x u_cl := by
      dsimp only [lqrQuadraticCost]
      refine add_nonneg (hQf.2 _) (intervalIntegral.integral_nonneg ht.2 fun r _ ↦ ?_)
      exact add_nonneg (hQ.2 _) (by
        obtain ⟨μ, hμ, hRc⟩ := hR_coer
        exact (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _))
    dsimp only [S] at hcos
    rw [hcos, hv_zero, add_zero] at hcost_nn
    exact hcost_nn
  refine ⟨P, hP_dre, hP_psd, fun P' hP'_dre ↦ ?_⟩
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    (hP'_dre.1.norm)
  let M_u : ℝ := max (max M' M_clamp) 0
  have hMu_nn : 0 ≤ M_u := le_max_right _ _
  have hcar_u := clampedRiccatiField_caratheodory A S Q hMu_nn hT
  have hP_uncl : ∀ t ∈ Icc 0 T,
      P t = Q_f - ∫ s in t..T, clampedRiccatiField A S Q M_u (P s) := by
    intro t ht
    rw [hP_dre.2.2 t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs
    have hs_Icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hle : ‖P s‖ ≤ M_u :=
      (ht_star_all s hs_Icc).trans (le_trans (by rw [hMc_eq]; linarith)
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    dsimp only [clampedRiccatiField]
    rw [clampOp_eq_self hle, neg_neg]
  have hP'_uncl : ∀ t ∈ Icc 0 T,
      P' t = Q_f - ∫ s in t..T, clampedRiccatiField A S Q M_u (P' s) := by
    intro t ht
    rw [hP'_dre.2.2 t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs
    have hs_Icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hle : ‖P' s‖ ≤ M_u :=
      (hM' ⟨s, hs_Icc, rfl⟩).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    dsimp only [clampedRiccatiField]
    rw [clampOp_eq_self hle, neg_neg]
  intro t ht
  have h1 := hcar_u.eqOn_backwardSol_of_eq_sub_intervalIntegral hP_cont hP_uncl ht
  have h2 := hcar_u.eqOn_backwardSol_of_eq_sub_intervalIntegral hP'_dre.1 hP'_uncl ht
  exact h2.trans h1.symm

/-- **13.23–13.24 Finite-Horizon LQR Optimal Feedback Synthesis on Hilbert Spaces.**
On arbitrary complete real Hilbert spaces `H, U`, given the Differential Riccati solution `P` on
`[0, T]` (which exists uniquely and is PSD by `existsUnique_differentialRiccati`), for every
`t₀ ∈ [0, T]` and initial state `x₀ : H`, the closed-loop state trajectory `x*` and continuous
feedback control `u*(s) = -R_inv (B† P(s) x*(s))` satisfy:
1. `u*` is continuous on `[t₀, T]` (hence `L²`), and `x*` coincides with `lqrState` driven by `u*`;
2. `lqrQuadraticCost Q_f Q R T t₀ x* u* = ⟪x₀, P(t₀) x₀⟫_ℝ`;
3. For every `L²([t₀, T], U)` control `u` and driven state `x`,
   `⟪x₀, P(t₀) x₀⟫_ℝ ≤ lqrQuadraticCost Q_f Q R T t₀ x u`, with equality if and only if
   `u =ᵐ[volume.restrict (Icc t₀ T)] u*`. -/
@[main_result, folklore]
theorem lqr_finiteHorizon_optimal_control
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q Q_f : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U) {T t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ T) (x₀ : H)
    (hQ : IsPSD Q) (hQf : IsPSD Q_f)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    {P : ℝ → H →L[ℝ] H}
    (hP_dre : IsDifferentialRiccati A (B.comp (R_inv.comp B.adjoint)) Q Q_f T P) :
    let S := B.comp (R_inv.comp B.adjoint)
    let x_star := closedLoopState A S P ht0 htT hP_dre.1 x₀
    let u_star : ℝ → U := fun s ↦ -R_inv (B.adjoint (P s (x_star s)))
    ContinuousOn x_star (Icc t₀ T) ∧
    ContinuousOn u_star (Icc t₀ T) ∧
    (∃ (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc t₀ T)))
      (hu_sq : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Icc t₀ T)),
      EqOn x_star (lqrState A B htT x₀ hu_meas hu_sq) (Icc t₀ T)) ∧
    lqrQuadraticCost Q_f Q R T t₀ x_star u_star = ⟪x₀, P t₀ x₀⟫_ℝ ∧
    (∀ (u : ℝ → U) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ T)))
      (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc t₀ T)),
      let x := lqrState A B htT x₀ hu_meas hu_sq
      ⟪x₀, P t₀ x₀⟫_ℝ ≤ lqrQuadraticCost Q_f Q R T t₀ x u ∧
        (lqrQuadraticCost Q_f Q R T t₀ x u = ⟪x₀, P t₀ x₀⟫_ℝ ↔
          u =ᵐ[volume.restrict (Icc t₀ T)] u_star)) := by
  intro S x_star u_star
  have hT : 0 ≤ T := ht0.trans htT
  obtain ⟨P_ex, hPex_dre, hPex_psd, hPex_uniq⟩ :=
    existsUnique_differentialRiccati A B Q Q_f R R_inv hT hQ hQf hR_sa hR_coer hR_inv
  have hP_eq_ex : EqOn P P_ex (Icc 0 T) := hPex_uniq P hP_dre
  have hP_sa : ∀ t ∈ Icc 0 T, IsSelfAdjoint (P t) := fun t ht ↦ by
    rw [hP_eq_ex ht]; exact (hPex_psd t ht).1
  obtain ⟨hu_star_m, hu_star_q, hu_star_cont, hx_star_eq⟩ :=
    closedLoopState_matches_lqrState A B R_inv P ht0 htT hP_dre.1 x₀
  have hx_star_cont : ContinuousOn x_star (Icc t₀ T) :=
    (lqrState_continuousOn A B htT x₀ hu_star_m hu_star_q).congr
      (fun r hr ↦ hx_star_eq hr)
  have hstar_cost : lqrQuadraticCost Q_f Q R T t₀ x_star u_star = ⟪x₀, P t₀ x₀⟫_ℝ := by
    have hcos := lqr_completion_of_squares_on A B Q Q_f R R_inv hR_sa hR_inv hT
      hP_dre.1 hP_sa hP_dre.2.2 ht0 htT x₀ hu_star_m hu_star_q
    have hxT_eq : lqrState A B htT x₀ hu_star_m hu_star_q T = x_star T :=
      (hx_star_eq ⟨htT, le_rfl⟩).symm
    have hint_eq : (∫ s in t₀..T,
        (⟪lqrState A B htT x₀ hu_star_m hu_star_q s,
            Q (lqrState A B htT x₀ hu_star_m hu_star_q s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ)) =
        ∫ s in t₀..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le htT] at hs
      rw [← hx_star_eq ⟨hs.1.le, hs.2⟩]
    have hv_zero : (∫ s in t₀..T,
        ⟪u_star s + R_inv (B.adjoint (P s (lqrState A B htT x₀ hu_star_m hu_star_q s))),
          R (u_star s + R_inv (B.adjoint (P s (lqrState A B htT x₀ hu_star_m hu_star_q s))))⟫_ℝ) =
        0 := by
      refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIoc_of_le htT] at hs
      have hxs : lqrState A B htT x₀ hu_star_m hu_star_q s = x_star s :=
        (hx_star_eq ⟨hs.1.le, hs.2⟩).symm
      have hv0 : u_star s + R_inv (B.adjoint (P s (lqrState A B htT x₀ hu_star_m hu_star_q s))) =
          0 := by
        dsimp only [u_star]; rw [hxs, neg_add_cancel]
      rw [hv0, map_zero, inner_zero_right]
    dsimp only [lqrQuadraticCost] at hcos ⊢
    rw [← hxT_eq, ← hint_eq]
    rw [hcos, hv_zero, add_zero]
  refine ⟨hx_star_cont, hu_star_cont, ⟨hu_star_m, hu_star_q, hx_star_eq⟩, hstar_cost, ?_⟩
  intro u hu_meas hu_sq x
  have hcos := lqr_completion_of_squares_on A B Q Q_f R R_inv hR_sa hR_inv hT
    hP_dre.1 hP_sa hP_dre.2.2 ht0 htT x₀ hu_meas hu_sq
  let v : ℝ → U := fun s ↦ u s + R_inv (B.adjoint (P s (x s)))
  have hv_nn : ∀ s : ℝ, 0 ≤ ⟪v s, R (v s)⟫_ℝ := fun s ↦ by
    obtain ⟨μ, hμ, hRc⟩ := hR_coer
    exact (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc (v s))
  have hge : ⟪x₀, P t₀ x₀⟫_ℝ ≤ lqrQuadraticCost Q_f Q R T t₀ x u := by
    have hint_nn : 0 ≤ ∫ s in t₀..T, ⟪v s, R (v s)⟫_ℝ :=
      intervalIntegral.integral_nonneg htT fun s _ ↦ hv_nn s
    dsimp only [S] at hcos
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hint_zero : (∫ s in t₀..T, ⟪v s, R (v s)⟫_ℝ) = 0 := by
      dsimp only [S] at hcos
      linarith
    have hw_cont : ContinuousOn (fun s ↦ R_inv (B.adjoint (P s (x s)))) (Icc t₀ T) :=
      R_inv.continuous.comp_continuousOn
        (B.adjoint.continuous.comp_continuousOn
          (isBoundedBilinearMap_apply.continuous.comp_continuousOn
            ((hP_dre.1.mono (Icc_subset_Icc_left ht0)).prodMk
              (lqrState_continuousOn A B htT x₀ hu_meas hu_sq))))
    have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc t₀ T)) :=
      hu_meas.add (hw_cont.aestronglyMeasurable measurableSet_Icc)
    have hv_sq : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Icc t₀ T) := by
      have hw_sq : IntegrableOn (fun s ↦ ‖R_inv (B.adjoint (P s (x s)))‖ ^ 2) (Icc t₀ T) :=
        (hw_cont.norm.pow 2).integrableOn_Icc
      refine ((hu_sq.add hw_sq).const_mul 2).mono' (hv_meas.norm.pow 2) ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖v s‖ ≤ ‖u s‖ + ‖R_inv (B.adjoint (P s (x s)))‖ := norm_add_le _ _
      have hpow : ‖v s‖ ^ 2 ≤ (‖u s‖ + ‖R_inv (B.adjoint (P s (x s)))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq : 0 ≤ (‖u s‖ - ‖R_inv (B.adjoint (P s (x s)))‖) ^ 2 := sq_nonneg _
      have hsub := sub_sq ‖u s‖ ‖R_inv (B.adjoint (P s (x s)))‖
      have hadd := add_sq ‖u s‖ ‖R_inv (B.adjoint (P s (x s)))‖
      change _ ≤ 2 * (‖u s‖ ^ 2 + ‖R_inv (B.adjoint (P s (x s)))‖ ^ 2)
      linarith
    have hvR_ii : IntervalIntegrable (fun s ↦ ⟪v s, R (v s)⟫_ℝ) volume t₀ T := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
        ((hv_sq.const_mul ‖R‖).mono' ?_ ?_)
      · exact continuous_inner.comp_aestronglyMeasurable₂ hv_meas
          (R.continuous.comp_aestronglyMeasurable hv_meas)
      · filter_upwards with s
        rw [Real.norm_eq_abs]
        calc |⟪v s, R (v s)⟫_ℝ|
            ≤ ‖v s‖ * ‖R (v s)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖v s‖ * (‖R‖ * ‖v s‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
          _ = ‖R‖ * ‖v s‖ ^ 2 := by ring
    have hv_zero_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T), u s = -R_inv (B.adjoint (P s (x s))) := by
      rcases eq_or_lt_of_le htT with ht_eq | ht_lt
      · have hzero : volume.restrict (Icc t₀ T) = 0 :=
          Measure.restrict_eq_zero.mpr (by rw [ht_eq, Icc_self, Real.volume_singleton])
        simp [hzero]
      have hU_eq : Ioc t₀ T ∪ Ioc T t₀ = Ioc t₀ T := by
        rw [Ioc_eq_empty ht_lt.not_gt, union_empty]
      have hnn_ioc : ∀ᵐ s ∂volume.restrict (Ioc t₀ T ∪ Ioc T t₀), 0 ≤ ⟪v s, R (v s)⟫_ℝ := by
        rw [hU_eq]; exact Eventually.of_forall hv_nn
      have hzero_ioc := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn_ioc hvR_ii).mp
        hint_zero
      rw [hU_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hzero_ioc
      filter_upwards [hzero_ioc] with s hs_zero
      obtain ⟨μ, hμ, hRc⟩ := hR_coer
      have hnorm0 : ‖v s‖ = 0 := by
        by_contra hne
        have hv_pos : 0 < ‖v s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hpos : 0 < μ * ‖v s‖ ^ 2 := mul_pos hμ (pow_pos hv_pos 2)
        have hle := hRc (v s)
        rw [Pi.zero_apply] at hs_zero
        linarith
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm0)
    have hx_eq_xstar : EqOn x x_star (Icc t₀ T) := by
      have hx_cont := lqrState_continuousOn A B htT x₀ hu_meas hu_sq
      refine closedLoopState_eqOn_of_eq A S P ht0 htT
        (by simpa only [S] using hP_dre.1) x₀ hx_cont fun t ht ↦ ?_
      dsimp only [x]
      rw [lqrState_eq_add_intervalIntegral A B htT x₀ hu_meas hu_sq t ht]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      have h_ae_full : ∀ᵐ s ∂volume, s ∈ Icc t₀ T →
          u s = -R_inv (B.adjoint (P s (x s))) :=
        (ae_restrict_iff' measurableSet_Icc).mp hv_zero_ae
      filter_upwards [h_ae_full] with s hs hs_ioc
      have hs_mem : s ∈ Icc t₀ T := ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
      dsimp only [S]
      rw [hs hs_mem, map_neg, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, add_zero, sub_eq_add_neg]
      dsimp only [x]
      rfl
    filter_upwards [hv_zero_ae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    dsimp only [u_star]
    rw [hs, hx_eq_xstar hs_mem]
  · intro hu_ae
    have hx_eq_xstar : EqOn x x_star (Icc t₀ T) := by
      have hcar_star := lqrState_caratheodory A B htT hu_star_m hu_star_q
      have hx_cont := lqrState_continuousOn A B htT x₀ hu_meas hu_sq
      have hx_sol_star : ∀ t ∈ Icc t₀ T,
          x t = x₀ + ∫ s in t₀..t, (A (x s) + B (u_star s)) := by
        intro t ht
        dsimp only [x]
        rw [lqrState_eq_add_intervalIntegral A B htT x₀ hu_meas hu_sq t ht]
        congr 1
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht.1]
        have h_ae_full : ∀ᵐ s ∂volume, s ∈ Icc t₀ T → u s = u_star s :=
          (ae_restrict_iff' measurableSet_Icc).mp hu_ae
        filter_upwards [h_ae_full] with s hs hs_ioc
        rw [hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩]
      intro t ht
      have h1 := hcar_star.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_sol_star ht
      exact h1.trans (hx_star_eq ht).symm
    have hcost_eq : lqrQuadraticCost Q_f Q R T t₀ x u =
        lqrQuadraticCost Q_f Q R T t₀ x_star u_star := by
      dsimp only [lqrQuadraticCost]
      rw [hx_eq_xstar ⟨htT, le_rfl⟩]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le htT]
      have h_ae_full : ∀ᵐ s ∂volume, s ∈ Icc t₀ T → u s = u_star s :=
        (ae_restrict_iff' measurableSet_Icc).mp hu_ae
      filter_upwards [h_ae_full] with s hs hs_ioc
      rw [hx_eq_xstar ⟨hs_ioc.1.le, hs_ioc.2⟩, hs ⟨hs_ioc.1.le, hs_ioc.2⟩]
    rw [hcost_eq, hstar_cost]

end FiniteHorizonLQR

end OptimalControl
end OptimizationDynamics

