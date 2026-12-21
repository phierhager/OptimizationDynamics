/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Controllability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OptimizationDynamics.Meta.Provenance

/-!
# Schur and Hurwitz stability and Lyapunov equations

Formalizes discrete-time Schur stability, continuous-time Hurwitz stability (reusing
`IsHurwitz` from `OptimizationDynamics.OptimalControl.Controllability`), their exact
Hilbert-space Lyapunov equation equivalences, unique solutions to general Lyapunov
equations, and the infinite-dimensional Cayley (bilinear) transform equivalence:

- **`25.03` Schur and Hurwitz stability**: adjoint invariance, eigenvalue bounds,
  discretization equivalence (`exp (h • A)` is Schur iff `A` is Hurwitz), and the exact
  bilinear Cayley transform equivalence between `IsHurwitz A` and `IsSchur A_d`.
- **`25.04` Discrete and continuous Lyapunov equations**: exact Hilbert-space Schur
  Lyapunov stability iff, unique PSD-preserving solution of the discrete Lyapunov equation
  `A† P A - P = -Q`, and unique PSD-preserving solution of the continuous Lyapunov equation
  `A† P + P A = -Q`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma adjoint_pow_eq (A : H →L[ℝ] H) (k : ℕ) : A.adjoint ^ k = (A ^ k).adjoint := by
  induction k with
  | zero =>
    change (1 : H →L[ℝ] H) = star (1 : H →L[ℝ] H)
    rw [star_one]
  | succ k ih =>
    rw [pow_succ', ih, pow_succ]
    exact (ContinuousLinearMap.adjoint_comp (A ^ k) A).symm

private noncomputable def adjointCLM : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).toLinearMap.mkContinuous 1
    fun T ↦ by simp [ContinuousLinearMap.adjoint.norm_map]

@[simp]
private lemma adjointCLM_apply (T : H →L[ℝ] H) : adjointCLM T = T.adjoint := rfl

/-- Discrete-time exponential (Schur) stability of a bounded operator `A : H →L[ℝ] H`:
`‖A^k‖ ≤ M * r^k` for all `k : ℕ` with `M > 0` and `0 < r < 1`. -/
def IsSchur (A : H →L[ℝ] H) : Prop :=
  ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ M * r ^ k

/-- **Adjoint invariance of Schur stability (`25.03`, `[khalil2002]`).**
On any complete real Hilbert space `H`, `IsSchur A.adjoint ↔ IsSchur A`.
This differs from `[khalil2002]` by working on arbitrary real Hilbert spaces `H`. -/
@[main_result, cite khalil2002 "Chapter 4, Adjoint invariance of discrete stability"
    (relation := adapted)]
theorem is_schur_adjoint_iff (A : H →L[ℝ] H) : IsSchur A.adjoint ↔ IsSchur A := by
  have hnorm : ∀ k : ℕ, ‖A.adjoint ^ k‖ = ‖A ^ k‖ := fun k ↦ by
    rw [adjoint_pow_eq A k, ContinuousLinearMap.adjoint.norm_map]
  simp only [IsSchur, hnorm]

/-- **Discrete-time Lyapunov stability equivalence (`25.04`, `[khalil2002]`).**
A bounded operator `A : H →L[ℝ] H` on a complete real Hilbert space `H` is Schur stable
(`IsSchur A`) if and only if there exists a coercive self-adjoint operator `P : H →L[ℝ] H`
solving the discrete-time Lyapunov equation `A† ∘ P ∘ A - P = -1`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces `H`
via the converging operator Gramian series `P = ∑' k, (A†)^k * A^k`. -/
@[main_result, cite khalil2002 "Theorem 4.6 (Discrete-time Lyapunov equation)"
    (relation := adapted)]
theorem schur_lyapunov_stability_iff (A : H →L[ℝ] H) :
    IsSchur A ↔ ∃ P : H →L[ℝ] H, IsSelfAdjoint P ∧
      (∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) ∧
      A.adjoint.comp (P.comp A) - P = -1 := by
  constructor
  · rintro ⟨M, r, hM, hr0, hr1, hbd⟩
    let φ : ℕ → H →L[ℝ] H := fun k ↦ (A.adjoint ^ k) * (A ^ k)
    have hpow_adj : ∀ k : ℕ, A.adjoint ^ k = (A ^ k).adjoint := adjoint_pow_eq A
    have hφ_bd : ∀ k : ℕ, ‖φ k‖ ≤ M ^ 2 * (r ^ 2) ^ k := fun k ↦ by
      calc ‖φ k‖
          ≤ ‖A.adjoint ^ k‖ * ‖A ^ k‖ := norm_mul_le _ _
        _ = ‖A ^ k‖ ^ 2 := by rw [hpow_adj k, ContinuousLinearMap.adjoint.norm_map, sq]
        _ ≤ (M * r ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2
        _ = M ^ 2 * (r ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    have hsum : Summable φ :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left (M ^ 2)) hφ_bd
    let P : H →L[ℝ] H := ∑' k : ℕ, φ k
    have hP_sa : IsSelfAdjoint P := by
      have hterm : ∀ k : ℕ, (φ k).adjoint = φ k := fun k ↦ by
        dsimp only [φ]
        rw [hpow_adj k]
        change ((A ^ k).adjoint.comp (A ^ k)).adjoint = (A ^ k).adjoint.comp (A ^ k)
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      change adjointCLM P = P
      exact (adjointCLM.map_tsum hsum).trans (tsum_congr hterm)
    have hP_coer : ∀ x : H, 1 * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ := fun x ↦ by
      let ev : (H →L[ℝ] H) →L[ℝ] ℝ :=
        (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
      have hhas : HasSum (fun k : ℕ ↦ ev (φ k)) (ev P) :=
        hsum.hasSum.map ev ev.continuous
      have hsum_ev : Summable (fun k : ℕ ↦ ⟪x, φ k x⟫_ℝ) := hhas.summable
      have hP_eq : ⟪x, P x⟫_ℝ = ∑' k : ℕ, ⟪x, φ k x⟫_ℝ := hhas.tsum_eq.symm
      rw [hP_eq, one_mul]
      have hnn : ∀ k : ℕ, 0 ≤ ⟪x, φ k x⟫_ℝ := fun k ↦ by
        dsimp only [φ]
        rw [hpow_adj k]
        change 0 ≤ ⟪x, (A ^ k).adjoint ((A ^ k) x)⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      have h0 : ⟪x, φ 0 x⟫_ℝ = ‖x‖ ^ 2 := by
        simp [φ, one_apply_eq_self]
      rw [← h0]
      exact hsum_ev.le_tsum 0 fun k _ ↦ hnn k
    have hlyap : A.adjoint.comp (P.comp A) - P = -1 := by
      let conjOp : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
        (ContinuousLinearMap.compL ℝ H H H A.adjoint).comp
          ((ContinuousLinearMap.compL ℝ H H H).flip A)
      have hmap : A.adjoint.comp (P.comp A) = ∑' k : ℕ, φ (k + 1) := by
        have h1 : A.adjoint.comp (P.comp A) = conjOp P := rfl
        rw [h1, conjOp.map_tsum hsum]
        refine tsum_congr fun k ↦ ?_
        change A.adjoint * (φ k * A) = φ (k + 1)
        dsimp only [φ]
        rw [pow_succ', pow_succ]
        simp only [mul_assoc]
      rw [hmap, show P = ∑' k, φ k from rfl, hsum.tsum_eq_zero_add]
      have hφ0 : φ 0 = 1 := by simp [φ]
      rw [hφ0]
      abel
    exact ⟨P, hP_sa, ⟨1, zero_lt_one, hP_coer⟩, hlyap⟩
  · rintro ⟨P, hP_sa, ⟨c, hc, hcoer⟩, hlyap⟩
    by_cases hsub : Subsingleton H
    · refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun k ↦ ?_⟩
      have h0 : A ^ k = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; positivity
    have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : ‖P‖ = 0 := le_antisymm hle (norm_nonneg P)
      have hPeq : P = 0 := norm_eq_zero.mp hP0
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have h1 := hcoer x
      rw [hPeq, zero_apply, inner_zero_right] at h1
      exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    have hP_le : ∀ x : H, ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 := fun x ↦
      calc ⟪x, P x⟫_ℝ
          ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _)
        _ = ‖P‖ * ‖x‖ ^ 2 := by ring
    let θ : ℝ := 1 - ‖P‖⁻¹
    have hθ_lt : θ < 1 := by dsimp [θ]; linarith [inv_pos.mpr hP_pos]
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]
      by_contra hneg; push Not at hneg
      have hlt : ‖P‖ < 1 := (one_lt_inv₀ hP_pos).mp (by linarith)
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hl := congrArg (fun T : H →L[ℝ] H ↦ ⟪x, T x⟫_ℝ) hlyap
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        neg_apply, one_apply_eq_self, inner_sub_right,
        inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq] at hl
      have hnn : 0 ≤ ⟪A x, P (A x)⟫_ℝ := (by positivity : 0 ≤ c * ‖A x‖ ^ 2).trans (hcoer _)
      have hle_x := hP_le x
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      nlinarith
    have hstep : ∀ x : H, ⟪A x, P (A x)⟫_ℝ ≤ θ * ⟪x, P x⟫_ℝ := fun x ↦ by
      have hl := congrArg (fun T : H →L[ℝ] H ↦ ⟪x, T x⟫_ℝ) hlyap
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        neg_apply, one_apply_eq_self, inner_sub_right,
        inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq] at hl
      have h1 : ‖P‖⁻¹ * ⟪x, P x⟫_ℝ ≤ ‖x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hP_le x) (inv_pos.mpr hP_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul] at this
      dsimp [θ]; linarith
    have hiter : ∀ (k : ℕ) (x : H), ⟪(A ^ k) x, P ((A ^ k) x)⟫_ℝ ≤ θ ^ k * ⟪x, P x⟫_ℝ := by
      intro k x
      induction k with
      | zero => simp [one_apply_eq_self]
      | succ k ih =>
        have hp : (A ^ (k + 1)) x = A ((A ^ k) x) := by rw [pow_succ']; rfl
        rw [hp]
        calc ⟪A ((A ^ k) x), P (A ((A ^ k) x))⟫_ℝ
            ≤ θ * ⟪(A ^ k) x, P ((A ^ k) x)⟫_ℝ := hstep _
          _ ≤ θ * (θ ^ k * ⟪x, P x⟫_ℝ) := mul_le_mul_of_nonneg_left ih hθ_nn
          _ = θ ^ (k + 1) * ⟪x, P x⟫_ℝ := by rw [pow_succ']; ring
    let r : ℝ := Real.sqrt (max θ (1 / 4))
    have hr0 : 0 < r := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hr1 : r < 1 := by
      have hm : max θ (1 / 4) < 1 := max_lt hθ_lt (by norm_num)
      exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hm)
    let M : ℝ := Real.sqrt (‖P‖ / c) + 1
    refine ⟨M, r, by positivity, hr0, hr1, fun k ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq_bd : ‖(A ^ k) x‖ ^ 2 ≤ (‖P‖ / c) * (r ^ k) ^ 2 * ‖x‖ ^ 2 := by
      have h1 : c * ‖(A ^ k) x‖ ^ 2 ≤ (max θ (1 / 4)) ^ k * (‖P‖ * ‖x‖ ^ 2) := by
        calc c * ‖(A ^ k) x‖ ^ 2
            ≤ ⟪(A ^ k) x, P ((A ^ k) x)⟫_ℝ := hcoer _
          _ ≤ θ ^ k * ⟪x, P x⟫_ℝ := hiter k x
          _ ≤ (max θ (1 / 4)) ^ k * (‖P‖ * ‖x‖ ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hθ_nn (le_max_left _ _) k) (hP_le x)
                ((by positivity : 0 ≤ c * ‖x‖ ^ 2).trans (hcoer x))
                (pow_nonneg (le_trans (by norm_num) (le_max_right _ _)) k)
      have hr_sq : (r ^ k) ^ 2 = (max θ (1 / 4)) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt
          (le_trans (by norm_num) (le_max_right _ _))]
      rw [hr_sq]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
      linarith [h2, show c⁻¹ * ((max θ (1 / 4)) ^ k * (‖P‖ * ‖x‖ ^ 2)) =
        (‖P‖ / c) * (max θ (1 / 4)) ^ k * ‖x‖ ^ 2 by ring]
    have hlin : ‖(A ^ k) x‖ ≤ Real.sqrt (‖P‖ / c) * r ^ k * ‖x‖ := by
      have hrhs : (Real.sqrt (‖P‖ / c) * r ^ k * ‖x‖) ^ 2 =
          (‖P‖ / c) * (r ^ k) ^ 2 * ‖x‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
      exact le_of_sq_le_sq (by rw [hrhs]; exact hsq_bd) (by positivity)
    exact hlin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (pow_nonneg hr0.le k))
      (norm_nonneg x))

/-- **Unique PSD-preserving solution of the discrete Lyapunov equation (`25.04`,
`[zhou1996]`).**
For any Schur-stable `A : H →L[ℝ] H` and any bounded operator `Q : H →L[ℝ] H`,
the discrete Lyapunov equation `A† ∘ P ∘ A - P = -Q` admits a unique bounded solution
`P = ∑' k : ℕ, (A†)^k * Q * A^k`. Moreover, `Q` self-adjoint implies `P` self-adjoint,
and `Q ≥ 0` (`∀ x, 0 ≤ ⟪x, Q x⟫`) implies `P ≥ 0`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite zhou1996 "Lemma 3.18 (Discrete Lyapunov equation uniqueness)"
    (relation := adapted)]
theorem discrete_lyapunov_unique_solution {A : H →L[ℝ] H} (hA : IsSchur A) (Q : H →L[ℝ] H) :
    ∃! P : H →L[ℝ] H, A.adjoint.comp (P.comp A) - P = -Q ∧
      (IsSelfAdjoint Q → IsSelfAdjoint P) ∧
      ((∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) → ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ) := by
  obtain ⟨M, r, hM, hr0, hr1, hbd⟩ := hA
  let φ : ℕ → H →L[ℝ] H := fun k ↦ (A.adjoint ^ k) * Q * (A ^ k)
  have hpow_adj : ∀ k : ℕ, A.adjoint ^ k = (A ^ k).adjoint := adjoint_pow_eq A
  have hφ_bd : ∀ k : ℕ, ‖φ k‖ ≤ (M ^ 2 * ‖Q‖) * (r ^ 2) ^ k := fun k ↦ by
    calc ‖φ k‖
        ≤ ‖A.adjoint ^ k * Q‖ * ‖A ^ k‖ := norm_mul_le _ _
      _ ≤ (‖A.adjoint ^ k‖ * ‖Q‖) * ‖A ^ k‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖Q‖ * ‖A ^ k‖ ^ 2 := by
            rw [hpow_adj k, ContinuousLinearMap.adjoint.norm_map]; ring
      _ ≤ ‖Q‖ * (M * r ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2) (norm_nonneg Q)
      _ = (M ^ 2 * ‖Q‖) * (r ^ 2) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
  have hsum : Summable φ :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left (M ^ 2 * ‖Q‖))
      hφ_bd
  let P : H →L[ℝ] H := ∑' k : ℕ, φ k
  let conjOp : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H H H A.adjoint).comp
      ((ContinuousLinearMap.compL ℝ H H H).flip A)
  have hP_eq : A.adjoint.comp (P.comp A) - P = -Q := by
    have hmap : A.adjoint.comp (P.comp A) = ∑' k : ℕ, φ (k + 1) := by
      change conjOp P = ∑' k : ℕ, φ (k + 1)
      rw [conjOp.map_tsum hsum]
      refine tsum_congr fun k ↦ ?_
      change A.adjoint * (φ k * A) = φ (k + 1)
      dsimp only [φ]
      rw [pow_succ', pow_succ]
      simp only [mul_assoc]
    rw [hmap, show P = ∑' k, φ k from rfl, hsum.tsum_eq_zero_add]
    have hφ0 : φ 0 = Q := by simp [φ]
    rw [hφ0]; abel
  have hP_sa : IsSelfAdjoint Q → IsSelfAdjoint P := fun hQ ↦ by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    change adjointCLM P = P
    refine (adjointCLM.map_tsum hsum).trans (tsum_congr fun k ↦ ?_)
    dsimp only [adjointCLM, φ]
    rw [hpow_adj k]
    change ((A ^ k).adjoint.comp (Q.comp (A ^ k))).adjoint =
      (A ^ k).adjoint.comp (Q.comp (A ^ k))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, show Q.adjoint = Q from hQ]
    rfl
  have hP_psd : (∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) → ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ := fun hQ x ↦ by
    let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
    have hpe : ⟪x, P x⟫_ℝ = ∑' k : ℕ, ⟪x, φ k x⟫_ℝ :=
      (hsum.hasSum.map ev ev.continuous).tsum_eq.symm
    rw [hpe]
    refine tsum_nonneg fun k ↦ ?_
    dsimp only [φ]; rw [hpow_adj k]
    change 0 ≤ ⟪x, (A ^ k).adjoint (Q ((A ^ k) x))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hQ _
  refine ⟨P, ⟨hP_eq, hP_sa, hP_psd⟩, fun P' hP' ↦ ?_⟩
  let D : H →L[ℝ] H := P' - P
  have hD_eq : A.adjoint.comp (D.comp A) = D := by
    have h1 := hP'.1
    have : A.adjoint.comp (D.comp A) - D =
        (A.adjoint.comp (P'.comp A) - P') - (A.adjoint.comp (P.comp A) - P) := by
      ext x; simp [D, ContinuousLinearMap.comp_apply]; abel
    rw [h1, hP_eq, sub_self] at this
    exact sub_eq_zero.mp this
  have hD_iter : ∀ k : ℕ, D = (A.adjoint ^ k) * D * (A ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc D = A.adjoint.comp (D.comp A) := hD_eq.symm
        _ = A.adjoint * (((A.adjoint ^ k) * D * (A ^ k)) * A) := by
              conv_lhs => rw [ih]
              rfl
        _ = (A.adjoint ^ (k + 1)) * D * (A ^ (k + 1)) := by
              rw [pow_succ', pow_succ]
              simp only [mul_assoc]
  have hD_zero : ‖D‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg D)
    have hbound : ∀ k : ℕ, ‖D‖ ≤ (M ^ 2 * ‖D‖) * (r ^ 2) ^ k := fun k ↦ by
      conv_lhs => rw [hD_iter k]
      calc ‖A.adjoint ^ k * D * A ^ k‖
          ≤ (‖A.adjoint ^ k‖ * ‖D‖) * ‖A ^ k‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖D‖ * ‖A ^ k‖ ^ 2 := by
              rw [hpow_adj k, ContinuousLinearMap.adjoint.norm_map]; ring
        _ ≤ ‖D‖ * (M * r ^ k) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2)
                (norm_nonneg D)
        _ = (M ^ 2 * ‖D‖) * (r ^ 2) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
    have hlim : Tendsto (fun k : ℕ ↦ (M ^ 2 * ‖D‖) * (r ^ 2) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)).const_mul
          (M ^ 2 * ‖D‖)
    exact ge_of_tendsto' hlim hbound
  exact sub_eq_zero.mp (norm_eq_zero.mp hD_zero)

/-- **Unique PSD-preserving solution of the continuous Lyapunov equation (`25.04`,
`[zhou1996]`).**
For any Hurwitz-stable `A : H →L[ℝ] H` and any bounded operator `Q : H →L[ℝ] H`,
the continuous Lyapunov equation `A† ∘ P + P ∘ A = -Q` admits a unique bounded solution
`P = ∫ t in Ioi 0, exp (t • A†) * Q * exp (t • A)`. Moreover, `Q` self-adjoint implies `P`
self-adjoint, and `Q ≥ 0` implies `P ≥ 0`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite zhou1996 "Lemma 3.18 (Continuous Lyapunov equation uniqueness)"
    (relation := adapted)]
theorem continuous_lyapunov_unique_solution {A : H →L[ℝ] H} (hA : IsHurwitz A) (Q : H →L[ℝ] H) :
    ∃! P : H →L[ℝ] H, A.adjoint.comp P + P.comp A = -Q ∧
      (IsSelfAdjoint Q → IsSelfAdjoint P) ∧
      ((∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) → ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ) := by
  obtain ⟨M, α, hM, hα, hbd⟩ := hA
  let φ : ℝ → H →L[ℝ] H := fun t ↦
    NormedSpace.exp (t • A.adjoint) * Q * NormedSpace.exp (t • A)
  have hφ_cont : Continuous φ :=
    ((continuous_exp_smul A.adjoint).mul continuous_const).mul (continuous_exp_smul A)
  have hφ_bd : ∀ t ≥ 0, ‖φ t‖ ≤ (M ^ 2 * ‖Q‖) * Real.exp (-2 * α * t) := fun t ht ↦ by
    have h1 : ‖NormedSpace.exp (t • A.adjoint)‖ = ‖NormedSpace.exp (t • A)‖ := by
      rw [← exp_smul_adjoint A t, ContinuousLinearMap.adjoint.norm_map]
    calc ‖φ t‖
        ≤ (‖NormedSpace.exp (t • A.adjoint)‖ * ‖Q‖) * ‖NormedSpace.exp (t • A)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖Q‖ * ‖NormedSpace.exp (t • A)‖ ^ 2 := by rw [h1]; ring
      _ ≤ ‖Q‖ * (M * Real.exp (-α * t)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd t ht) 2)
              (norm_nonneg Q)
      _ = (M ^ 2 * ‖Q‖) * Real.exp (-2 * α * t) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hφ_int : IntegrableOn φ (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -2 * α < 0) 0).const_mul (M ^ 2 * ‖Q‖)).mono'
      hφ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hφ_bd t ht.le
  let P : H →L[ℝ] H := ∫ t in Ioi (0 : ℝ), φ t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (A.adjoint.comp (φ t) + (φ t).comp A) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A.adjoint))
        (A.adjoint * NormedSpace.exp (t • A.adjoint)) t :=
      hasDerivAt_exp_smul_left A.adjoint t
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (NormedSpace.exp (t • A) * A) t :=
      hasDerivAt_exp_smul A t
    have h1q : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A.adjoint) * Q)
        (A.adjoint * NormedSpace.exp (t • A.adjoint) * Q) t :=
      h1.mul_const Q
    have hprod := h1q.mul h2
    convert hprod using 1
    ext x
    simp [φ, add_apply, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hup : Tendsto (fun t : ℝ ↦ (M ^ 2 * ‖Q‖) * Real.exp (-2 * α * t)) atTop (𝓝 0) := by
      have hb : Tendsto (fun t : ℝ ↦ -2 * α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hb).const_mul (M ^ 2 * ‖Q‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hφ_bd t ht) hup
  have hP_eq : A.adjoint.comp P + P.comp A = -Q := by
    let lyapOp : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
      ContinuousLinearMap.compL ℝ H H H A.adjoint +
        (ContinuousLinearMap.compL ℝ H H H).flip A
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := φ) (f' := fun t : ℝ ↦ lyapOp (φ t))
      (fun t _ ↦ hφ_deriv t)
      (lyapOp.integrable_comp hφ_int)
      hφ_lim
    rw [lyapOp.integral_comp_comm hφ_int] at hftc
    have hφ0 : φ 0 = Q := by simp [φ]
    rw [hφ0, zero_sub] at hftc
    exact hftc
  have hP_sa : IsSelfAdjoint Q → IsSelfAdjoint P := fun hQ ↦ by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    rw [show P = ∫ t in Ioi (0 : ℝ), φ t from rfl]
    change adjointCLM (∫ t in Ioi (0 : ℝ), φ t) = ∫ t in Ioi (0 : ℝ), φ t
    rw [← adjointCLM.integral_comp_comm hφ_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [φ]
    rw [adjointCLM_apply, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, exp_smul_adjoint, exp_smul_adjoint,
      ContinuousLinearMap.adjoint_adjoint, show Q.adjoint = Q from hQ, mul_assoc]
  have hP_psd : (∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) → ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ := fun hQ x ↦ by
    let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
    have hpe : ⟪x, P x⟫_ℝ = ∫ t in Ioi (0 : ℝ), ⟪x, φ t x⟫_ℝ := by
      simpa [ev, P] using (ev.integral_comp_comm hφ_int).symm
    rw [hpe]
    refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [φ]
    change 0 ≤ ⟪x, NormedSpace.exp (t • A.adjoint) (Q (NormedSpace.exp (t • A) x))⟫_ℝ
    rw [← exp_smul_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact hQ _
  refine ⟨P, ⟨hP_eq, hP_sa, hP_psd⟩, fun P' hP' ↦ ?_⟩
  let D : H →L[ℝ] H := P' - P
  have hD_eq : A.adjoint.comp D + D.comp A = 0 := by
    have : A.adjoint.comp D + D.comp A =
        (A.adjoint.comp P' + P'.comp A) - (A.adjoint.comp P + P.comp A) := by
      ext x; simp [D, ContinuousLinearMap.comp_apply]; abel
    rw [hP'.1, hP_eq, sub_self] at this
    exact this
  let ψ : ℝ → H →L[ℝ] H := fun t ↦
    NormedSpace.exp (t • A.adjoint) * D * NormedSpace.exp (t • A)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A.adjoint) * D)
        (NormedSpace.exp (t • A.adjoint) * A.adjoint * D) t :=
      (hasDerivAt_exp_smul A.adjoint t).mul_const D
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (A * NormedSpace.exp (t • A)) t :=
      hasDerivAt_exp_smul_left A t
    have hprod := h1.mul h2
    convert hprod using 1
    have hsum : NormedSpace.exp (t • A.adjoint) * (A.adjoint.comp D + D.comp A) *
        NormedSpace.exp (t • A) = 0 := by rw [hD_eq]; simp
    ext x
    have hx := congrArg (fun T : H →L[ℝ] H ↦ T x) hsum
    simp only [zero_apply, mul_apply_eq_comp,
      add_apply, ContinuousLinearMap.comp_apply, map_add] at hx ⊢
    exact hx.symm
  have hψ_const : ∀ t : ℝ, ψ t = D := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero (fun r ↦ (hψ_deriv r).differentiableAt)
      (fun r ↦ (hψ_deriv r).deriv) t 0
    simpa [ψ] using hc
  have hD_zero : ‖D‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg D)
    have hbd_D : ∀ t ≥ 0, ‖D‖ ≤ (M ^ 2 * ‖D‖) * Real.exp (-2 * α * t) := fun t ht ↦ by
      conv_lhs => rw [← hψ_const t]
      have h1 : ‖NormedSpace.exp (t • A.adjoint)‖ = ‖NormedSpace.exp (t • A)‖ := by
        rw [← exp_smul_adjoint A t, ContinuousLinearMap.adjoint.norm_map]
      calc ‖ψ t‖
          ≤ (‖NormedSpace.exp (t • A.adjoint)‖ * ‖D‖) * ‖NormedSpace.exp (t • A)‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖D‖ * ‖NormedSpace.exp (t • A)‖ ^ 2 := by rw [h1]; ring
        _ ≤ ‖D‖ * (M * Real.exp (-α * t)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd t ht) 2)
                (norm_nonneg D)
        _ = (M ^ 2 * ‖D‖) * Real.exp (-2 * α * t) := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hlim : Tendsto (fun t : ℝ ↦ (M ^ 2 * ‖D‖) * Real.exp (-2 * α * t)) atTop (𝓝 0) := by
      have hb : Tendsto (fun t : ℝ ↦ -2 * α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hb).const_mul (M ^ 2 * ‖D‖)
    exact ge_of_tendsto hlim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd_D t ht)
  exact sub_eq_zero.mp (norm_eq_zero.mp hD_zero)

/-- **Bilinear (Cayley) transform equivalence between Hurwitz and Schur stability (`25.03`,
`[khalil2002]`).**
For any `A : H →L[ℝ] H`, `α > 0`, and two-sided resolvent `R = (α • 1 - A)⁻¹` on an arbitrary
complete real Hilbert space `H`, `A` is Hurwitz-stable if and only if its Cayley transform
`A_d = (α • 1 + A) ∘ R` is Schur-stable.
This differs from `[khalil2002]` by proving the equivalence via operator Lyapunov identities
without finite dimension or determinants. -/
@[main_result, cite khalil2002 "Chapter 4, Bilinear transform Hurwitz-Schur equivalence"
    (relation := adapted)]
theorem hurwitz_iff_cayley_schur {A R : H →L[ℝ] H} {α : ℝ} (hα : 0 < α)
    (hRl : (α • (1 : H →L[ℝ] H) - A) * R = 1)
    (hRr : R * (α • (1 : H →L[ℝ] H) - A) = 1) :
    IsHurwitz A ↔ IsSchur ((α • (1 : H →L[ℝ] H) + A).comp R) := by
  by_cases hsub : Subsingleton H
  · constructor
    · intro _
      refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun k ↦ ?_⟩
      have h0 : ((α • (1 : H →L[ℝ] H) + A).comp R) ^ k = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; positivity
    · intro _
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
      have h0 : NormedSpace.exp (t • A) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; positivity
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  have _ : Nontrivial (H →L[ℝ] H) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine ⟨1, 0, fun h ↦ hx ?_⟩
    have := congrArg (fun T : H →L[ℝ] H ↦ T x) h
    simpa [one_apply_eq_self] using this
  let S : H →L[ℝ] H := α • (1 : H →L[ℝ] H) - A
  let Ad : H →L[ℝ] H := (α • (1 : H →L[ℝ] H) + A).comp R
  -- Key algebraic identity: for every `P` and `x`, letting `y = R x`,
  -- `⟪Ad x, P (Ad x)⟫ - ⟪x, P x⟫ = 2 α * (⟪A y, P y⟫ + ⟪y, P (A y)⟫)`.
  have hid (P : H →L[ℝ] H) (hsa : IsSelfAdjoint P) (x : H) :
      ⟪Ad x, P (Ad x)⟫_ℝ - ⟪x, P x⟫_ℝ =
        2 * α * ⟪R x, (A.adjoint.comp P + P.comp A) (R x)⟫_ℝ := by
    let y : H := R x
    have hx : x = α • y - A y := by
      have := congrArg (fun T : H →L[ℝ] H ↦ T x) hRl
      simpa [S, y, mul_apply_eq_comp, one_apply_eq_self] using this.symm
    have hAd : Ad x = α • y + A y := by
      simp [Ad, y, ContinuousLinearMap.comp_apply]
    have hsym : ⟪A y, P y⟫_ℝ = ⟪y, P (A y)⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P (A y) y
      rw [show P.adjoint = P from hsa] at this
      rw [real_inner_comm (P (A y)) y, ← this, real_inner_comm]
    change ⟪Ad x, P (Ad x)⟫_ℝ - ⟪x, P x⟫_ℝ =
      2 * α * ⟪y, (A.adjoint.comp P + P.comp A) y⟫_ℝ
    rw [hAd, hx]
    simp only [inner_add_left, inner_sub_left, map_add, map_sub, inner_add_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, map_smul]
    ring
  rw [lyapunov_stability_iff, schur_lyapunov_stability_iff]
  constructor
  · rintro ⟨P, hsa, ⟨c, hc, hcoer⟩, hlyap⟩
    have hSR_bound : ∀ x : H, ‖x‖ ≤ ‖S‖ * ‖R x‖ := fun x ↦ by
      have hx : S (R x) = x := by
        have := congrArg (fun T : H →L[ℝ] H ↦ T x) hRl
        simpa [S, mul_apply_eq_comp, one_apply_eq_self] using this
      calc ‖x‖ = ‖S (R x)‖ := by rw [hx]
        _ ≤ ‖S‖ * ‖R x‖ := S.le_opNorm (R x)
    have hS_pos : 0 < ‖S‖ := by
      by_contra hle; push Not at hle
      have hS0 : S = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg S))
      have h10 : (1 : H →L[ℝ] H) = 0 := by
        calc (1 : H →L[ℝ] H) = S * R := hRl.symm
          _ = 0 := by rw [hS0, zero_mul]
      exact one_ne_zero h10
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      have h10 : (1 : H →L[ℝ] H) = 0 := by
        have := hlyap; simp [hP0] at this
      exact one_ne_zero h10
    let θ : ℝ := 1 - 2 * α / (‖P‖ * ‖S‖ ^ 2)
    have hstep : ∀ x : H, ⟪Ad x, P (Ad x)⟫_ℝ ≤ θ * ⟪x, P x⟫_ℝ := fun x ↦ by
      have h1 := hid P hsa x
      rw [hlyap, neg_apply, one_apply_eq_self,
        inner_neg_right, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖x‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖R x‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) (hSR_bound x) 2
      have h3 : ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg x)
          linarith [this])
      have h4 : ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖S‖ ^ 2 * ‖R x‖ ^ 2 := by
        nlinarith [norm_nonneg P]
      have h5 : (2 * α / (‖P‖ * ‖S‖ ^ 2)) * ⟪x, P x⟫_ℝ ≤ 2 * α * ‖R x‖ ^ 2 := by
        have hd : 0 < ‖P‖ * ‖S‖ ^ 2 := mul_pos hP_pos (sq_pos_of_pos hS_pos)
        rw [div_mul_eq_mul_div, div_le_iff₀ hd]
        nlinarith [hα]
      dsimp [θ]; linarith
    -- Show `IsSchur Ad`, then apply `schur_lyapunov_stability_iff`!
    have hschur : IsSchur Ad := by
      have hθ_lt : θ < 1 := by
        dsimp [θ]
        linarith [div_pos (by linarith : 0 < 2 * α) (mul_pos hP_pos (sq_pos_of_pos hS_pos))]
      let r : ℝ := Real.sqrt (max θ (1 / 4))
      have hr0 : 0 < r := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr
        (by simpa using max_lt hθ_lt (by norm_num))
      refine ⟨Real.sqrt (‖P‖ / c) + 1, r, by positivity, hr0, hr1, fun k ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hiter : ∀ m : ℕ, ⟪(Ad ^ m) x, P ((Ad ^ m) x)⟫_ℝ ≤
          (max θ (1 / 4)) ^ m * ⟪x, P x⟫_ℝ := fun m ↦ by
        induction m with
        | zero => simp [one_apply_eq_self]
        | succ m ih =>
          have hp : (Ad ^ (m + 1)) x = Ad ((Ad ^ m) x) := by rw [pow_succ']; rfl
          rw [hp]
          have hnn : 0 ≤ ⟪(Ad ^ m) x, P ((Ad ^ m) x)⟫_ℝ :=
            (by positivity : 0 ≤ c * ‖(Ad ^ m) x‖ ^ 2).trans (hcoer _)
          calc ⟪Ad ((Ad ^ m) x), P (Ad ((Ad ^ m) x))⟫_ℝ
              ≤ θ * ⟪(Ad ^ m) x, P ((Ad ^ m) x)⟫_ℝ := hstep _
            _ ≤ max θ (1 / 4) * ⟪(Ad ^ m) x, P ((Ad ^ m) x)⟫_ℝ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
            _ ≤ max θ (1 / 4) * ((max θ (1 / 4)) ^ m * ⟪x, P x⟫_ℝ) :=
                mul_le_mul_of_nonneg_left ih (le_trans (by norm_num) (le_max_right _ _))
            _ = (max θ (1 / 4)) ^ (m + 1) * ⟪x, P x⟫_ℝ := by rw [pow_succ']; ring
      have hPx : ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg x)
          linarith [this])
      have hsq : ‖(Ad ^ k) x‖ ^ 2 ≤ (‖P‖ / c) * (r ^ k) ^ 2 * ‖x‖ ^ 2 := by
        have h1 : c * ‖(Ad ^ k) x‖ ^ 2 ≤ (max θ (1 / 4)) ^ k * (‖P‖ * ‖x‖ ^ 2) :=
          (hcoer _).trans ((hiter k).trans (mul_le_mul_of_nonneg_left hPx
            (pow_nonneg (le_trans (by norm_num) (le_max_right _ _)) k)))
        have hr_sq : (r ^ k) ^ 2 = (max θ (1 / 4)) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt
            (le_trans (by norm_num) (le_max_right _ _))]
        rw [hr_sq]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
        linarith [h2, show c⁻¹ * ((max θ (1 / 4)) ^ k * (‖P‖ * ‖x‖ ^ 2)) =
          (‖P‖ / c) * (max θ (1 / 4)) ^ k * ‖x‖ ^ 2 by ring]
      have hlin : ‖(Ad ^ k) x‖ ≤ Real.sqrt (‖P‖ / c) * r ^ k * ‖x‖ := by
        have hrhs : (Real.sqrt (‖P‖ / c) * r ^ k * ‖x‖) ^ 2 =
            (‖P‖ / c) * (r ^ k) ^ 2 * ‖x‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
        exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)
      exact hlin.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0.le k)) (norm_nonneg x))
    exact (schur_lyapunov_stability_iff Ad).mp hschur
  · rintro ⟨P, hsa, ⟨c, hc, hcoer⟩, hlyap⟩
    -- Directly evaluate `hid` at `x = S y` so `R x = y`!
    have hlyap_c : ∀ y : H,
        ⟪y, (A.adjoint.comp P + P.comp A) y⟫_ℝ = -(2 * α)⁻¹ * ‖S y‖ ^ 2 := fun y ↦ by
      have h1 := hid P hsa (S y)
      have hRS : R (S y) = y := by
        have := congrArg (fun T : H →L[ℝ] H ↦ T y) hRr
        simpa [S, mul_apply_eq_comp, one_apply_eq_self] using this
      dsimp only [Ad] at h1
      rw [show ((α • (1 : H →L[ℝ] H) + A).comp R) (S y) =
          (α • (1 : H →L[ℝ] H) + A) (R (S y)) from rfl, hRS] at h1
      have hl := congrArg (fun T : H →L[ℝ] H ↦ ⟪S y, T (S y)⟫_ℝ) hlyap
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        neg_apply, one_apply_eq_self, inner_sub_right,
        inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq] at hl
      rw [hRS] at hl
      rw [hl] at h1
      field_simp [hα.ne']; linarith
    have hR_pos : 0 < ‖R‖ := by
      by_contra hle; push Not at hle
      have hR0 : R = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg R))
      have : (1 : H →L[ℝ] H) = 0 := by rw [← hRl, hR0, mul_zero]
      exact one_ne_zero this
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      have : (1 : H →L[ℝ] H) = 0 := by
        have := hlyap; simp [hP0] at this
      exact one_ne_zero this
    let α' : ℝ := (4 * α * ‖R‖ ^ 2 * ‖P‖)⁻¹
    have hα'_pos : 0 < α' := by dsimp [α']; positivity
    have hdecay : ∀ y : H, ⟪y, (A.adjoint.comp P + P.comp A) y⟫_ℝ ≤ -2 * α' * ⟪y, P y⟫_ℝ := by
      intro y
      rw [hlyap_c y]
      have hy_bd : ‖y‖ ≤ ‖R‖ * ‖S y‖ := by
        have hRS : R (S y) = y := by
          have := congrArg (fun T : H →L[ℝ] H ↦ T y) hRr
          simpa [S, mul_apply_eq_comp, one_apply_eq_self] using this
        calc ‖y‖ = ‖R (S y)‖ := by rw [hRS]
          _ ≤ ‖R‖ * ‖S y‖ := R.le_opNorm (S y)
      have hPy : ⟪y, P y⟫_ℝ ≤ ‖P‖ * ‖y‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (P.le_opNorm y) (norm_nonneg y)
          linarith [this])
      have hsq : ‖y‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖S y‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg y) hy_bd 2
      have hP_le : ⟪y, P y⟫_ℝ ≤ ‖P‖ * ‖R‖ ^ 2 * ‖S y‖ ^ 2 := by nlinarith [norm_nonneg P]
      have hmul : 2 * α' * ⟪y, P y⟫_ℝ ≤ (2 * α)⁻¹ * ‖S y‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hP_le (by positivity : 0 ≤ 2 * α')
        have heq : 2 * α' * (‖P‖ * ‖R‖ ^ 2 * ‖S y‖ ^ 2) = (2 * α)⁻¹ * ‖S y‖ ^ 2 := by
          dsimp [α']; field_simp [hα.ne', hR_pos.ne', hP_pos.ne']; ring
        linarith
      linarith
    obtain ⟨M, hM, hdec⟩ := exp_decay_of_lyapunov_inequality hsa hc hcoer hα'_pos hdecay
    exact (lyapunov_stability_iff A).mp ⟨M, α', hM, hα'_pos, hdec⟩

/-- **Real eigenvalue bounds and sampling stability (`25.03`, `[khalil2002]`).**
On any complete real Hilbert space `H`:
1. Every real eigenvalue `λ` of a Hurwitz operator `A` satisfies `λ < 0`.
2. Every real eigenvalue `λ` of a Schur operator `A` satisfies `|λ| < 1`.
3. For every `h > 0`, `IsHurwitz A ↔ IsSchur (NormedSpace.exp (h • A))`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite khalil2002 "Chapter 4, Eigenvalue bounds and sampled-data stability"
    (relation := adapted)]
theorem hurwitz_schur_eigenvalue_and_sampling (A : H →L[ℝ] H) :
    (IsHurwitz A → ∀ (lam : ℝ) (v : H), v ≠ 0 → A v = lam • v → lam < 0) ∧
    (IsSchur A → ∀ (lam : ℝ) (v : H), v ≠ 0 → A v = lam • v → |lam| < 1) ∧
    (∀ h : ℝ, 0 < h → (IsHurwitz A ↔ IsSchur (NormedSpace.exp (h • A)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M, α, hM, hα, hbd⟩ lam v hv hAv
    have hexp_v : ∀ t : ℝ, NormedSpace.exp (t • A) v = Real.exp (t * lam) • v := fun t ↦ by
      let f : ℝ → H := fun r ↦ NormedSpace.exp (r • A) v
      let g : ℝ → H := fun r ↦ Real.exp (r * lam) • v
      let w : ℝ → H := fun r ↦ NormedSpace.exp (-r • A) (g r)
      have hwd : ∀ r : ℝ, HasDerivAt w 0 r := fun r ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A))
            (-(A * NormedSpace.exp (-r • A))) r := by
          simpa only [(commute_exp_smul A (-r)).eq] using hasDerivAt_exp_neg_smul A r
        have h2 : HasDerivAt g ((lam * Real.exp (r * lam)) • v) r := by
          have he : HasDerivAt (fun s : ℝ ↦ Real.exp (s * lam)) (lam * Real.exp (r * lam)) r := by
            simpa [mul_comm] using ((hasDerivAt_id r).mul_const lam).exp
          exact he.smul_const v
        have hprod := h1.clm_apply h2
        convert hprod using 1
        have hAv_s : A (g r) = lam • g r := by
          simp [g, map_smul, hAv, smul_smul, mul_comm]
        have hcomm : (NormedSpace.exp (-r • A)) (lam • g r) =
            lam • (NormedSpace.exp (-r • A) (g r)) := map_smul _ _ _
        have hcomm2 : A (NormedSpace.exp (-r • A) (g r)) =
            NormedSpace.exp (-r • A) (A (g r)) := by
          have hc := commute_exp_smul A (-r)
          change (A * NormedSpace.exp (-r • A)) _ = (NormedSpace.exp (-r • A) * A) _
          rw [hc.eq]
        rw [neg_apply, mul_apply_eq_comp,
          show (lam * Real.exp (r * lam)) • v = lam • g r by dsimp [g]; rw [smul_smul],
          hcomm2, hAv_s, hcomm]; abel
      have hw_eq := is_const_of_deriv_eq_zero (fun r ↦ (hwd r).differentiableAt)
        (fun r ↦ (hwd r).deriv) t 0
      have hw0 : w 0 = v := by simp [w, g]
      have hinv := congrArg (fun u : H ↦ NormedSpace.exp (t • A) u) (hw_eq.trans hw0)
      change (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) (g t) = f t at hinv
      rw [exp_smul_mul_exp_neg_smul] at hinv
      exact hinv.symm
    have hnorm : ∀ t ≥ 0, Real.exp (t * lam) ≤ M * Real.exp (-α * t) := fun t ht ↦ by
      have h1 := (NormedSpace.exp (t • A)).le_opNorm v
      rw [hexp_v t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      have h2 := mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg v)
      exact le_of_mul_le_mul_right (h1.trans h2) (norm_pos_iff.mpr hv)
    by_contra hge; push Not at hge
    have hmul : ∀ t ≥ 0, 1 ≤ M * Real.exp (-α * t) := fun t ht ↦
      (Real.one_le_exp (mul_nonneg ht hge)).trans (hnorm t ht)
    have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-α * t)) atTop (𝓝 0) := by
      have hb : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hb).const_mul M
    have hle0 : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto hlim
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hmul t ht)
    linarith
  · rintro ⟨M, r, hM, hr0, hr1, hbd⟩ lam v hv hAv
    have hpow_v : ∀ k : ℕ, (A ^ k) v = lam ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hAv, smul_smul,
          pow_succ', mul_comm]
    have hle : ∀ k : ℕ, |lam| ^ k ≤ M * r ^ k := fun k ↦ by
      have h1 := (A ^ k).le_opNorm v
      rw [hpow_v k, norm_smul, Real.norm_eq_abs, abs_pow] at h1
      exact le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg v)))
        (norm_pos_iff.mpr hv)
    by_contra hge; push Not at hge
    have hlim : Tendsto (fun k : ℕ ↦ M * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul M
    have h1 : ∀ k : ℕ, 1 ≤ M * r ^ k := fun k ↦
      (one_le_pow₀ hge).trans (hle k)
    linarith [ge_of_tendsto' hlim h1]
  · intro h hh
    have hexp_pow : ∀ k : ℕ, (NormedSpace.exp (h • A)) ^ k =
        NormedSpace.exp (((k : ℝ) * h) • A) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ih, ← exp_smul_add, Nat.cast_succ]
        congr 2; ring
    constructor
    · rintro ⟨M, α, hM, hα, hbd⟩
      refine ⟨M, Real.exp (-α * h), hM, Real.exp_pos _,
        Real.exp_lt_one_iff.mpr (by nlinarith), fun k ↦ ?_⟩
      rw [hexp_pow k]
      have h1 := hbd ((k : ℝ) * h) (by positivity)
      have heq : Real.exp (-α * ((k : ℝ) * h)) = (Real.exp (-α * h)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [heq] at h1
    · rintro ⟨M, r, hM, hr0, hr1, hbd⟩
      let α : ℝ := -Real.log r / h
      have hα : 0 < α := div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) hh
      let C : ℝ := Real.exp (h * ‖A‖)
      have hC_pos : 0 < C := Real.exp_pos _
      refine ⟨(M / r) * C, α, by positivity, hα, fun t ht ↦ ?_⟩
      let k : ℕ := Nat.floor (t / h)
      have hk_le : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
      have ht_lt : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
      let s : ℝ := t - (k : ℝ) * h
      have hs_nn : 0 ≤ s := sub_nonneg.mpr hk_le
      have hs_le : s ≤ h := by dsimp [s]; linarith
      have hsplit : NormedSpace.exp (t • A) =
          NormedSpace.exp (s • A) * NormedSpace.exp (((k : ℝ) * h) • A) := by
        rw [← exp_smul_add]; congr 2; dsimp [s]; ring
      rw [hsplit]
      have hs_bd : ‖NormedSpace.exp (s • A)‖ ≤ C := by
        have h1 : ‖NormedSpace.exp (s • A)‖ ≤ Real.exp (s * ‖A‖) := by
          have := norm_exp_le ContinuousLinearMap.norm_id_le (s • A)
          rwa [norm_smul, Real.norm_of_nonneg hs_nn] at this
        exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs_le (norm_nonneg A)))
      have hpow_bd : ‖NormedSpace.exp (((k : ℝ) * h) • A)‖ ≤ M * r ^ k := by
        rw [← hexp_pow k]; exact hbd k
      have hrk_eq : r ^ k = Real.exp (-α * ((k : ℝ) * h)) := by
        have hlog : Real.exp (Real.log r) = r := Real.exp_log hr0
        conv_lhs => rw [← hlog]
        rw [← Real.exp_nat_mul]
        congr 1; dsimp [α]; field_simp [hh.ne']
      have hexp_shift : Real.exp (-α * ((k : ℝ) * h)) ≤ r⁻¹ * Real.exp (-α * t) := by
        have hr_inv : r⁻¹ = Real.exp (α * h) := by
          have hlog : Real.exp (-Real.log r) = r⁻¹ := by rw [Real.exp_neg, Real.exp_log hr0]
          rw [← hlog]; congr 1; dsimp [α]; field_simp [hh.ne']
        rw [hr_inv, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : -α * ((k : ℝ) * h) = α * h + -α * (((k : ℝ) + 1) * h) := by ring
        rw [this]; nlinarith
      calc ‖NormedSpace.exp (s • A) * NormedSpace.exp (((k : ℝ) * h) • A)‖
          ≤ ‖NormedSpace.exp (s • A)‖ * ‖NormedSpace.exp (((k : ℝ) * h) • A)‖ := norm_mul_le _ _
        _ ≤ C * (M * r ^ k) := mul_le_mul hs_bd hpow_bd (norm_nonneg _) hC_pos.le
        _ = C * M * Real.exp (-α * ((k : ℝ) * h)) := by rw [hrk_eq]; ring
        _ ≤ C * M * (r⁻¹ * Real.exp (-α * t)) :=
              mul_le_mul_of_nonneg_left hexp_shift (by positivity)
        _ = (M / r) * C * Real.exp (-α * t) := by ring

end OptimizationDynamics.Systems
