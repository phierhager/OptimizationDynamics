/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.SpectralStability
import OptimizationDynamics.Dynamics.TrotterKato

/-!
# Discrete-Approximation Stability of Optimal Control via Trotter–Kato

This module connects `OptimizationDynamics.Dynamics.TrotterKato` directly to Tikhonov-regularized
linear-quadratic optimal control problems on arbitrary complete real Hilbert spaces `U, Y`:

`J(u) = (1 / 2) ‖S u - y_d‖_Y² + (α / 2) ‖u‖_U²`   subject to   `u ∈ U_ad` (`α > 0`):

- **Exact control stability error bound** (`tikhonov_control_error_bound`):
  for any approximating control-to-state operator `S_n : U →L[ℝ] Y` and optimal controls
  `u_n*, u* ∈ U_ad`,
  `α * ‖u_n* - u*‖ ≤ ‖S_n‖ * ‖(S_n - S) u*‖ + ‖(S_n^* - S^*) (S u* - y_d)‖`.
- **Strong convergence of optimal controls & values** (`tikhonov_control_tendsto_of_strong`,
  `tikhonov_value_tendsto_of_strong`):
  uniform operator bounds `‖S_n‖ ≤ C_S` plus strong convergence `S_n → S` and `S_n^* → S^*` imply
  `u_n* → u*` strongly AND `J_n(u_n*) → J(u*)`!
- **Direct Trotter–Kato optimal control bridge** (`trotterKato_terminal_control_convergence`):
  strong resolvent convergence of approximating `C₀`-semigroups `S_n` (with dual resolvent
  convergence for the adjoint semigroup) implies strong convergence of terminal-observation
  Tikhonov optimal controls `u_n* → u*`!

Standard background references include [pazy1983], [engel2000], and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace OptimizationDynamics.OptimalControl.TrotterKatoControl

section TikhonovStability

variable {U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Tikhonov-regularized linear-quadratic optimal control objective:
`J(u) = (1 / 2) ‖S u - y_d‖² + (α / 2) ‖u‖²`. -/
def tikhonovObj (S : U →L[ℝ] Y) (yd : Y) (α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖S u - yd‖ ^ 2 + (α / 2 : ℝ) * ‖u‖ ^ 2

/-- First-order variational inequality for a minimizer `u ∈ U_ad` of `tikhonovObj S yd α`. -/
def IsTikhonovVI (S : U →L[ℝ] Y) (yd : Y) (α : ℝ) (Uad : Set U) (u : U) : Prop :=
  u ∈ Uad ∧ ∀ v ∈ Uad, 0 ≤ ⟪S.adjoint (S u - yd) + α • u, v - u⟫_ℝ

/-- Any minimizer of `tikhonovObj S yd α` over a convex set `Uad` satisfies `IsTikhonovVI`. -/
lemma isTikhonovVI_of_min {S : U →L[ℝ] Y} {yd : Y} {α : ℝ} (hα : 0 < α)
    {Uad : Set U} (hconv : Convex ℝ Uad) {u : U} (hu : u ∈ Uad)
    (hmin : ∀ v ∈ Uad, tikhonovObj S yd α u ≤ tikhonovObj S yd α v) :
    IsTikhonovVI S yd α Uad u := by
  refine ⟨hu, fun v hv ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  set d := v - u
  set L := ⟪S.adjoint (S u - yd) + α • u, d⟫_ℝ
  set Q := (1 / 2 : ℝ) * ‖S d‖ ^ 2 + (α / 2 : ℝ) * ‖d‖ ^ 2
  have hd_ne : d ≠ 0 := fun h0 ↦ by simp [L, h0] at hneg
  have hQ_pos : 0 < Q := by
    have h1 : 0 < (α / 2) * ‖d‖ ^ 2 := by positivity [norm_pos_iff.mpr hd_ne]
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖S d‖ ^ 2 := by positivity
    dsimp [Q]; linarith
  let t : ℝ := min 1 ((-L) / (2 * Q))
  have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hwt_mem : u + t • d ∈ Uad := by
    have heq : u + t • d = (1 - t) • u + t • v := by
      dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]; exact hconv hu hv (by linarith) ht_pos.le (by ring)
  have hexp : tikhonovObj S yd α (u + t • d) - tikhonovObj S yd α u = t * L + t ^ 2 * Q := by
    have h1 : ‖S (u + t • d) - yd‖ ^ 2 =
        ‖S u - yd‖ ^ 2 + 2 * t * ⟪S u - yd, S d⟫_ℝ + t ^ 2 * ‖S d‖ ^ 2 := by
      have hs : S (u + t • d) - yd = (S u - yd) + t • S d := by
        rw [map_add, map_smul]; abel
      rw [hs, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      ring
    have h2 : ‖u + t • d‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      ring
    have hL_eq : L = ⟪S u - yd, S d⟫_ℝ + α * ⟪u, d⟫_ℝ := by
      dsimp only [L]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        ContinuousLinearMap.adjoint_inner_left]
    unfold tikhonovObj; rw [h1, h2, hL_eq]; dsimp only [Q]; ring
  have htQ : t * Q ≤ (-L) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ((-L) / (2 * Q))) hQ_pos.le
    have h2 : (-L) / (2 * Q) * Q = (-L) / 2 := by field_simp [hQ_pos.ne']
    linarith
  have hlt : t * L + t ^ 2 * Q < 0 := by
    have h1 : t * (L + t * Q) ≤ t * (L / 2) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h2 : t * (L / 2) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith
  linarith [hmin (u + t • d) hwt_mem]

/-- **Exact Tikhonov control approximation error bound**:
for any two operators `Sn, S : U →L[ℝ] Y` and solutions `un, u` of the respective VIs over `Uad`,
**`α * ‖un - u‖ ≤ ‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖`**! -/
@[main_result, folklore]
theorem tikhonov_control_error_bound (Sn S : U →L[ℝ] Y) (yd : Y) {α : ℝ}
    (_hα : 0 < α) {Uad : Set U} {un u : U}
    (hvin : IsTikhonovVI Sn yd α Uad un)
    (hvi : IsTikhonovVI S yd α Uad u) :
    α * ‖un - u‖ ≤
      ‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖ := by
  have h1 := hvin.2 u hvi.1
  have h2 := hvi.2 un hvin.1
  set d := un - u
  have hsum : 0 ≤ ⟪S.adjoint (S u - yd) - Sn.adjoint (Sn un - yd) + α • (u - un), d⟫_ℝ := by
    rw [show u - un = -d by dsimp [d]; abel] at h1
    rw [inner_neg_right] at h1
    rw [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
    have hu_sub : ⟪u, d⟫_ℝ - ⟪un, d⟫_ℝ = -⟪d, d⟫_ℝ := by
      dsimp only [d]; rw [inner_sub_left]; ring
    rw [show u - un = -d by dsimp [d]; abel, inner_neg_left]
    rw [show α * -⟪d, d⟫_ℝ = α * (⟪u, d⟫_ℝ - ⟪un, d⟫_ℝ) by rw [← hu_sub]]
    linarith
  have hsplit : Sn.adjoint (Sn un - yd) - S.adjoint (S u - yd) =
      Sn.adjoint (Sn d) + Sn.adjoint (Sn u - S u) +
        (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)) := by
    have hs : Sn un - yd = Sn d + (Sn u - S u) + (S u - yd) := by
      dsimp only [d]; rw [map_sub]; abel
    rw [hs, map_add, map_add]; abel
  have hco : α * ‖d‖ ^ 2 + ‖Sn d‖ ^ 2 ≤
      -⟪Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)), d⟫_ℝ := by
    have hi_d : ⟪Sn.adjoint (Sn d), d⟫_ℝ = ‖Sn d‖ ^ 2 := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hi_a : ⟪α • (u - un), d⟫_ℝ = -(α * ‖d‖ ^ 2) := by
      rw [show u - un = -d by dsimp [d]; abel, smul_neg, inner_neg_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hrew : ⟪S.adjoint (S u - yd) - Sn.adjoint (Sn un - yd), d⟫_ℝ =
        -(‖Sn d‖ ^ 2 +
          ⟪Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)), d⟫_ℝ) := by
      rw [show S.adjoint (S u - yd) - Sn.adjoint (Sn un - yd) =
        -(Sn.adjoint (Sn un - yd) - S.adjoint (S u - yd)) by abel, hsplit,
        inner_neg_left, inner_add_left, inner_add_left, hi_d, inner_add_left]
      ring
    rw [inner_add_left, hrew, hi_a] at hsum
    linarith
  have hcs1 : ‖Sn.adjoint (Sn u - S u)‖ ≤ ‖Sn‖ * ‖Sn u - S u‖ := by
    have h := Sn.adjoint.le_opNorm (Sn u - S u)
    rwa [ContinuousLinearMap.adjoint.norm_map Sn] at h
  have hrhs : -⟪Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)), d⟫_ℝ ≤
      (‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖) * ‖d‖ := by
    calc -⟪Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)), d⟫_ℝ
        ≤ |⟪Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd)), d⟫_ℝ| :=
          neg_le_abs _
      _ ≤ ‖Sn.adjoint (Sn u - S u) + (Sn.adjoint (S u - yd) - S.adjoint (S u - yd))‖ * ‖d‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖Sn.adjoint (Sn u - S u)‖ +
            ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg d)
      _ ≤ (‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (add_le_add_left hcs1 _) (norm_nonneg d)
  have hfinal : α * ‖d‖ ^ 2 ≤
      (‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖) * ‖d‖ := by
    linarith [sq_nonneg ‖Sn d‖]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0, mul_zero]; positivity
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    have hmul : (α * ‖d‖) * ‖d‖ ≤
        (‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - yd) - S.adjoint (S u - yd)‖) * ‖d‖ := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **Strong convergence of Tikhonov optimal controls & optimal values** under strong
convergence of `S_n → S` and `S_n^* → S^*` with uniform norm bound `‖S_n‖ ≤ C_S`. -/
@[main_result, folklore]
theorem tikhonov_control_and_value_tendsto
    (Sn : ℕ → U →L[ℝ] Y) (S : U →L[ℝ] Y) (yd : Y) {α C_S : ℝ}
    (hα : 0 < α) (_hCS : 0 ≤ C_S)
    (hbd : ∀ n, ‖Sn n‖ ≤ C_S)
    {Uad : Set U} {un : ℕ → U} {u : U}
    (hvin : ∀ n, IsTikhonovVI (Sn n) yd α Uad (un n))
    (hvi : IsTikhonovVI S yd α Uad u)
    (hS_strong : Filter.Tendsto (fun n ↦ Sn n u) Filter.atTop (𝓝 (S u)))
    (hSadj_strong : Filter.Tendsto (fun n ↦ (Sn n).adjoint (S u - yd))
      Filter.atTop (𝓝 (S.adjoint (S u - yd)))) :
    Filter.Tendsto un Filter.atTop (𝓝 u) ∧
    Filter.Tendsto (fun n ↦ tikhonovObj (Sn n) yd α (un n))
      Filter.atTop (𝓝 (tikhonovObj S yd α u)) := by
  have hu_tendsto : Filter.Tendsto un Filter.atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnum : Filter.Tendsto
        (fun n ↦ α⁻¹ * (C_S * ‖Sn n u - S u‖ +
          ‖(Sn n).adjoint (S u - yd) - S.adjoint (S u - yd)‖))
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n ↦ ‖Sn n u - S u‖) Filter.atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hS_strong
      have h2 : Filter.Tendsto
          (fun n ↦ ‖(Sn n).adjoint (S u - yd) - S.adjoint (S u - yd)‖) Filter.atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hSadj_strong
      simpa using ((h1.const_mul C_S).add h2).const_mul α⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnum
    have h := tikhonov_control_error_bound (Sn n) S yd hα (hvin n) hvi
    have h1 : α * ‖un n - u‖ ≤
        C_S * ‖Sn n u - S u‖ + ‖(Sn n).adjoint (S u - yd) - S.adjoint (S u - yd)‖ :=
      h.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)) _)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα).le
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h2
  have hSn_un : Filter.Tendsto (fun n ↦ Sn n (un n)) Filter.atTop (𝓝 (S u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrhs : Filter.Tendsto (fun n ↦ C_S * ‖un n - u‖ + ‖Sn n u - S u‖)
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto).const_mul C_S).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hS_strong)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
    have hsplit : Sn n (un n) - S u = Sn n (un n - u) + (Sn n u - S u) := by
      rw [map_sub]; abel
    calc ‖Sn n (un n) - S u‖
        ≤ ‖Sn n (un n - u)‖ + ‖Sn n u - S u‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ C_S * ‖un n - u‖ + ‖Sn n u - S u‖ := by
          gcongr
          exact (Sn n).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))
  have hJ_tendsto : Filter.Tendsto (fun n ↦ tikhonovObj (Sn n) yd α (un n))
      Filter.atTop (𝓝 (tikhonovObj S yd α u)) := by
    unfold tikhonovObj
    exact (((hSn_un.sub tendsto_const_nhds).norm.pow 2).const_mul _).add
      ((hu_tendsto.norm.pow 2).const_mul _)
  exact ⟨hu_tendsto, hJ_tendsto⟩

/-- **Trotter–Kato terminal-observation optimal control convergence**:
direct bridge combining `trotterKato_uniform_on_compacts` with
`tikhonov_control_and_value_tendsto` for terminal state observation `S_n = (T_n(t₀)) ∘ B`. -/
@[main_result, folklore]
theorem trotterKato_terminal_control_convergence
    (Tn : ℕ → C0Semigroup ℝ Y) (T : C0Semigroup ℝ Y) (B : U →L[ℝ] Y)
    {t₀ M ω C_R α : ℝ} (ht₀ : 0 ≤ t₀) (hα : 0 < α) (hCR : 0 ≤ C_R)
    (hTn : ∀ n, (Tn n).HasGrowthBound M ω)
    (hT : T.HasGrowthBound M ω)
    (R : ℕ → Y →L[ℝ] Y) (Rlim : Y →L[ℝ] Y)
    (hR_bd : ∀ n, ‖R n‖ ≤ C_R)
    (hR_strong : ∀ y : Y, Filter.Tendsto (fun n ↦ R n y) Filter.atTop (𝓝 (Rlim y)))
    (hR_dense : DenseRange Rlim)
    (hR_comm : ∀ n t y, (Tn n).op t (R n y) = R n ((Tn n).op t y))
    (hRT_comm : ∀ t y, T.op t (Rlim y) = Rlim (T.op t y))
    (hduh : ∀ n t, 0 ≤ t → ∀ w : Y,
      R n ((Tn n).op t (Rlim w) - T.op t (Rlim w)) =
        ∫ s in (0 : ℝ)..t, (Tn n).op (t - s) ((R n - Rlim) (T.op s w)))
    (hduh_cont : ∀ n t, 0 ≤ t → ∀ w : Y,
      ContinuousOn (fun s ↦ (Tn n).op (t - s) ((R n - Rlim) (T.op s w))) (Icc 0 t))
    (yd : Y) {Uad : Set U} {un : ℕ → U} {u : U}
    (hvin : ∀ n, IsTikhonovVI (((Tn n).op t₀).comp B) yd α Uad (un n))
    (hvi : IsTikhonovVI ((T.op t₀).comp B) yd α Uad u)
    (hadj_strong : Filter.Tendsto (fun n ↦ (((Tn n).op t₀).comp B).adjoint ((T.op t₀) (B u) - yd))
      Filter.atTop (𝓝 (((T.op t₀).comp B).adjoint ((T.op t₀) (B u) - yd)))) :
    Filter.Tendsto un Filter.atTop (𝓝 u) ∧
    Filter.Tendsto (fun n ↦ tikhonovObj (((Tn n).op t₀).comp B) yd α (un n))
      Filter.atTop (𝓝 (tikhonovObj ((T.op t₀).comp B) yd α u)) := by
  have hM : 0 ≤ M := by
    have h0 := hT.2 0 le_rfl
    simpa using (norm_nonneg (T.op 0)).trans h0
  let C_S : ℝ := M * Real.exp (ω * t₀) * ‖B‖
  have hbd : ∀ n, ‖((Tn n).op t₀).comp B‖ ≤ C_S := fun n ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hTn n).2 t₀ ht₀) (norm_nonneg B))
  have hS_strong : Filter.Tendsto (fun n ↦ (((Tn n).op t₀).comp B) u)
      Filter.atTop (𝓝 (((T.op t₀).comp B) u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := OptimizationDynamics.Dynamics.TrotterKato.trotterKato_uniform_on_compacts
      Tn T hTn hT R Rlim hCR hR_bd hR_strong hR_dense hR_comm hRT_comm hduh hduh_cont
      (B u) ht₀ ε hε
    exact ⟨N, fun n hn ↦ by
      simpa [dist_eq_norm, ContinuousLinearMap.comp_apply] using hN n hn t₀ ⟨ht₀, le_rfl⟩⟩
  exact tikhonov_control_and_value_tendsto (fun n ↦ ((Tn n).op t₀).comp B)
    ((T.op t₀).comp B) yd hα (by positivity) hbd hvin hvi hS_strong hadj_strong

end TikhonovStability

end OptimizationDynamics.OptimalControl.TrotterKatoControl
