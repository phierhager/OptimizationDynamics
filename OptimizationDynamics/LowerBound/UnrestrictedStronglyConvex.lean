/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.UnrestrictedFirstOrder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Strong

/-!
# Unrestricted deterministic strongly convex first-order lower bound (`9.13`)

Extends `UnrestrictedFirstOrder.lean` to `μ`-strongly convex `L`-smooth objectives on arbitrary
real inner product spaces `H` of dimension at least `2 * T + 2` (or infinite-dimensional),
proving the exact `(μ R² / 2) (1 - q²) q^(2 T)` lower bound (`q = (√(L/μ) - 1) / (√(L/μ) + 1)`)
against any unrestricted deterministic `T`-query first-order algorithm (`[nesterov2018]`).
-/

@[expose] public section

open Finset Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section StronglyConvexLowerBound

private noncomputable def scOval {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ) (c μ s q b0 : ℝ) (k : ℕ) (vp : Fin (k + 1) → H) (z : H) : ℝ :=
  let term : ℕ → ℝ := fun j ↦
    if hj : j ≤ k then
      let u := ⟪vp ⟨j, Nat.lt_succ_of_le hj⟩, z⟫_ℝ
      let up :=
        if j = 0 then 0 else ⟪vp ⟨j - 1, Nat.lt_succ_of_le ((Nat.sub_le j 1).trans hj)⟩, z⟫_ℝ
      (u - up) ^ 2
    else 0
  let bterm : ℝ := if k = T then (1 - q) * ⟪vp ⟨k, Nat.lt_succ_self k⟩, z⟫_ℝ ^ 2 else 0
  let unorm : ℝ := ∑ j : Fin (k + 1), ⟪vp j, z⟫_ℝ ^ 2
  let pnorm : ℝ := ‖z - ∑ j : Fin (k + 1), ⟪vp j, z⟫_ℝ • vp j‖ ^ 2
  (c / 2) * ((∑ j ∈ Finset.range (k + 1), term j) + bterm) +
    (μ / 2) * (unorm + pnorm) - c * s * ⟪vp ⟨0, Nat.succ_pos k⟩, z⟫_ℝ - b0

private noncomputable def scOgrad {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ) (c μ s q : ℝ) (k : ℕ) (vp : Fin (k + 1) → H) (z : H) : H :=
  let gcoef : Fin (k + 1) → ℝ := fun j ↦
    let u := ⟪vp j, z⟫_ℝ
    let up :=
      if j.1 = 0 then 0 else ⟪vp ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, z⟫_ℝ
    let un := if h : j.1 + 1 ≤ k then u - ⟪vp ⟨j.1 + 1, Nat.lt_succ_of_le h⟩, z⟫_ℝ
              else if j.1 = T then (1 - q) * u else u
    c * ((u - up) + un) + μ * u - if j.1 = 0 then c * s else 0
  (∑ j : Fin (k + 1), gcoef j • vp j) + μ • (z - ∑ j : Fin (k + 1), ⟪vp j, z⟫_ℝ • vp j)

private noncomputable def scBdry (T : ℕ) (q : ℝ) :
    EuclideanSpace ℝ (Fin (T + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (T + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin (T + 1) ↦
      if i.1 = T then
        (Real.sqrt (1 - q)) • (ContinuousLinearMap.proj (R := ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ ℝ)).toContinuousLinearMap
      else 0)

private noncomputable def scPE (T : ℕ) (s q : ℝ) : EuclideanSpace ℝ (Fin (T + 1)) :=
  WithLp.toLp 2 fun i : Fin (T + 1) ↦ s * q ^ (i.1 + 1)

private noncomputable def scE0 (T : ℕ) : EuclideanSpace ℝ (Fin (T + 1)) :=
  EuclideanSpace.single ⟨0, Nat.succ_pos T⟩ 1

private noncomputable def scBaseE (T : ℕ) (c μ s q : ℝ) (u : EuclideanSpace ℝ (Fin (T + 1))) : ℝ :=
  (c / 2) * (‖uqDiff (T + 1) u‖ ^ 2 + ‖scBdry T q u‖ ^ 2) +
    (μ / 2) * ‖u‖ ^ 2 - c * s * u ⟨0, Nat.succ_pos T⟩

private noncomputable def scFE (T : ℕ) (c μ s q : ℝ) (u : EuclideanSpace ℝ (Fin (T + 1))) : ℝ :=
  scBaseE T c μ s q u - scBaseE T c μ s q (scPE T s q)

private noncomputable def scGE (T : ℕ) (c μ s q : ℝ) (u : EuclideanSpace ℝ (Fin (T + 1))) :
    EuclideanSpace ℝ (Fin (T + 1)) :=
  c • ((uqDiff (T + 1)).adjoint (uqDiff (T + 1) u) + (scBdry T q).adjoint (scBdry T q u)) +
    μ • u - (c * s) • scE0 T

private lemma sc_chain_quadratic_model (T : ℕ) {L : NNReal} {μ q s : ℝ}
    (hμ : 0 < μ) (hμL : μ < (L : ℝ)) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hq_char : q ^ 2 + 1 = (2 + μ / (((L : ℝ) - μ) / 4)) * q) :
    let d := T + 1
    let c := ((L : ℝ) - μ) / 4
    let D := uqDiff d
    let bdry := scBdry T q
    let pE := scPE T s q
    let fE := scFE T c μ s q
    let gE := scGE T c μ s q
    (∀ u, HasFDerivAt fE (innerSL ℝ (gE u)) u) ∧
    (∀ u (j : Fin d),
      (D.adjoint (D u) + bdry.adjoint (bdry u)) j =
        u j - (if h0 : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩) +
        (if hlt : j.1 + 1 < d then u j - u ⟨j.1 + 1, hlt⟩ else (1 - q) * u j)) ∧
    (∀ u, fE u = (c / 2) * (‖D (u - pE)‖ ^ 2 + ‖bdry (u - pE)‖ ^ 2) + (μ / 2) * ‖u - pE‖ ^ 2) ∧
    LipschitzWith L gE := by
  intro d c D bdry pE fE gE
  let e0 := scE0 T
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let baseE := scBaseE T c μ s q
  have hbase_deriv : ∀ u, HasFDerivAt baseE (innerSL ℝ (gE u)) u := fun u ↦ by
    have h1 := (D.hasFDerivAt (x := u)).norm_sq.const_mul (c / 2)
    have h2 := (bdry.hasFDerivAt (x := u)).norm_sq.const_mul (c / 2)
    have h3 := (hasFDerivAt_id u).norm_sq.const_mul (μ / 2)
    have h4 := (innerSL ℝ ((c * s) • e0)).hasFDerivAt (x := u)
    have htot := ((h1.add h2).add h3).sub h4
    refine htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
    · dsimp only [baseE, scBaseE, Pi.add_apply, Pi.sub_apply, id_eq]
      simp only [innerSL_apply_apply, real_inner_smul_left, e0, scE0,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      ring
    · ext a
      simp only [gE, scGE, D, bdry, e0, d, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, inner_sub_left, inner_add_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, id_eq]
      ring
  have hfE_deriv : ∀ u, HasFDerivAt fE (innerSL ℝ (gE u)) u := fun u ↦
    (hbase_deriv u).sub_const (baseE pE)
  have hgE_coord_diff : ∀ (u : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (D.adjoint (D u) + bdry.adjoint (bdry u)) j =
        u j - (if h0 : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩) +
        (if hlt : j.1 + 1 < d then u j - u ⟨j.1 + 1, hlt⟩ else (1 - q) * u j) := by
    intro u j
    have hD_part : (D.adjoint (D u)) j =
        (u j - if h0 : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩) -
        (if hlt : j.1 + 1 < d then u ⟨j.1 + 1, hlt⟩ - u j else 0) := by
      have hi : (D.adjoint (D u)) j = ⟪D.adjoint (D u), EuclideanSpace.single j 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [hi, D.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      have heq : ∀ i : Fin d, D (EuclideanSpace.single j 1) i =
          (if i = j then (1 : ℝ) else 0) -
          (if h : i.1 ≠ 0 then
            (if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) else 0) := by
        intro i
        by_cases hi0 : i.1 = 0
        · rw [uqDiff_apply_zero _ i hi0, dite_eq_right (by omega), sub_zero]
          simp [eq_comm]
        · rw [uqDiff_apply_succ _ i hi0, dite_eq_left hi0]
          simp [eq_comm]
      have hs1 : ∑ i : Fin d, D u i * (if i = j then (1 : ℝ) else 0) = D u j := by simp
      have hs2 : ∑ i : Fin d, D u i *
          (if h : i.1 ≠ 0 then (if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) else 0) =
          if h : j.1 + 1 < d then D u ⟨j.1 + 1, h⟩ else 0 := by
        by_cases hlt : j.1 + 1 < d
        · rw [dite_eq_left hlt]
          have hsing : ∀ i : Fin d, D u i *
              (if h : i.1 ≠ 0 then
                if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0 else 0) =
              if i = ⟨j.1 + 1, hlt⟩ then D u ⟨j.1 + 1, hlt⟩ else 0 := fun i ↦ by
            by_cases he : i = ⟨j.1 + 1, hlt⟩
            · subst he; simp
            · rw [ite_eq_right he]
              by_cases hi0 : i.1 = 0
              · simp [hi0]
              · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
                  have hv : i.1 - 1 = j.1 := congrArg Fin.val h
                  exact he (Fin.ext (by change i.1 = j.1 + 1; omega))
                simp [hi0, hne]
          simp_rw [hsing]; simp
        · rw [dite_eq_right hlt]
          refine sum_eq_zero fun i _ ↦ ?_
          by_cases hi0 : i.1 = 0
          · simp [hi0]
          · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
              have hv : i.1 - 1 = j.1 := congrArg Fin.val h; omega
            simp [hi0, hne]
      have hDu_j : D u j = u j - if h0 : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩ := by
        by_cases h0 : j.1 = 0
        · rw [uqDiff_apply_zero u j h0, dite_eq_left h0, sub_zero]
        · rw [uqDiff_apply_succ u j h0, dite_eq_right h0]
      have hsum : ∑ i : Fin d, D (EuclideanSpace.single j 1) i * D u i =
          D u j - if h : j.1 + 1 < d then D u ⟨j.1 + 1, h⟩ else 0 := by
        calc ∑ i : Fin d, D (EuclideanSpace.single j 1) i * D u i
            = ∑ i : Fin d, (D u i * (if i = j then 1 else 0) -
                D u i * (if h : i.1 ≠ 0 then
                  if (⟨i.1 - 1, by omega⟩ : Fin d) = j then 1 else 0 else 0)) :=
              sum_congr rfl fun i _ ↦ by rw [heq i]; ring
          _ = D u j - if h : j.1 + 1 < d then D u ⟨j.1 + 1, h⟩ else 0 := by
              rw [Finset.sum_sub_distrib, hs1, hs2]
      rw [hsum, hDu_j]
      by_cases hlt : j.1 + 1 < d
      · rw [dite_eq_left hlt, dite_eq_left hlt,
          uqDiff_apply_succ u ⟨j.1 + 1, hlt⟩ (by dsimp; omega)]
        simp
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    have hB_part : (bdry.adjoint (bdry u)) j =
        if j.1 = T then (1 - q) * u j else 0 := by
      have hi : (bdry.adjoint (bdry u)) j =
          ⟪bdry.adjoint (bdry u), EuclideanSpace.single j 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [hi, bdry.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      by_cases hT : j.1 = T
      · rw [ite_eq_left hT]
        have hsing : ∀ i : Fin d, bdry (EuclideanSpace.single j 1) i * bdry u i =
            if i = j then (1 - q) * u j else 0 := fun i ↦ by
          by_cases he : i = j
          · subst he
            rw [ite_eq_left rfl]
            have h1 : bdry (EuclideanSpace.single i 1) i = Real.sqrt (1 - q) := by
              simp [bdry, scBdry, hT]
            have h2 : bdry u i = Real.sqrt (1 - q) * u i := by
              simp [bdry, scBdry, hT]
            rw [h1, h2]
            have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ 1 - q)
            rw [← mul_assoc, hsq]
          · rw [ite_eq_right he]
            by_cases hiT : i.1 = T
            · simp [bdry, scBdry, hiT, he]
            · simp [bdry, scBdry, hiT]
        simp_rw [hsing]; simp
      · rw [ite_eq_right hT]
        refine sum_eq_zero fun i _ ↦ ?_
        by_cases hiT : i.1 = T
        · have hne : i ≠ j := fun h ↦ hT (h ▸ hiT)
          simp [bdry, scBdry, hiT, hne]
        · simp [bdry, scBdry, hiT]
    change (D.adjoint (D u)) j + (bdry.adjoint (bdry u)) j = _
    rw [hD_part, hB_part]
    by_cases hlt : j.1 + 1 < d
    · rw [dite_eq_left hlt, ite_eq_right (show j.1 ≠ T by omega)]
      split_ifs <;> ring
    · rw [dite_eq_right hlt, ite_eq_left (show j.1 = T by omega)]
      split_ifs <;> ring
  -- Exact operator norm bound: `‖D.adjoint ∘ D + bdry.adjoint ∘ bdry‖ ≤ 4`.
  have hQ_energy : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖D u‖ ^ 2 + ‖bdry u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have hD_le : ∑ i : Fin d, (D u i) ^ 2 ≤
        ∑ i : Fin d, ((if i.1 = 0 then (u i) ^ 2 else 2 * (u i) ^ 2) +
          (if h : i.1 = 0 then 0 else 2 * (u ⟨i.1 - 1, by omega⟩) ^ 2)) :=
      sum_le_sum fun i _ ↦ by
        by_cases hi : i.1 = 0
        · rw [uqDiff_apply_zero u i hi, ite_eq_left hi, dite_eq_left hi, add_zero]
        · rw [uqDiff_apply_succ u i hi, ite_eq_right hi, dite_eq_right hi]
          nlinarith [sq_nonneg (u i + u ⟨i.1 - 1, by omega⟩)]
    have hshift : ∑ i : Fin d, (if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2) ≤
        ∑ i : Fin d, (if i.1 = T then 0 else (u i) ^ 2) := by
      let F := Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0)
      let G := Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ T)
      have h1 : ∑ i : Fin d, (if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2) =
          ∑ i ∈ F, (u ⟨i.1 - 1, by omega⟩) ^ 2 := by
        rw [Finset.sum_filter]; exact sum_congr rfl fun i _ ↦ by
          by_cases h : i.1 = 0
          · rw [dite_eq_left h, ite_eq_right (not_not.mpr h)]
          · rw [dite_eq_right h, ite_eq_left h]
      have h2 : ∑ i : Fin d, (if i.1 = T then 0 else (u i) ^ 2) = ∑ i ∈ G, (u i) ^ 2 := by
        rw [Finset.sum_filter]; exact sum_congr rfl fun i _ ↦ by
          by_cases h : i.1 = T
          · rw [ite_eq_left h, ite_eq_right (not_not.mpr h)]
          · rw [ite_eq_right h, ite_eq_left h]
      rw [h1, h2]
      refine le_of_eq (Finset.sum_bij (fun i hi ↦ (⟨i.1 - 1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_)
      · intro i hi; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (Finset.mem_filter.mp hi).2; omega
      · intro a ha b hb h
        have ha' : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2
        have hb' : b.1 ≠ 0 := (Finset.mem_filter.mp hb).2
        have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro _ _; rfl
    have hB_le : ∑ i : Fin d, (bdry u i) ^ 2 ≤
        ∑ i : Fin d, (if i.1 = T then (u i) ^ 2 else 0) :=
      sum_le_sum fun i _ ↦ by
        by_cases hiT : i.1 = T
        · rw [ite_eq_left hiT]
          have hb : bdry u i = Real.sqrt (1 - q) * u i := by simp [bdry, scBdry, hiT]
          rw [hb, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - q)]
          nlinarith [sq_nonneg (u i), hq_pos]
        · rw [ite_eq_right hiT]; simp [bdry, scBdry, hiT]
    have hsum_coeff :
        ∑ i : Fin d, (if i.1 = 0 then (u i) ^ 2 else 2 * (u i) ^ 2) +
        2 * ∑ i : Fin d, (if i.1 = T then 0 else (u i) ^ 2) +
        ∑ i : Fin d, (if i.1 = T then (u i) ^ 2 else 0) ≤
        4 * ∑ i : Fin d, (u i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      split_ifs <;> linarith [sq_nonneg (u i)]
    have hsplit : ∑ i : Fin d, ((if i.1 = 0 then (u i) ^ 2 else 2 * (u i) ^ 2) +
          (if h : i.1 = 0 then 0 else 2 * (u ⟨i.1 - 1, by omega⟩) ^ 2)) =
        ∑ i : Fin d, (if i.1 = 0 then (u i) ^ 2 else 2 * (u i) ^ 2) +
        2 * ∑ i : Fin d, (if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    linarith
  have hQ_opnorm : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖D.adjoint (D u) + bdry.adjoint (bdry u)‖ ≤ 4 * ‖u‖ := fun u ↦ by
    set w := D.adjoint (D u) + bdry.adjoint (bdry u)
    by_cases hw : ‖w‖ = 0
    · rw [hw]; positivity
    have hsq : ‖w‖ ^ 2 ≤ 4 * ‖u‖ * ‖w‖ := by
      have hcauchy : ‖D u‖ * ‖D w‖ + ‖bdry u‖ * ‖bdry w‖ ≤
          Real.sqrt (‖D u‖ ^ 2 + ‖bdry u‖ ^ 2) * Real.sqrt (‖D w‖ ^ 2 + ‖bdry w‖ ^ 2) := by
        have hnn1 : 0 ≤ ‖D u‖ ^ 2 + ‖bdry u‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hnn2 : 0 ≤ ‖D w‖ ^ 2 + ‖bdry w‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hnnL : 0 ≤ ‖D u‖ * ‖D w‖ + ‖bdry u‖ * ‖bdry w‖ :=
          add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hnnR : 0 ≤ Real.sqrt (‖D u‖ ^ 2 + ‖bdry u‖ ^ 2) *
            Real.sqrt (‖D w‖ ^ 2 + ‖bdry w‖ ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        refine (sq_le_sq₀ hnnL hnnR).mp ?_
        rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        nlinarith [sq_nonneg (‖D u‖ * ‖bdry w‖ - ‖bdry u‖ * ‖D w‖)]
      have hsr : Real.sqrt (4 * ‖u‖ ^ 2) * Real.sqrt (4 * ‖w‖ ^ 2) = 4 * ‖u‖ * ‖w‖ := by
        have h1 : Real.sqrt (4 * ‖u‖ ^ 2) = 2 * ‖u‖ := by
          rw [show (4 : ℝ) * ‖u‖ ^ 2 = (2 * ‖u‖) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))]
        have h2 : Real.sqrt (4 * ‖w‖ ^ 2) = 2 * ‖w‖ := by
          rw [show (4 : ℝ) * ‖w‖ ^ 2 = (2 * ‖w‖) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))]
        rw [h1, h2]; ring
      calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪D u, D w⟫_ℝ + ⟪bdry u, bdry w⟫_ℝ := by
            dsimp only [w]; rw [inner_add_left, D.adjoint_inner_left, bdry.adjoint_inner_left]
        _ ≤ ‖D u‖ * ‖D w‖ + ‖bdry u‖ * ‖bdry w‖ :=
            add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
        _ ≤ Real.sqrt (‖D u‖ ^ 2 + ‖bdry u‖ ^ 2) * Real.sqrt (‖D w‖ ^ 2 + ‖bdry w‖ ^ 2) := hcauchy
        _ ≤ Real.sqrt (4 * ‖u‖ ^ 2) * Real.sqrt (4 * ‖w‖ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt (hQ_energy u)) (Real.sqrt_le_sqrt (hQ_energy w))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 4 * ‖u‖ * ‖w‖ := hsr
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (lt_of_le_of_ne (norm_nonneg w)
      (Ne.symm hw))
  -- Exact stationarity `gE pE = 0`!
  have hgE_pE : gE pE = 0 := by
    ext j
    change c * (D.adjoint (D pE) + bdry.adjoint (bdry pE)) j + μ * pE j - (c * s) * e0 j = 0
    rw [hgE_coord_diff pE j]
    have hp_val : ∀ k : Fin d, pE k = s * q ^ (k.1 + 1) := fun _ ↦ rfl
    by_cases h0 : j.1 = 0 <;> by_cases hlt : j.1 + 1 < d
    · rw [dite_eq_left h0, dite_eq_left hlt]
      have he0 : e0 j = 1 := by simp [e0, scE0, Fin.ext_iff, h0]
      have hj0 : j.1 + 1 = 1 := by omega
      have hj1 : j.1 + 1 + 1 = 2 := by omega
      rw [he0, hp_val j, hp_val ⟨j.1 + 1, hlt⟩,
        show s * q ^ (j.1 + 1) = s * q ^ 1 by rw [hj0],
        show s * q ^ (j.1 + 1 + 1) = s * q ^ 2 by rw [hj1]]
      have hdiv : μ = (μ / c) * c := by field_simp [hc_pos.ne']
      rw [hdiv]
      calc c * (s * q ^ 1 - 0 + (s * q ^ 1 - s * q ^ 2)) + μ / c * c * (s * q ^ 1) - c * s * 1
          = c * s * ((2 + μ / c) * q - (q ^ 2 + 1)) := by ring
        _ = 0 := by rw [← hq_char]; ring
    · rw [dite_eq_left h0, dite_eq_right hlt]
      have he0 : e0 j = 1 := by simp [e0, scE0, Fin.ext_iff, h0]
      rw [he0, hp_val j, show j.1 + 1 = 1 by omega]
      have hdiv : μ = (μ / c) * c := by field_simp [hc_pos.ne']
      rw [hdiv]
      calc c * (s * q ^ 1 - 0 + (1 - q) * (s * q ^ 1)) + μ / c * c * (s * q ^ 1) - c * s * 1
          = c * s * ((2 + μ / c) * q - (q ^ 2 + 1)) := by ring
        _ = 0 := by rw [← hq_char]; ring
    · rw [dite_eq_right h0, dite_eq_left hlt]
      have he0 : e0 j = 0 := by
        dsimp [e0, scE0]; exact Pi.single_eq_of_ne (fun h ↦ h0 (congrArg Fin.val h)) _
      rw [he0, hp_val j, hp_val ⟨j.1 - 1, by omega⟩, hp_val ⟨j.1 + 1, hlt⟩]
      have h1 : j.1 - 1 + 1 = j.1 := by omega
      have h2 : j.1 + 1 + 1 = j.1 + 2 := by omega
      rw [h1, h2]
      have hdiv : μ = (μ / c) * c := by field_simp [hc_pos.ne']
      rw [hdiv]
      calc c * (s * q ^ (j.1 + 1) - s * q ^ j.1 + (s * q ^ (j.1 + 1) - s * q ^ (j.1 + 2))) +
            μ / c * c * (s * q ^ (j.1 + 1)) - c * s * 0
          = c * s * q ^ j.1 * ((2 + μ / c) * q - (q ^ 2 + 1)) := by ring
        _ = 0 := by rw [← hq_char]; ring
    · rw [dite_eq_right h0, dite_eq_right hlt]
      have he0 : e0 j = 0 := by
        dsimp [e0, scE0]; exact Pi.single_eq_of_ne (fun h ↦ h0 (congrArg Fin.val h)) _
      rw [he0, hp_val j, hp_val ⟨j.1 - 1, by omega⟩, show j.1 - 1 + 1 = j.1 by omega]
      have hdiv : μ = (μ / c) * c := by field_simp [hc_pos.ne']
      rw [hdiv]
      calc c * (s * q ^ (j.1 + 1) - s * q ^ j.1 + (1 - q) * (s * q ^ (j.1 + 1))) +
            μ / c * c * (s * q ^ (j.1 + 1)) - c * s * 0
          = c * s * q ^ j.1 * ((2 + μ / c) * q - (q ^ 2 + 1)) := by ring
        _ = 0 := by rw [← hq_char]; ring
  have hQ_symm : ∀ u₁ u₂,
      ⟪D.adjoint (D u₁) + bdry.adjoint (bdry u₁), u₂⟫_ℝ =
      ⟪D u₁, D u₂⟫_ℝ + ⟪bdry u₁, bdry u₂⟫_ℝ := fun u₁ u₂ ↦ by
    rw [inner_add_left, D.adjoint_inner_left, bdry.adjoint_inner_left]
  have hbase_quad : ∀ u : EuclideanSpace ℝ (Fin d),
      fE u = (c / 2) * (‖D (u - pE)‖ ^ 2 + ‖bdry (u - pE)‖ ^ 2) + (μ / 2) * ‖u - pE‖ ^ 2 := by
    intro u
    set h := u - pE
    have hu : u = pE + h := (add_sub_cancel pE u).symm
    have hgrad0 : c * (⟪D pE, D h⟫_ℝ + ⟪bdry pE, bdry h⟫_ℝ) + μ * ⟪pE, h⟫_ℝ -
        c * s * h ⟨0, by omega⟩ = 0 := by
      have hg0 : ⟪gE pE, h⟫_ℝ = 0 := by rw [hgE_pE, inner_zero_left]
      dsimp only [gE, scGE] at hg0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hQ_symm pE h] at hg0
      simpa [e0, scE0, EuclideanSpace.inner_single_left] using hg0
    dsimp only [fE, scFE, baseE, scBaseE]
    rw [hu, map_add, map_add, norm_add_sq_real (D pE) (D h), norm_add_sq_real (bdry pE) (bdry h),
      norm_add_sq_real pE h]
    change _ - _ = _
    have h0_add : (pE + h) ⟨0, by omega⟩ = pE ⟨0, by omega⟩ + h ⟨0, by omega⟩ := rfl
    rw [h0_add]
    linarith [hgrad0]
  have hgE_lip : LipschitzWith L gE := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : gE u₁ - gE u₂ =
        c • (D.adjoint (D (u₁ - u₂)) + bdry.adjoint (bdry (u₁ - u₂))) + μ • (u₁ - u₂) := by
      dsimp only [gE, scGE]
      simp only [map_sub, smul_sub, smul_add]
      abel
    rw [hsub]
    have hstep : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w v : E),
        ‖w‖ ≤ 4 * ‖v‖ → ‖c • w + μ • v‖ ≤ (L : ℝ) * ‖v‖ := fun w v hw ↦ by
      have h1 : ‖c • w + μ • v‖ ≤ ‖c • w‖ + ‖μ • v‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg hμ.le] at h1
      have h2 : c * ‖w‖ ≤ c * (4 * ‖v‖) := mul_le_mul_of_nonneg_left hw hc_pos.le
      have h3 : c * (4 * ‖v‖) + μ * ‖v‖ = (L : ℝ) * ‖v‖ := by dsimp only [c]; ring
      linarith
    exact hstep (D.adjoint (D (u₁ - u₂)) + bdry.adjoint (bdry (u₁ - u₂))) (u₁ - u₂) (hQ_opnorm _)
  exact ⟨hfE_deriv, hgE_coord_diff, hbase_quad, hgE_lip⟩

/-- **Unrestricted deterministic `μ`-strongly convex `L`-smooth first-order lower bound
(`[nesterov2018]`).**
On ANY real inner product space `H` of dimension at least `2 * T + 2` (or infinite-dimensional),
for ANY `0 < μ < L`, `R > 0`, and ANY arbitrary deterministic `T`-query algorithm `alg`, setting
`κ = L / μ` and `q = (√κ - 1) / (√κ + 1) ∈ (0, 1)`, there exist a `μ`-strongly convex `L`-smooth
function `f : H → ℝ`, its gradient `g : H → H`, a minimizer `p : H` with `‖p‖ = R`, and an
execution trace `x` of `alg` against `(f, g)` such that
`μ * R ^ 2 / 2 * (1 - q ^ 2) * q ^ (2 * T) ≤ f (x ⟨T, _⟩) - f p`.
This differs from `[nesterov2018]` by constructing an exact finite-dimensional boundary-penalized
chain with closed-form minimizer `p_k = s q^(k+1)` against arbitrary unrestricted deterministic
algorithms in any real inner product space of dimension `≥ 2 * T + 2` (or infinite-dimensional). -/
@[main_result, cite nesterov2018 "Unrestricted strongly convex first-order lower bound"
  (relation := adapted)]
theorem unrestricted_strongly_convex_lower_bound (T : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : 2 * T + 2 ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    {L : NNReal} {μ R : ℝ} (hμ : 0 < μ) (hμL : μ < (L : ℝ)) (hR : 0 < R)
    (alg : DeterministicFirstOrderAlg H T) :
    let q : ℝ := (Real.sqrt ((L : ℝ) / μ) - 1) / (Real.sqrt ((L : ℝ) / μ) + 1)
    ∃ (f : H → ℝ) (g : H → H) (p : H) (x : Fin (T + 1) → H),
      StrongConvexOn Set.univ μ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith L g ∧
      IsMinOn f Set.univ p ∧
      ‖p‖ = R ∧
      (∀ (k : ℕ) (hk : k ≤ T),
        x ⟨k, by omega⟩ = alg.query k hk fun j : Fin k ↦
          (x ⟨j.1, by omega⟩, f (x ⟨j.1, by omega⟩), g (x ⟨j.1, by omega⟩))) ∧
      μ * R ^ 2 / 2 * (1 - q ^ 2) * q ^ (2 * T) ≤ f (x ⟨T, by omega⟩) - f p := by
  intro q
  let d := T + 1
  let c := ((L : ℝ) - μ) / 4
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hκ_gt : 1 < (L : ℝ) / μ := (one_lt_div hμ).mpr hμL
  have hsqκ_gt : 1 < Real.sqrt ((L : ℝ) / μ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((L : ℝ) / μ) := Real.sqrt_lt_sqrt zero_le_one hκ_gt
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_char : q ^ 2 + 1 = (2 + μ / c) * q := by
    set r : ℝ := Real.sqrt ((L : ℝ) / μ)
    have hsq : r ^ 2 = (L : ℝ) / μ := Real.sq_sqrt (by positivity)
    have hμc : μ / c = 4 / (r ^ 2 - 1) := by
      rw [hsq]; dsimp only [c]; field_simp [hμ.ne', (sub_pos.mpr hμL).ne']
    have hq_eq : q = (r - 1) / (r + 1) := rfl
    have hden1 : r + 1 ≠ 0 := by linarith
    have hden2 : r ^ 2 - 1 ≠ 0 := by rw [hsq]; linarith
    rw [hμc, hq_eq]
    field_simp [hden1, hden2]
    ring
  let wnorm : ℝ := Real.sqrt (∑ i : Fin d, q ^ (2 * (i.1 + 1)))
  have hwn_pos : 0 < wnorm := by
    refine Real.sqrt_pos.mpr ?_
    refine Finset.sum_pos (fun i _ ↦ pow_pos hq_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let s : ℝ := R / wnorm
  have hs_pos : 0 < s := div_pos hR hwn_pos
  have hsn_eq : s ^ 2 * ∑ i : Fin d, q ^ (2 * (i.1 + 1)) = R ^ 2 := by
    dsimp only [s, wnorm]
    rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_pos.le _)]
    have hne : ∑ i : Fin d, q ^ (2 * (i.1 + 1)) ≠ 0 :=
      (Finset.sum_pos (fun i _ ↦ pow_pos hq_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'
    field_simp [hne]
  have hsn_ge : R ^ 2 * (1 - q ^ 2) / q ^ 2 ≤ s ^ 2 := by
    have hgeom : ∑ i : Fin d, q ^ (2 * (i.1 + 1)) ≤ q ^ 2 / (1 - q ^ 2) := by
      have hsum_eq : ∑ i : Fin d, q ^ (2 * (i.1 + 1)) =
          q ^ 2 * ∑ j ∈ Finset.range d, (q ^ 2) ^ j := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun i _ ↦ by
          rw [← pow_mul, show 2 * (i.1 + 1) = 2 + 2 * i.1 by ring, pow_add]
      rw [hsum_eq]
      have hnn : 0 ≤ q ^ 2 := sq_nonneg q
      have hlt : q ^ 2 < 1 := by nlinarith
      calc q ^ 2 * ∑ j ∈ Finset.range d, (q ^ 2) ^ j
          ≤ q ^ 2 * ∑' j : ℕ, (q ^ 2) ^ j := mul_le_mul_of_nonneg_left
              ((summable_geometric_of_lt_one hnn hlt).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hnn _))
              hnn
        _ = q ^ 2 / (1 - q ^ 2) := by
            rw [tsum_geometric_of_lt_one hnn hlt, div_eq_mul_inv]
    rw [div_le_iff₀ (pow_pos hq_pos 2)]
    have h1 : R ^ 2 * (1 - q ^ 2) ≤ s ^ 2 * q ^ 2 := by
      calc R ^ 2 * (1 - q ^ 2)
          = s ^ 2 * (∑ i : Fin d, q ^ (2 * (i.1 + 1))) * (1 - q ^ 2) := by rw [← hsn_eq]
        _ ≤ s ^ 2 * (q ^ 2 / (1 - q ^ 2)) * (1 - q ^ 2) := by
            have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith [hq_pos, hq_lt]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgeom (sq_nonneg s)) h1q
        _ = s ^ 2 * q ^ 2 := by field_simp [(by nlinarith : 1 - q ^ 2 ≠ 0)]
    exact h1
  let D := uqDiff d
  let bdry := scBdry T q
  let pE := scPE T s q
  let e0 := scE0 T
  let baseE := scBaseE T c μ s q
  let fE := scFE T c μ s q
  let gE := scGE T c μ s q
  obtain ⟨hfE_deriv, hgE_coord_diff, hbase_quad, hgE_lip⟩ :=
    sc_chain_quadratic_model T hμ hμL hq_pos hq_lt hq_char (s := s)
  -- Prefix-causal oracle matching `(f, g)` on any query with `⟪v i, z⟫ = 0` for `i ≥ k`.
  let oval : ∀ k : ℕ, (Fin (k + 1) → H) → H → ℝ := scOval T c μ s q (baseE pE)
  let ograd : ∀ k : ℕ, (Fin (k + 1) → H) → H → H := scOgrad T c μ s q
  obtain ⟨v, x, hv_on, horth, hq⟩ := exists_resisting_orthonormal_transcript hdim alg oval ograd
  let f : H → ℝ := fun z ↦ fE (orthoCoordsCLM v z) + (μ / 2) * ‖orthoPerpCLM v z‖ ^ 2
  let g : H → H := fun z ↦
    (∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i) + μ • orthoPerpCLM v z
  let p : H := ∑ i : Fin d, pE i • v i
  have hf_match : ∀ (j : ℕ) (hj : j ≤ T),
      oval j (fun r ↦ v ⟨r.1, by omega⟩) (x ⟨j, by omega⟩) = f (x ⟨j, by omega⟩) := by
    intro j hj
    set z := x ⟨j, by omega⟩
    have hzero : ∀ i : Fin d, j ≤ i.1 → ⟪v i, z⟫_ℝ = 0 := fun i hi ↦ horth i ⟨j, by omega⟩ hi
    have hproj_eq : orthoProj v z =
        ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩ := by
      rw [orthoProj]; symm
      calc ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), ⟪v i, z⟫_ℝ • v i :=
            Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) (fun r _ ↦ by simp; omega)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ = ∑ i : Fin d, ⟪v i, z⟫_ℝ • v i := by
            rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · rfl
            · rw [hzero i (by omega), zero_smul]
    have hD_norm : ‖D (orthoCoordsCLM v z)‖ ^ 2 =
        ∑ r ∈ Finset.range (j + 1),
          if hr : r ≤ j then
            (⟪v ⟨r, by omega⟩, z⟫_ℝ - if r = 0 then 0 else ⟪v ⟨r - 1, by omega⟩, z⟫_ℝ) ^ 2
          else 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, (D (orthoCoordsCLM v z) i) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), (D (orthoCoordsCLM v z) i) ^ 2 := by
            symm; rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · rw [uqDiff_apply_succ _ i (by omega), orthoCoordsCLM_apply, orthoCoordsCLM_apply,
                hzero i (by omega), hzero ⟨i.1 - 1, by omega⟩ (by dsimp; omega)]; ring
        _ = _ := Finset.sum_bij (fun i _ ↦ i.1)
              (fun i hi ↦ by
                simp only [Finset.mem_range]; have := (Finset.mem_filter.mp hi).2; omega)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun r hr ↦ by
                have hr' : r ≤ j := by simp only [Finset.mem_range] at hr; omega
                exact ⟨⟨r, by omega⟩, by simp [hr'], rfl⟩)
              (fun i hi ↦ by
                have hi' := (Finset.mem_filter.mp hi).2
                rw [dite_eq_left hi']
                by_cases h0 : i.1 = 0
                · rw [uqDiff_apply_zero _ i h0, ite_eq_left h0, orthoCoordsCLM_apply, sub_zero]
                · rw [uqDiff_apply_succ _ i h0, ite_eq_right h0, orthoCoordsCLM_apply,
                    orthoCoordsCLM_apply])
    have hB_norm : ‖bdry (orthoCoordsCLM v z)‖ ^ 2 =
        if j = T then (1 - q) * ⟪v ⟨j, by omega⟩, z⟫_ℝ ^ 2 else 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ i : Fin d, (bdry (orthoCoordsCLM v z) i) ^ 2 =
          if i.1 = T then (1 - q) * ⟪v i, z⟫_ℝ ^ 2 else 0 := fun i ↦ by
        by_cases hiT : i.1 = T
        · rw [ite_eq_left hiT]
          have hbi : bdry (orthoCoordsCLM v z) i = Real.sqrt (1 - q) * ⟪v i, z⟫_ℝ := by
            simp [bdry, scBdry, hiT, orthoCoordsCLM_apply]
          rw [hbi, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - q)]
        · rw [ite_eq_right hiT]; simp [bdry, scBdry, hiT]
      simp_rw [hterm]
      by_cases hjT : j = T
      · rw [ite_eq_left hjT]
        have heq_f : ∀ i : Fin d, (if i.1 = T then (1 - q) * ⟪v i, z⟫_ℝ ^ 2 else 0) =
            if i = ⟨j, by omega⟩ then (1 - q) * ⟪v ⟨j, by omega⟩, z⟫_ℝ ^ 2 else 0 := fun i ↦ by
          by_cases h : i = ⟨j, by omega⟩
          · subst h; simp [hjT]
          · rw [ite_eq_right h, ite_eq_right (fun hiT ↦ h (Fin.ext (by change i.1 = j; omega)))]
        simp_rw [heq_f]; simp
      · rw [ite_eq_right hjT]
        refine sum_eq_zero fun i _ ↦ ?_
        split_ifs with hiT
        · rw [hzero i (by omega)]; ring
        · rfl
    have hu_norm : ‖orthoCoordsCLM v z‖ ^ 2 = ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; symm
      calc ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), ⟪v i, z⟫_ℝ ^ 2 :=
            Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) (fun r _ ↦ by simp; omega)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ = ∑ i : Fin d, (orthoCoordsCLM v z i) ^ 2 := by
            rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · rw [orthoCoordsCLM_apply, hzero i (by omega)]; ring
    dsimp only [oval, scOval, f, fE, scFE, baseE, scBaseE]
    rw [orthoPerpCLM_apply, hproj_eq, hD_norm, hB_norm, hu_norm, orthoCoordsCLM_apply]
    ring
  have hg_match : ∀ (j : ℕ) (hj : j ≤ T),
      ograd j (fun r ↦ v ⟨r.1, by omega⟩) (x ⟨j, by omega⟩) = g (x ⟨j, by omega⟩) := by
    intro j hj
    set z := x ⟨j, by omega⟩
    have hzero : ∀ i : Fin d, j ≤ i.1 → ⟪v i, z⟫_ℝ = 0 := fun i hi ↦ horth i ⟨j, by omega⟩ hi
    have hproj_eq : orthoProj v z =
        ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩ := by
      rw [orthoProj]; symm
      calc ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), ⟪v i, z⟫_ℝ • v i :=
            Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) (fun r _ ↦ by simp; omega)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ = ∑ i : Fin d, ⟪v i, z⟫_ℝ • v i := by
            rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · rfl
            · rw [hzero i (by omega), zero_smul]
    have hgsum : ∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i =
        ∑ r : Fin (j + 1),
          (c * ((⟪v ⟨r.1, by omega⟩, z⟫_ℝ -
            if r.1 = 0 then 0 else ⟪v ⟨r.1 - 1, by omega⟩, z⟫_ℝ) +
            if h : r.1 + 1 ≤ j then ⟪v ⟨r.1, by omega⟩, z⟫_ℝ - ⟪v ⟨r.1 + 1, by omega⟩, z⟫_ℝ
            else if r.1 = T then (1 - q) * ⟪v ⟨r.1, by omega⟩, z⟫_ℝ
            else ⟪v ⟨r.1, by omega⟩, z⟫_ℝ) +
            μ * ⟪v ⟨r.1, by omega⟩, z⟫_ℝ -
            if r.1 = 0 then c * s else 0) • v ⟨r.1, by omega⟩ := by
      calc ∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j),
              gE (orthoCoordsCLM v z) i • v i := by
            symm; rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · have hi_gt : j < i.1 := by omega
              have hval : gE (orthoCoordsCLM v z) i = 0 := by
                change c * (D.adjoint (D (orthoCoordsCLM v z)) +
                    bdry.adjoint (bdry (orthoCoordsCLM v z))) i +
                  μ * orthoCoordsCLM v z i - (c * s) * e0 i = 0
                rw [hgE_coord_diff, orthoCoordsCLM_apply, hzero i (by omega),
                  dite_eq_right (by omega), orthoCoordsCLM_apply,
                  hzero ⟨i.1 - 1, by omega⟩ (by dsimp; omega)]
                have he0 : e0 i = 0 := by
                  dsimp [e0, scE0]
                  exact Pi.single_eq_of_ne (fun h ↦ by
                    have hv : i.1 = 0 := congrArg Fin.val h; omega) _
                rw [he0]
                by_cases hlt : i.1 + 1 < d
                · rw [dite_eq_left hlt, orthoCoordsCLM_apply,
                    hzero ⟨i.1 + 1, hlt⟩ (by dsimp; omega)]; ring
                · rw [dite_eq_right hlt]; ring
              rw [hval, zero_smul]
        _ = _ := by
            symm
            refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) (fun r _ ↦ by simp; omega)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩) fun r _ ↦ ?_
            congr 1
            change _ = c * (D.adjoint (D (orthoCoordsCLM v z)) +
                bdry.adjoint (bdry (orthoCoordsCLM v z))) ⟨r.1, by omega⟩ +
              μ * orthoCoordsCLM v z ⟨r.1, by omega⟩ - (c * s) * e0 ⟨r.1, by omega⟩
            rw [hgE_coord_diff, orthoCoordsCLM_apply]
            have h0_eq :
                (if h0 : r.1 = 0 then (0 : ℝ) else orthoCoordsCLM v z ⟨r.1 - 1, by omega⟩) =
                if r.1 = 0 then 0 else ⟪v ⟨r.1 - 1, by omega⟩, z⟫_ℝ := by
              by_cases h0 : r.1 = 0 <;> simp [h0, orthoCoordsCLM_apply]
            have he0_eq : (c * s) * e0 ⟨r.1, by omega⟩ = if r.1 = 0 then c * s else 0 := by
              by_cases h0 : r.1 = 0
              · simp [e0, scE0, h0]
              · simp [e0, scE0, h0, Fin.ext_iff]
            rw [h0_eq, he0_eq]
            by_cases h1 : r.1 + 1 ≤ j
            · rw [dite_eq_left h1, dite_eq_left (show r.1 + 1 < d by omega), orthoCoordsCLM_apply]
            · rw [dite_eq_right h1]
              by_cases h2 : r.1 + 1 < d
              · rw [dite_eq_left h2, ite_eq_right (show r.1 ≠ T by omega), orthoCoordsCLM_apply,
                  hzero ⟨r.1 + 1, h2⟩ (by dsimp; omega), sub_zero]
              · rw [dite_eq_right h2, ite_eq_left (show r.1 = T by omega)]
    dsimp only [ograd, scOgrad, g]
    rw [orthoPerpCLM_apply, hproj_eq, hgsum]
  have hcoord_p : ∀ i : Fin d, orthoCoordsCLM v p i = pE i := fun i ↦ by
    rw [orthoCoordsCLM_apply]; dsimp only [p]; rw [inner_sum]
    have heq : ∑ j : Fin d, ⟪v i, pE j • v j⟫_ℝ = ∑ j : Fin d, if i = j then pE i else 0 :=
      sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_right, (orthonormal_iff_ite.mp hv_on _ _)]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
    rw [heq, Finset.sum_ite_eq Finset.univ i]; simp
  have hperp_p : orthoPerpCLM v p = 0 := by
    rw [orthoPerpCLM_apply, orthoProj]
    have heq : ∑ i : Fin d, ⟪v i, p⟫_ℝ • v i = p := by
      calc ∑ i : Fin d, ⟪v i, p⟫_ℝ • v i
          = ∑ i : Fin d, pE i • v i :=
            sum_congr rfl fun i _ ↦ by rw [← orthoCoordsCLM_apply, hcoord_p i]
        _ = p := rfl
    rw [heq, sub_self]
  have hfp : f p = 0 := by
    have hcp : orthoCoordsCLM v p = pE := by ext i; exact hcoord_p i
    simp [f, fE, scFE, scBaseE, pE, hcp, hperp_p]
  have hpn : ‖p‖ = R := by
    refine (sq_eq_sq₀ (norm_nonneg p) hR.le).mp ?_
    rw [← norm_sq_orthoCoords_add_perp hv_on p, hperp_p, norm_zero, zero_pow two_ne_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq]
    have heq : ∑ i : Fin d, (orthoCoordsCLM v p i) ^ 2 =
        s ^ 2 * ∑ i : Fin d, q ^ (2 * (i.1 + 1)) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [hcoord_p i]; change (s * q ^ (i.1 + 1)) ^ 2 = _; rw [mul_pow, ← pow_mul]
      congr 2; ring
    rw [heq, hsn_eq]
  have hf_sc : StrongConvexOn Set.univ μ f := by
    refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    have hsq_id : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
        (u₁ u₂ : G), α * ‖u₁‖ ^ 2 + β * ‖u₂‖ ^ 2 - ‖α • u₁ + β • u₂‖ ^ 2 =
          α * β * ‖u₁ - u₂‖ ^ 2 := fun u₁ u₂ ↦ by
      have hβ' : β = 1 - α := by linarith
      subst hβ'
      rw [norm_add_sq_real (α • u₁) ((1 - α) • u₂), norm_sub_sq_real u₁ u₂,
        norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hsq_idH : ∀ (u₁ u₂ : H), α * ‖u₁‖ ^ 2 + β * ‖u₂‖ ^ 2 - ‖α • u₁ + β • u₂‖ ^ 2 =
          α * β * ‖u₁ - u₂‖ ^ 2 := fun u₁ u₂ ↦ by
      have hβ' : β = 1 - α := by linarith
      subst hβ'
      rw [norm_add_sq_real (α • u₁) ((1 - α) • u₂), norm_sub_sq_real u₁ u₂,
        norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h1 := hsq_id (D (orthoCoordsCLM v (a - p))) (D (orthoCoordsCLM v (b - p)))
    have h2 := hsq_id (bdry (orthoCoordsCLM v (a - p))) (bdry (orthoCoordsCLM v (b - p)))
    have h3 := hsq_id (orthoCoordsCLM v (a - p)) (orthoCoordsCLM v (b - p))
    have h4 := hsq_idH (orthoPerpCLM v a) (orthoPerpCLM v b)
    have hcp : orthoCoordsCLM v p = pE := by ext i; exact hcoord_p i
    have hf_eq : ∀ z, f z = (c / 2) * (‖D (orthoCoordsCLM v (z - p))‖ ^ 2 +
        ‖bdry (orthoCoordsCLM v (z - p))‖ ^ 2) +
        (μ / 2) * (‖orthoCoordsCLM v (z - p)‖ ^ 2 + ‖orthoPerpCLM v z‖ ^ 2) := fun z ↦ by
      dsimp only [f, fE, c, D, bdry, pE]
      rw [hbase_quad]
      have hsub : orthoCoordsCLM v z - scPE T s q = orthoCoordsCLM v (z - p) := by
        rw [map_sub, hcp]
      rw [hsub]; ring
    have hcomb_p : α • a + β • b - p = α • (a - p) + β • (b - p) := by
      have hp : α • p + β • p = p := by rw [← add_smul, hαβ, one_smul]
      rw [smul_sub, smul_sub]
      calc α • a + β • b - p = α • a + β • b - (α • p + β • p) := by rw [hp]
        _ = _ := by abel
    rw [hf_eq, hf_eq, hf_eq, hcomb_p, map_add, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
    have hpyth : ‖orthoCoordsCLM v (a - p) - orthoCoordsCLM v (b - p)‖ ^ 2 +
        ‖orthoPerpCLM v a - orthoPerpCLM v b‖ ^ 2 = ‖a - b‖ ^ 2 := by
      have h1 : orthoCoordsCLM v (a - p) - orthoCoordsCLM v (b - p) = orthoCoordsCLM v (a - b) := by
        rw [← map_sub]; congr 1; abel
      have h2 : orthoPerpCLM v a - orthoPerpCLM v b = orthoPerpCLM v (a - b) := (map_sub _ _ _).symm
      rw [h1, h2, norm_sq_orthoCoords_add_perp hv_on]
    have h1' := congrArg (fun x ↦ (c / 2) * x) h1
    have h2' := congrArg (fun x ↦ (c / 2) * x) h2
    have h3' := congrArg (fun x ↦ (μ / 2) * x) h3
    have h4' := congrArg (fun x ↦ (μ / 2) * x) h4
    have hD_nn : 0 ≤ (c / 2) *
        (α * β * ‖D (orthoCoordsCLM v (a - p)) - D (orthoCoordsCLM v (b - p))‖ ^ 2) := by positivity
    have hB_nn : 0 ≤ (c / 2) *
        (α * β * ‖bdry (orthoCoordsCLM v (a - p)) - bdry (orthoCoordsCLM v (b - p))‖ ^ 2) := by
      positivity
    have hμ_eq : (μ / 2) * (α * β * ‖orthoCoordsCLM v (a - p) - orthoCoordsCLM v (b - p)‖ ^ 2) +
        (μ / 2) * (α * β * ‖orthoPerpCLM v a - orthoPerpCLM v b‖ ^ 2) =
        α * β * (μ / 2) * ‖a - b‖ ^ 2 := by
      rw [← mul_add, ← mul_add, hpyth]; ring
    simp only [smul_eq_mul]
    linarith [h1', h2', h3', h4', hD_nn, hB_nn, hμ_eq]
  refine ⟨f, g, p, x, hf_sc, fun z ↦ hasFDerivAt_orthoExt hv_on hfE_deriv μ z,
    lipschitzWith_orthoExt hv_on hgE_lip hμ.le hμL.le, ?_, hpn, ?_, ?_⟩
  · intro z _; change f p ≤ f z; rw [hfp]
    dsimp only [f, fE]; rw [hbase_quad]; positivity
  · intro k hk
    rw [hq k hk]
    congr 1; funext j
    dsimp only
    rw [hf_match j.1 (by omega), hg_match j.1 (by omega)]
  · rw [hfp, sub_zero]
    set z := x ⟨T, by omega⟩
    have hz_last : ⟪v ⟨T, by omega⟩, z⟫_ℝ = 0 := horth ⟨T, by omega⟩ ⟨T, by omega⟩ le_rfl
    have hcp : orthoCoordsCLM v p = pE := by ext i; exact hcoord_p i
    have hge_sq : (pE ⟨T, by omega⟩) ^ 2 ≤ ‖orthoCoordsCLM v z - pE‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm := Finset.single_le_sum (f := fun i : Fin d ↦ (orthoCoordsCLM v z i - pE i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨T, by omega⟩ : Fin d))
      rw [orthoCoordsCLM_apply, hz_last, zero_sub, neg_sq] at hterm
      exact hterm
    have hfz : (μ / 2) * ‖orthoCoordsCLM v z - pE‖ ^ 2 ≤ f z := by
      dsimp only [f, fE]; rw [hbase_quad]
      have h1 : 0 ≤ (c / 2) * (‖D (orthoCoordsCLM v z - pE)‖ ^ 2 +
          ‖bdry (orthoCoordsCLM v z - pE)‖ ^ 2) := by positivity
      have h2 : 0 ≤ (μ / 2) * ‖orthoPerpCLM v z‖ ^ 2 := by positivity
      dsimp only [c, D, bdry, pE] at h1 ⊢
      linarith
    calc μ * R ^ 2 / 2 * (1 - q ^ 2) * q ^ (2 * T)
        = (μ / 2) * (R ^ 2 * (1 - q ^ 2) / q ^ 2 * q ^ (2 * (T + 1))) := by
          rw [show 2 * (T + 1) = 2 * T + 2 by ring, pow_add]
          field_simp [hq_pos.ne']
      _ ≤ (μ / 2) * (s ^ 2 * q ^ (2 * (T + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsn_ge (pow_nonneg hq_pos.le _)) (by positivity)
      _ = (μ / 2) * (pE ⟨T, by omega⟩) ^ 2 := by
          change _ = (μ / 2) * (s * q ^ (T + 1)) ^ 2
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (μ / 2) * ‖orthoCoordsCLM v z - pE‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hge_sq (by positivity)
      _ ≤ f z := hfz

end StronglyConvexLowerBound

end OptimizationDynamics
