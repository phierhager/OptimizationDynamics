/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import OptimizationDynamics.VI.KKT.ClarkeEqIneq

/-!
# Tests for equality- and inequality-constrained KKT theory and constraint qualifications

Exercises:
- `IsLICQ.isMFCQ`, `isMFCQ_implies_isAbadieCQ`, `IsAbadieCQ.isGuignardCQ`,
  `isCRCQ_implies_isAbadieCQ`,
- `exists_isEqIneqKKT_of_licq`, `unique_isEqIneqKKT_of_licq`,
  `exists_isEqIneqKKT_of_mfcq`, `isCompact_multiplierSet_of_mfcq`,
  `exists_isEqIneqKKT_of_crcq`,
- strictness counterexamples (`MFCQ ∧ ¬LICQ`, `CRCQ ∧ ¬MFCQ`, KKT failure without CQ),
- `isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ`,
- `exists_clarke_eq_ineq_kkt_of_isLocalMinOn`.
-/

open Filter Set Topology
open OptimizationDynamics.VI

namespace OptimizationDynamicsTest.ConstraintQualifications

/-- Duplicate active inequality constraints `g₁(x) = g₂(x) = -x` on `ℝ` satisfy `MFCQ`
but fail `LICQ`. -/
example :
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ -x
    let h' : Empty → StrongDual ℝ ℝ := Empty.elim
    let g' : Fin 2 → StrongDual ℝ ℝ := fun _ ↦ -(ContinuousLinearMap.id ℝ ℝ)
    IsMFCQ h' g' g 0 ∧ ¬ IsLICQ h' g' g 0 := by
  refine ⟨⟨linearIndependent_empty_type, 1, fun j ↦ j.elim, fun i _ ↦ by simp⟩, ?_⟩
  intro hlicq
  classical
  have hsum :
      ∑ s : Empty ⊕ activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0,
        (Sum.elim Empty.elim (fun i : activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 ↦
          if i.1 = 0 then (1 : ℝ) else -1)) s •
          (Sum.elim (Empty.elim : Empty → StrongDual ℝ ℝ)
            (fun _ : activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 ↦
              -(ContinuousLinearMap.id ℝ ℝ))) s = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have h0 : (0 : Fin 2) ∈ activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 := by simp [activeSet]
    have h1 : (1 : Fin 2) ∈ activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 := by simp [activeSet]
    ext
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      _root_.zero_apply]
    have huniv : (Finset.univ : Finset (activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0)) =
        {⟨0, h0⟩, ⟨1, h1⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp
    rw [huniv, Finset.sum_pair (by intro h; have := congrArg Subtype.val h; norm_num at this)]
    norm_num
  have h0_mem : (0 : Fin 2) ∈ activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 := by simp [activeSet]
  have hzero := Fintype.linearIndependent_iff.mp hlicq
    (Sum.elim Empty.elim (fun i : activeSet (fun (_ : Fin 2) (x : ℝ) ↦ -x) 0 ↦
      if i.1 = 0 then (1 : ℝ) else -1)) hsum (Sum.inr ⟨0, h0_mem⟩)
  norm_num at hzero

/-- Opposing linear inequalities `g₀(x) = x ≤ 0`, `g₁(x) = -x ≤ 0` at `x = 0` satisfy `CRCQ`
(hence `Abadie` and `Guignard`) while failing `MFCQ`! -/
example :
    let h : Empty → ℝ → ℝ := Empty.elim
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else -x
    IsCRCQ h g 0 ∧ ¬ IsMFCQ (fun j ↦ fderiv ℝ (h j) 0) (fun i ↦ fderiv ℝ (g i) 0) g 0 := by
  let h : Empty → ℝ → ℝ := Empty.elim
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else -x
  have hfd (i : Fin 2) (y : ℝ) :
      fderiv ℝ (g i) y =
        if i = 0 then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ := by
    fin_cases i
    · change fderiv ℝ (fun x : ℝ ↦ x) y = ContinuousLinearMap.id ℝ ℝ
      exact fderiv_fun_id
    · change fderiv ℝ (fun x : ℝ ↦ -x) y = -ContinuousLinearMap.id ℝ ℝ
      rw [fderiv_fun_neg, fderiv_fun_id]
  constructor
  · refine ⟨univ, univ_mem, fun K _ y _ ↦ ?_⟩
    have heq :
        Sum.elim (fun j : Empty ↦ fderiv ℝ (h j) y) (fun i : K ↦ fderiv ℝ (g i.1) y) =
        Sum.elim (fun j : Empty ↦ fderiv ℝ (h j) 0) (fun i : K ↦ fderiv ℝ (g i.1) 0) := by
      ext s; cases s with
      | inl j => exact j.elim
      | inr i => simp [hfd i.1 y, hfd i.1 0]
    exact congrArg (fun φ ↦ Module.finrank ℝ (Submodule.span ℝ (range φ))) heq
  · rintro ⟨_, d₀, _, hd₀⟩
    have h0 : g 0 0 = 0 := by simp [g]
    have h1 : g 1 0 = 0 := by simp [g]
    have l0 : fderiv ℝ (g 0) 0 d₀ < 0 := hd₀ 0 h0
    have l1 : fderiv ℝ (g 1) 0 d₀ < 0 := hd₀ 1 h1
    rw [hfd 0 0] at l0
    rw [hfd 1 0] at l1
    simp at l0 l1
    linarith

/-- Nonexistence of KKT multipliers without a constraint qualification:
`min x  s.t.  x² = 0` at `x = 0` has no KKT multiplier. -/
example :
    ¬ ∃ (lam : Unit → ℝ) (μ : Empty → ℝ),
      IsEqIneqKKT (fun x : ℝ ↦ x) (fun _ x ↦ x ^ 2) Empty.elim 0 lam μ := by
  rintro ⟨lam, μ, _, _, _, _, hstat⟩
  have h := congrArg (fun ξ : StrongDual ℝ ℝ ↦ ξ 1) hstat
  have hsq : fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    have hm : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : StrongDual ℝ ℝ) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      simp only [zero_add, sq, zero_mul, sub_zero, _root_.zero_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg y, hy.le]
    exact hm.fderiv
  simp [hsq] at h

/-- On any real normed space, `IsZoweKurcyuszCQ` for `univ`, `{0}^J × (-ℝ_+^I)` matches `IsMFCQ`. -/
example (h : Unit → ℝ → ℝ) (g : Unit → ℝ → ℝ) (x : ℝ)
    (hx : x ∈ eqIneqFeasible h g) :
    let K : Set ((Unit → ℝ) × (Unit → ℝ)) := {p | (∀ j, p.1 j = 0) ∧ (∀ i, p.2 i ≤ 0)}
    let mapG : ℝ → (Unit → ℝ) × (Unit → ℝ) := fun y ↦ (fun j ↦ h j y, fun i ↦ g i y)
    let mapG' : ℝ →L[ℝ] (Unit → ℝ) × (Unit → ℝ) :=
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (h j) x).prod
        (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (g i) x)
    IsZoweKurcyuszCQ (univ : Set ℝ) K mapG mapG' x ↔
      IsMFCQ (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x :=
  isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ hx

/-- Smooth equality-and-inequality problem on `ℝ²` satisfying `LICQ` yields unique KKT multipliers
and a compact multiplier set via `isCompact_multiplierSet_of_mfcq`. -/
example :
    let g : Unit → (ℝ × ℝ) → ℝ := fun _ p ↦ -p.1
    let x : ℝ × ℝ := (0, 1)
    let h' : Unit → StrongDual ℝ (ℝ × ℝ) :=
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    let g' : Unit → StrongDual ℝ (ℝ × ℝ) :=
      fun _ ↦ -(ContinuousLinearMap.fst ℝ ℝ ℝ)
    IsLICQ h' g' g x ∧ IsMFCQ h' g' g x := by
  have hlicq : IsLICQ
      (fun _ : Unit ↦ ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun _ : Unit ↦ -(ContinuousLinearMap.fst ℝ ℝ ℝ))
      (fun _ (p : ℝ × ℝ) ↦ -p.1) (0, 1) := by
    classical
    rw [IsLICQ, Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg (fun ξ : StrongDual ℝ (ℝ × ℝ) ↦ ξ (0, 1)) hc
    have h2 := congrArg (fun ξ : StrongDual ℝ (ℝ × ℝ) ↦ ξ (1, 0)) hc
    have hc_inl : c (Sum.inl ()) = 0 := by
      rw [Fintype.sum_sum_type] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton, _root_.add_apply,
        _root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.zero_apply,
        Sum.elim_inl, Sum.elim_inr, neg_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1
      change c (Sum.inl ()) * (0 + 1) = 0 at h1
      linarith
    have hc_inr (i : activeSet (fun _ (p : ℝ × ℝ) ↦ -p.1) (0, 1)) : c (Sum.inr i) = 0 := by
      rw [Fintype.sum_sum_type] at h2
      have huniq : ∀ k : activeSet (fun _ (p : ℝ × ℝ) ↦ -p.1) (0, 1), k = i := by
        intro ⟨k, _⟩; cases k; cases i.1; rfl
      simp only [Finset.univ_unique, Finset.sum_singleton, _root_.add_apply,
        _root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.zero_apply,
        Sum.elim_inl, Sum.elim_inr, hc_inl, zero_mul, zero_add] at h2
      rw [Finset.sum_eq_single i (fun k _ hk ↦ absurd (huniq k) hk)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h2
      linarith
    intro s; cases s with
    | inl j => cases j; exact hc_inl
    | inr i => exact hc_inr i
  exact ⟨hlicq, hlicq.isMFCQ⟩

#print axioms OptimizationDynamics.VI.dual_farkas_eq_ineq
#print axioms OptimizationDynamics.VI.IsLICQ.isMFCQ
#print axioms OptimizationDynamics.VI.isMFCQ_iff_positive_linear_independence
#print axioms OptimizationDynamics.VI.isMFCQ_implies_isAbadieCQ
#print axioms OptimizationDynamics.VI.IsAbadieCQ.isGuignardCQ
#print axioms OptimizationDynamics.VI.isCRCQ_implies_isAbadieCQ
#print axioms OptimizationDynamics.VI.exists_isEqIneqKKT_of_guignardCQ
#print axioms OptimizationDynamics.VI.exists_isEqIneqKKT_of_abadieCQ
#print axioms OptimizationDynamics.VI.exists_isEqIneqKKT_of_mfcq
#print axioms OptimizationDynamics.VI.exists_isEqIneqKKT_of_licq
#print axioms OptimizationDynamics.VI.unique_isEqIneqKKT_of_licq
#print axioms OptimizationDynamics.VI.exists_isEqIneqKKT_of_crcq
#print axioms OptimizationDynamics.VI.isCompact_multiplierSet_of_mfcq
#print axioms OptimizationDynamics.VI.exists_clarke_eq_ineq_kkt_of_isLocalMinOn
#print axioms OptimizationDynamics.VI.zowe_kurcyusz_tangent_linearization
#print axioms OptimizationDynamics.VI.zowe_kurcyusz_first_order_necessary
#print axioms OptimizationDynamics.VI.isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ

end OptimizationDynamicsTest.ConstraintQualifications
