/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Variational
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Dynamics.MonotoneFlow.Semigroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.MonotoneFlow.ImplicitEuler
import OptimizationDynamics.Dynamics.MonotoneFlow.Integral

/-!
# Variational second-order hyperbolic evolution and wave semigroup

Given Hilbert spaces `V` and `H`, a continuous injective dense-range embedding `ι : V →L[ℝ] H`,
a symmetric coercive continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`, and a damping
coefficient `γ ≥ 0`, we formulate the damped/conservative second-order wave equation

  `y''(t) + γ y'(t) + A y(t) = g(t)`

as a first-order evolution `x'(t) + M x(t) = (0, g(t))` on the energy Hilbert space
`EnergySpace H ha_symm ha` (`V × H` with inner product `a u₁ u₂ + ⟪v₁, v₂⟫_H`).

Main results:
- Construction of the complete energy Hilbert space `EnergySpace`.
- Maximal monotonicity and dense domain of the wave operator `waveOperator`.
- Construction of the linear contraction `waveSemigroup`, energy dissipation identity
  (and exact energy conservation `‖W(t) x‖ = ‖x‖` when `γ = 0`), and the time-reversal
  adjoint identity `(W(t)).adjoint = timeFlip ∘L W(t) ∘L timeFlip`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.SetValuedOperator
open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Hyperbolic

/-- Symmetry predicate for a continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`. -/
def IsSymmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ u v : V, a u v = a v u

section EnergySpace

/-- First-order state `(y, z) ∈ V × H` equipped with the energy Hilbert structure determined
by symmetric coercive `a : V →L[ℝ] V →L[ℝ] ℝ` and the `H`-inner product. -/
@[ext]
structure EnergySpace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) {a : V →L[ℝ] V →L[ℝ] ℝ} (_ha_symm : IsSymmetric a) (_ha : IsCoercive a) where
  /-- Position component in `V`. -/
  pos : V
  /-- Velocity component in `H`. -/
  vel : H

section BuildInstances

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)

/-- Additive commutative group structure on `EnergySpace`. -/
@[instance_reducible]
def energyAddCommGroup : AddCommGroup (EnergySpace H ha_symm ha) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.pos + y.pos, x.vel + y.vel⟩
  neg x := ⟨-x.pos, -x.vel⟩
  sub x y := ⟨x.pos - y.pos, x.vel - y.vel⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  nsmul n x := ⟨n • x.pos, n • x.vel⟩
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul z x := ⟨z • x.pos, z • x.vel⟩
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    · change ((n : ℤ) + 1) • x.pos = (n : ℤ) • x.pos + x.pos
      rw [add_zsmul, one_zsmul]
    · change ((n : ℤ) + 1) • x.vel = (n : ℤ) • x.vel + x.vel
      rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext
    · change (Int.negSucc n) • x.pos = -((n.succ : ℤ) • x.pos)
      rw [Int.negSucc_eq, neg_zsmul]
      rfl
    · change (Int.negSucc n) • x.vel = -((n.succ : ℤ) • x.vel)
      rw [Int.negSucc_eq, neg_zsmul]
      rfl
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _

attribute [local instance] energyAddCommGroup

/-- Real scalar module structure on `EnergySpace`. -/
@[instance_reducible]
def energyModule : Module ℝ (EnergySpace H ha_symm ha) where
  smul c x := ⟨c • x.pos, c • x.vel⟩
  one_smul x := by ext <;> exact one_smul _ _
  mul_smul c d x := by ext <;> exact mul_smul _ _ _
  smul_zero c := by ext <;> exact smul_zero _
  smul_add c x y := by ext <;> exact smul_add _ _ _
  add_smul c d x := by ext <;> exact add_smul _ _ _
  zero_smul x := by ext <;> exact zero_smul _ _

attribute [local instance] energyModule

/-- Real inner-product core on `EnergySpace` induced by the coercive bilinear form `a`. -/
@[instance_reducible]
def energyCore : InnerProductSpace.Core ℝ (EnergySpace H ha_symm ha) where
  inner x y := a x.pos y.pos + ⟪x.vel, y.vel⟫_ℝ
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial, ha_symm y.pos x.pos, real_inner_comm]
  re_inner_nonneg x := by
    have ⟨c, hc, hco⟩ := ha
    have ha_nn : 0 ≤ a x.pos x.pos := by
      nlinarith [hco x.pos, sq_nonneg ‖x.pos‖, hc]
    have hv_nn : 0 ≤ ⟪x.vel, x.vel⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    exact add_nonneg ha_nn hv_nn
  add_left x y z := by
    change a (x.pos + y.pos) z.pos + ⟪x.vel + y.vel, z.vel⟫_ℝ =
      (a x.pos z.pos + ⟪x.vel, z.vel⟫_ℝ) + (a y.pos z.pos + ⟪y.vel, z.vel⟫_ℝ)
    simp only [map_add, add_apply, inner_add_left]
    ring
  smul_left x y c := by
    change a (c • x.pos) y.pos + ⟪c • x.vel, y.vel⟫_ℝ =
      starRingEnd ℝ c * (a x.pos y.pos + ⟪x.vel, y.vel⟫_ℝ)
    simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left,
      starRingEnd_apply, star_trivial]
    ring
  definite x hx := by
    have ⟨c, hc, hco⟩ := ha
    have ha_nn : 0 ≤ a x.pos x.pos := by
      nlinarith [hco x.pos, sq_nonneg ‖x.pos‖, hc]
    have hv_nn : 0 ≤ ⟪x.vel, x.vel⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    have h1 : a x.pos x.pos = 0 := by linarith
    have h2 : ⟪x.vel, x.vel⟫_ℝ = 0 := by linarith
    have hpos_sq : ‖x.pos‖ ^ 2 ≤ 0 := by
      nlinarith [hco x.pos]
    have hpos : x.pos = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpos_sq (sq_nonneg _)))
    have hvel : x.vel = 0 := inner_self_eq_zero.mp h2
    ext <;> change _ = 0 <;> simp [hpos, hvel]

noncomputable instance instEnergyNormedAddCommGroup :
    NormedAddCommGroup (EnergySpace H ha_symm ha) :=
  (energyCore ha_symm ha).toNormedAddCommGroup

noncomputable instance instEnergyInnerProductSpace :
    InnerProductSpace ℝ (EnergySpace H ha_symm ha) :=
  InnerProductSpace.ofCore (energyCore ha_symm ha).toCore

end BuildInstances

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)

@[simp] theorem zero_pos : (0 : EnergySpace H ha_symm ha).pos = 0 := rfl
@[simp] theorem zero_vel : (0 : EnergySpace H ha_symm ha).vel = 0 := rfl
@[simp] theorem add_pos (x y : EnergySpace H ha_symm ha) : (x + y).pos = x.pos + y.pos := rfl
@[simp] theorem add_vel (x y : EnergySpace H ha_symm ha) : (x + y).vel = x.vel + y.vel := rfl
@[simp] theorem neg_pos (x : EnergySpace H ha_symm ha) : (-x).pos = -x.pos := rfl
@[simp] theorem neg_vel (x : EnergySpace H ha_symm ha) : (-x).vel = -x.vel := rfl
@[simp] theorem sub_pos (x y : EnergySpace H ha_symm ha) : (x - y).pos = x.pos - y.pos := rfl
@[simp] theorem sub_vel (x y : EnergySpace H ha_symm ha) : (x - y).vel = x.vel - y.vel := rfl
@[simp] theorem smul_pos (c : ℝ) (x : EnergySpace H ha_symm ha) :
    (c • x).pos = c • x.pos := rfl
@[simp] theorem smul_vel (c : ℝ) (x : EnergySpace H ha_symm ha) :
    (c • x).vel = c • x.vel := rfl

@[simp]
theorem energy_inner_def (x y : EnergySpace H ha_symm ha) :
    ⟪x, y⟫_ℝ = a x.pos y.pos + ⟪x.vel, y.vel⟫_ℝ := rfl

theorem energy_norm_sq (x : EnergySpace H ha_symm ha) :
    ‖x‖ ^ 2 = a x.pos x.pos + ‖x.vel‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, energy_inner_def, real_inner_self_eq_norm_sq]

theorem energy_norm_bounds (x : EnergySpace H ha_symm ha) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      c₁ * (‖x.pos‖ ^ 2 + ‖x.vel‖ ^ 2) ≤ ‖x‖ ^ 2 ∧
      ‖x‖ ^ 2 ≤ c₂ * (‖x.pos‖ ^ 2 + ‖x.vel‖ ^ 2) := by
  let c := ha.choose
  have hc : 0 < c := ha.choose_spec.1
  have hco := ha.choose_spec.2
  refine ⟨min c 1, max ‖a‖ 1, lt_min hc one_pos, lt_max_of_lt_right one_pos, ?_, ?_⟩
  · have hco_sq : c * ‖x.pos‖ ^ 2 ≤ a x.pos x.pos := by
      rw [sq, ← mul_assoc]
      exact hco x.pos
    have hpos : min c 1 * ‖x.pos‖ ^ 2 ≤ a x.pos x.pos :=
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans hco_sq
    have hvel : min c 1 * ‖x.vel‖ ^ 2 ≤ ‖x.vel‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (min_le_right c 1)
    rw [energy_norm_sq]
    linarith
  · have ha_ub : a x.pos x.pos ≤ ‖a‖ * ‖x.pos‖ ^ 2 := by
      have h1 := a.le_opNorm₂ x.pos x.pos
      have h2 : a x.pos x.pos ≤ |a x.pos x.pos| := le_abs_self _
      have h3 : |a x.pos x.pos| ≤ ‖a‖ * ‖x.pos‖ * ‖x.pos‖ := by
        simpa [Real.norm_eq_abs] using h1
      linarith [show ‖a‖ * ‖x.pos‖ * ‖x.pos‖ = ‖a‖ * ‖x.pos‖ ^ 2 by ring]
    have hpos : a x.pos x.pos ≤ max ‖a‖ 1 * ‖x.pos‖ ^ 2 :=
      ha_ub.trans (mul_le_mul_of_nonneg_right (le_max_left ‖a‖ 1) (sq_nonneg _))
    have hvel : ‖x.vel‖ ^ 2 ≤ max ‖a‖ 1 * ‖x.vel‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_right ‖a‖ 1)
    rw [energy_norm_sq]
    linarith

instance instEnergyCompleteSpace [CompleteSpace V] [CompleteSpace H] :
    CompleteSpace (EnergySpace H ha_symm ha) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  let c := ha.choose
  have hc : 0 < c := ha.choose_spec.1
  have hco := ha.choose_spec.2
  let c₁ := min c 1
  have hc₁ : 0 < c₁ := lt_min hc one_pos
  let c₂ := max ‖a‖ 1
  have hc₂ : 0 < c₂ := lt_max_of_lt_right one_pos
  have hlow : ∀ z : EnergySpace H ha_symm ha,
      c₁ * (‖z.pos‖ ^ 2 + ‖z.vel‖ ^ 2) ≤ ‖z‖ ^ 2 := fun z ↦ by
    have hco_sq : c * ‖z.pos‖ ^ 2 ≤ a z.pos z.pos := by
      rw [sq, ← mul_assoc]
      exact hco z.pos
    have hpos : c₁ * ‖z.pos‖ ^ 2 ≤ a z.pos z.pos :=
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans hco_sq
    have hvel : c₁ * ‖z.vel‖ ^ 2 ≤ ‖z.vel‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (min_le_right c 1)
    rw [energy_norm_sq]
    linarith
  have hhigh : ∀ z : EnergySpace H ha_symm ha,
      ‖z‖ ^ 2 ≤ c₂ * (‖z.pos‖ ^ 2 + ‖z.vel‖ ^ 2) := fun z ↦ by
    have ha_ub : a z.pos z.pos ≤ ‖a‖ * ‖z.pos‖ ^ 2 := by
      have h1 := a.le_opNorm₂ z.pos z.pos
      have h2 : a z.pos z.pos ≤ |a z.pos z.pos| := le_abs_self _
      have h3 : |a z.pos z.pos| ≤ ‖a‖ * ‖z.pos‖ * ‖z.pos‖ := by
        simpa [Real.norm_eq_abs] using h1
      linarith [show ‖a‖ * ‖z.pos‖ * ‖z.pos‖ = ‖a‖ * ‖z.pos‖ ^ 2 by ring]
    have hpos : a z.pos z.pos ≤ c₂ * ‖z.pos‖ ^ 2 :=
      ha_ub.trans (mul_le_mul_of_nonneg_right (le_max_left ‖a‖ 1) (sq_nonneg _))
    have hvel : ‖z.vel‖ ^ 2 ≤ c₂ * ‖z.vel‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_right ‖a‖ 1)
    rw [energy_norm_sq]
    linarith
  have h_pos_cauchy : CauchySeq (fun n ↦ (x n).pos) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (Real.sqrt c₁ * ε)
      (mul_pos (Real.sqrt_pos.mpr hc₁) hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hsq := hlow (x m - x n)
    have h1 : c₁ * ‖(x m).pos - (x n).pos‖ ^ 2 ≤ ‖x m - x n‖ ^ 2 := by
      have := mul_nonneg hc₁.le (sq_nonneg ‖(x m).vel - (x n).vel‖)
      simp only [sub_pos, sub_vel] at hsq
      linarith
    have h2 : ‖(x m).pos - (x n).pos‖ ^ 2 < ε ^ 2 := by
      have hsq_dist : ‖x m - x n‖ ^ 2 < (Real.sqrt c₁ * ε) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (x m - x n), hdist]) hdist
      rw [mul_pow, Real.sq_sqrt hc₁.le] at hsq_dist
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  have h_vel_cauchy : CauchySeq (fun n ↦ (x n).vel) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (Real.sqrt c₁ * ε)
      (mul_pos (Real.sqrt_pos.mpr hc₁) hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hsq := hlow (x m - x n)
    have h1 : c₁ * ‖(x m).vel - (x n).vel‖ ^ 2 ≤ ‖x m - x n‖ ^ 2 := by
      have := mul_nonneg hc₁.le (sq_nonneg ‖(x m).pos - (x n).pos‖)
      simp only [sub_pos, sub_vel] at hsq
      linarith
    have h2 : ‖(x m).vel - (x n).vel‖ ^ 2 < ε ^ 2 := by
      have hsq_dist : ‖x m - x n‖ ^ 2 < (Real.sqrt c₁ * ε) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (x m - x n), hdist]) hdist
      rw [mul_pow, Real.sq_sqrt hc₁.le] at hsq_dist
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h_pos_cauchy
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h_vel_cauchy
  refine ⟨⟨u, v⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / Real.sqrt (2 * c₂)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hv δ hδ
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [dist_eq_norm] at h1 h2 ⊢
  have hsq : ‖x n - ⟨u, v⟩‖ ^ 2 < ε ^ 2 := by
    have hb := hhigh (x n - ⟨u, v⟩)
    simp only [sub_pos, sub_vel] at hb
    have hsq1 : ‖(x n).pos - u‖ ^ 2 < δ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((x n).pos - u), h1]) h1
    have hsq2 : ‖(x n).vel - v‖ ^ 2 < δ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((x n).vel - v), h2]) h2
    have hmul : ‖x n - ⟨u, v⟩‖ ^ 2 < c₂ * (δ ^ 2 + δ ^ 2) :=
      hb.trans_lt (mul_lt_mul_of_pos_left (add_lt_add hsq1 hsq2) hc₂)
    have hval : c₂ * (δ ^ 2 + δ ^ 2) = ε ^ 2 := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Velocity injection `v ↦ (0, v)` from `H` into `EnergySpace`. -/
def velInj : H →L[ℝ] EnergySpace H ha_symm ha :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨0, v⟩
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }
    1
    (fun v ↦ by
      have hsq : ‖(⟨0, v⟩ : EnergySpace H ha_symm ha)‖ ^ 2 = ‖v‖ ^ 2 := by
        simp [energy_norm_sq]
      have hnorm : ‖(⟨0, v⟩ : EnergySpace H ha_symm ha)‖ = ‖v‖ :=
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, one_mul])

@[simp]
theorem velInj_apply (v : H) : velInj ha_symm ha v = ⟨0, v⟩ := rfl

theorem velInj_norm (v : H) : ‖velInj ha_symm ha v‖ = ‖v‖ := by
  have hsq : ‖(⟨0, v⟩ : EnergySpace H ha_symm ha)‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [energy_norm_sq]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Position projection `x ↦ x.pos` from `EnergySpace` to `V`. -/
def posProj : EnergySpace H ha_symm ha →L[ℝ] V :=
  let c := ha.choose
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.pos
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (1 / Real.sqrt c)
    (fun x ↦ by
      have hc : 0 < c := ha.choose_spec.1
      have hco : ∀ v : V, c * ‖v‖ ^ 2 ≤ a v v := fun v ↦ by
        rw [sq, ← mul_assoc]
        exact ha.choose_spec.2 v
      have h1 : c * ‖x.pos‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [energy_norm_sq]
        linarith [hco x.pos, sq_nonneg ‖x.vel‖]
      have h2 : ‖x.pos‖ ^ 2 ≤ (1 / Real.sqrt c * ‖x‖) ^ 2 := by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hc.le]
        rw [inv_mul_eq_div, le_div_iff₀ hc]
        linarith
      exact le_of_sq_le_sq h2 (by positivity))

@[simp]
theorem posProj_apply (x : EnergySpace H ha_symm ha) : posProj ha_symm ha x = x.pos := rfl

/-- Velocity projection `x ↦ x.vel` from `EnergySpace` to `H`. -/
def velProj : EnergySpace H ha_symm ha →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.vel
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      let c := ha.choose
      have hc : 0 < c := ha.choose_spec.1
      have hco := ha.choose_spec.2
      have hco_sq : c * ‖x.pos‖ ^ 2 ≤ a x.pos x.pos := by
        rw [sq, ← mul_assoc]
        exact hco x.pos
      have ha_nn : 0 ≤ a x.pos x.pos :=
        (mul_nonneg hc.le (sq_nonneg ‖x.pos‖)).trans hco_sq
      have hsq : ‖x.vel‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [energy_norm_sq]
        linarith
      simpa using le_of_sq_le_sq hsq (norm_nonneg x))

@[simp]
theorem velProj_apply (x : EnergySpace H ha_symm ha) : velProj ha_symm ha x = x.vel := rfl

theorem velProj_adjoint [CompleteSpace V] [CompleteSpace H] :
    (velProj (H := H) ha_symm ha).adjoint = velInj (H := H) ha_symm ha := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v x
  simp [energy_inner_def]

/-- Time-reversal isometric involution `(y, z) ↦ (y, -z)` on the energy space. -/
def timeFlip : EnergySpace H ha_symm ha →L[ℝ] EnergySpace H ha_symm ha :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.pos, -x.vel⟩
      map_add' := fun x y ↦ by
        ext
        · rfl
        · exact neg_add x.vel y.vel
      map_smul' := fun c x ↦ by ext <;> simp }
    1
    (fun x ↦ by
      have hsq : ‖(⟨x.pos, -x.vel⟩ : EnergySpace H ha_symm ha)‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [energy_norm_sq]
      have hnorm : ‖(⟨x.pos, -x.vel⟩ : EnergySpace H ha_symm ha)‖ = ‖x‖ :=
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, one_mul])

@[simp]
theorem timeFlip_apply (x : EnergySpace H ha_symm ha) :
    timeFlip ha_symm ha x = ⟨x.pos, -x.vel⟩ := rfl

theorem timeFlip_timeFlip (x : EnergySpace H ha_symm ha) :
    timeFlip ha_symm ha (timeFlip ha_symm ha x) = x := by
  ext <;> simp

theorem timeFlip_norm (x : EnergySpace H ha_symm ha) :
    ‖timeFlip ha_symm ha x‖ = ‖x‖ := by
  have hsq : ‖timeFlip ha_symm ha x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [energy_norm_sq]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

theorem timeFlip_adjoint [CompleteSpace V] [CompleteSpace H] :
    (timeFlip (H := H) ha_symm ha).adjoint = timeFlip (H := H) ha_symm ha := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp [energy_inner_def, real_inner_comm, ha_symm y.pos x.pos]

theorem timeFlip_inner_right [CompleteSpace V] [CompleteSpace H]
    (x y : EnergySpace H ha_symm ha) :
    ⟪x, timeFlip ha_symm ha y⟫_ℝ = ⟪timeFlip ha_symm ha x, y⟫_ℝ := by
  nth_rw 1 [← timeFlip_adjoint (H := H) ha_symm ha]
  exact ContinuousLinearMap.adjoint_inner_right _ x y

end EnergySpace

section WaveOperator

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) {a : V →L[ℝ] V →L[ℝ] ℝ}
  (ha_symm : IsSymmetric a) (ha : IsCoercive a) (γ : ℝ)

/-- First-order damped/conservative wave operator `M (y, z) = (-z_V, A y + γ z)` on
`EnergySpace`: `w ∈ waveOperator ι ha_symm ha γ x` iff `ι w.pos = -x.vel` and
`∀ φ : V, ⟪w.vel, ι φ⟫_H = a x.pos φ + γ ⟪x.vel, ι φ⟫_H`. -/
def waveOperator : SetValuedOperator (EnergySpace H ha_symm ha) :=
  fun x ↦ {w | ι w.pos = -x.vel ∧ ∀ φ : V, ⟪w.vel, ι φ⟫_ℝ = a x.pos φ + γ * ⟪x.vel, ι φ⟫_ℝ}

omit [CompleteSpace V] [CompleteSpace H] in
theorem waveOperator_zero : (0 : EnergySpace H ha_symm ha) ∈ waveOperator ι ha_symm ha γ 0 :=
  ⟨by simp, fun φ ↦ by simp⟩

omit [CompleteSpace V] [CompleteSpace H] in
theorem waveOperator_add {x₁ x₂ w₁ w₂ : EnergySpace H ha_symm ha}
    (h₁ : w₁ ∈ waveOperator ι ha_symm ha γ x₁) (h₂ : w₂ ∈ waveOperator ι ha_symm ha γ x₂) :
    w₁ + w₂ ∈ waveOperator ι ha_symm ha γ (x₁ + x₂) := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · simp only [add_pos, add_vel, map_add, h₁.1, h₂.1]; abel
  · simp only [add_vel, add_pos, inner_add_left, map_add, add_apply]
    rw [h₁.2 φ, h₂.2 φ]
    ring

omit [CompleteSpace V] [CompleteSpace H] in
theorem waveOperator_smul (c : ℝ) {x w : EnergySpace H ha_symm ha}
    (h : w ∈ waveOperator ι ha_symm ha γ x) :
    c • w ∈ waveOperator ι ha_symm ha γ (c • x) := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · simp only [smul_pos, smul_vel, map_smul, h.1, smul_neg]
  · simp only [smul_vel, smul_pos, real_inner_smul_left, map_smul,
      smul_apply, smul_eq_mul]
    rw [h.2 φ]
    ring

omit [CompleteSpace V] [CompleteSpace H] in
theorem waveOperator_inner_self {x w : EnergySpace H ha_symm ha}
    (hw : w ∈ waveOperator ι ha_symm ha γ x) :
    ⟪w, x⟫_ℝ = γ * ‖x.vel‖ ^ 2 := by
  rw [energy_inner_def]
  have hx_vel : x.vel = -ι w.pos := by rw [hw.1, neg_neg]
  have h2 : ⟪x.vel, ι w.pos⟫_ℝ = -‖x.vel‖ ^ 2 := by
    rw [hw.1, inner_neg_right, real_inner_self_eq_norm_sq]
  have h1 : ⟪w.vel, x.vel⟫_ℝ = -(a x.pos w.pos + γ * ⟪x.vel, ι w.pos⟫_ℝ) := by
    rw [hx_vel, inner_neg_right, ← hx_vel, hw.2 w.pos]
  rw [h1, h2, ha_symm x.pos w.pos]
  ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- The wave operator is monotone on `EnergySpace` whenever `γ ≥ 0`, with dissipation
modulus `γ ‖x₁.vel - x₂.vel‖²` (and exact skew-symmetry `= 0` when `γ = 0`). -/
theorem waveOperator_isMonotone (hγ : 0 ≤ γ) :
    (waveOperator ι ha_symm ha γ).IsMonotone := by
  intro x₁ x₂ w₁ w₂ hw₁ hw₂
  have hsub : w₁ - w₂ ∈ waveOperator ι ha_symm ha γ (x₁ - x₂) := by
    simpa [sub_eq_add_neg, neg_one_smul] using
      waveOperator_add ι ha_symm ha γ hw₁ (waveOperator_smul ι ha_symm ha γ (-1) hw₂)
  rw [waveOperator_inner_self ι ha_symm ha γ hsub]
  exact mul_nonneg hγ (sq_nonneg _)

omit [CompleteSpace V] [CompleteSpace H] in
/-- Time-reversal adjoint symmetry on the wave operator graph:
`⟪w₁, timeFlip x₂⟫ = ⟪timeFlip x₁, w₂⟫` for every `γ ≥ 0`. -/
theorem waveOperator_timeFlip_symm {x₁ x₂ w₁ w₂ : EnergySpace H ha_symm ha}
    (hw₁ : w₁ ∈ waveOperator ι ha_symm ha γ x₁) (hw₂ : w₂ ∈ waveOperator ι ha_symm ha γ x₂) :
    ⟪w₁, timeFlip ha_symm ha x₂⟫_ℝ = ⟪timeFlip ha_symm ha x₁, w₂⟫_ℝ := by
  have hL : ⟪w₁, timeFlip ha_symm ha x₂⟫_ℝ =
      a w₁.pos x₂.pos + a x₁.pos w₂.pos - γ * ⟪x₁.vel, x₂.vel⟫_ℝ := by
    rw [energy_inner_def]
    simp only [timeFlip_apply]
    have hx₂ : x₂.vel = -ι w₂.pos := by rw [hw₂.1, neg_neg]
    rw [inner_neg_right, hx₂, inner_neg_right, neg_neg, hw₁.2 w₂.pos, hw₂.1,
      inner_neg_right, neg_neg]
    ring
  have hR : ⟪timeFlip ha_symm ha x₁, w₂⟫_ℝ =
      a x₁.pos w₂.pos + a w₁.pos x₂.pos - γ * ⟪x₂.vel, x₁.vel⟫_ℝ := by
    rw [real_inner_comm, energy_inner_def]
    simp only [timeFlip_apply]
    have hx₁ : x₁.vel = -ι w₁.pos := by rw [hw₁.1, neg_neg]
    rw [inner_neg_right, hx₁, inner_neg_right, neg_neg, hw₂.2 w₁.pos, hw₁.1, inner_neg_right,
      neg_neg, ha_symm w₂.pos x₁.pos, ha_symm x₂.pos w₁.pos]
    ring
  rw [hL, hR, real_inner_comm x₂.vel x₁.vel]
  ring

omit [CompleteSpace V] [CompleteSpace H] in
private noncomputable def innerBilinear : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ LinearMap.mkContinuous
        { toFun := fun φ ↦ ⟪ι u, ι φ⟫_ℝ
          map_add' := fun φ₁ φ₂ ↦ by simp [inner_add_right]
          map_smul' := fun c φ ↦ by simp [real_inner_smul_right] }
        (‖ι‖ ^ 2 * ‖u‖)
        (fun φ ↦ by
          have hcs := abs_real_inner_le_norm (ι u) (ι φ)
          calc |⟪ι u, ι φ⟫_ℝ| ≤ ‖ι u‖ * ‖ι φ‖ := hcs
            _ ≤ (‖ι‖ * ‖u‖) * (‖ι‖ * ‖φ‖) :=
              mul_le_mul (ι.le_opNorm u) (ι.le_opNorm φ) (norm_nonneg _) (by positivity)
            _ = ‖ι‖ ^ 2 * ‖u‖ * ‖φ‖ := by ring)
      map_add' := fun u₁ u₂ ↦ by ext φ; simp [inner_add_left]
      map_smul' := fun c u ↦ by ext φ; simp [real_inner_smul_left] }
    (‖ι‖ ^ 2)
    (fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
      change |⟪ι u, ι φ⟫_ℝ| ≤ ‖ι‖ ^ 2 * ‖u‖ * ‖φ‖
      have hcs := abs_real_inner_le_norm (ι u) (ι φ)
      calc |⟪ι u, ι φ⟫_ℝ| ≤ ‖ι u‖ * ‖ι φ‖ := hcs
        _ ≤ (‖ι‖ * ‖u‖) * (‖ι‖ * ‖φ‖) :=
          mul_le_mul (ι.le_opNorm u) (ι.le_opNorm φ) (norm_nonneg _) (by positivity)
        _ = ‖ι‖ ^ 2 * ‖u‖ * ‖φ‖ := by ring)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem isCoercive_waveResolventForm {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    {γ h : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) :
    IsCoercive ((1 + h * γ) • innerBilinear ι + (h ^ 2) • a) := by
  have ⟨c, hc, hco⟩ := ha
  refine ⟨h ^ 2 * c, by positivity, fun u ↦ ?_⟩
  have h1 : 0 ≤ (1 + h * γ) * ⟪ι u, ι u⟫_ℝ :=
    mul_nonneg (by positivity) (by rw [real_inner_self_eq_norm_sq]; positivity)
  have h2 : h ^ 2 * c * ‖u‖ ^ 2 ≤ h ^ 2 * a u u := by
    rw [mul_assoc]
    have hco_sq : c * ‖u‖ ^ 2 ≤ a u u := by
      rw [sq, ← mul_assoc]
      exact hco u
    exact mul_le_mul_of_nonneg_left hco_sq (sq_nonneg h)
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerBilinear, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

omit [CompleteSpace H] in
/-- For every `h > 0`, `I + h M` is surjective on `EnergySpace`. -/
theorem waveOperator_resolvent_surjective (hγ : 0 ≤ γ) {h : ℝ} (hh : 0 < h)
    (f : EnergySpace H ha_symm ha) :
    ∃ x w : EnergySpace H ha_symm ha, w ∈ waveOperator ι ha_symm ha γ x ∧ x + h • w = f := by
  let bh : V →L[ℝ] V →L[ℝ] ℝ := (1 + h * γ) • innerBilinear ι + (h ^ 2) • a
  have hbh : IsCoercive bh := isCoercive_waveResolventForm ι ha hh hγ
  let ℓ : StrongDual ℝ V :=
    (1 + h * γ) • ((innerSL ℝ (ι f.pos)).comp ι) + h • ((innerSL ℝ f.vel).comp ι)
  let u := solutionOperator bh hbh ℓ
  have hu := solutionOperator_spec bh hbh ℓ
  let v : H := h⁻¹ • (ι u - ι f.pos)
  let x : EnergySpace H ha_symm ha := ⟨u, v⟩
  let w : EnergySpace H ha_symm ha := h⁻¹ • (f - x)
  refine ⟨x, w, ⟨?_, fun φ ↦ ?_⟩, ?_⟩
  · dsimp [w, x, v]
    simp only [map_smul, map_sub]
    rw [← smul_neg, neg_sub]
  · have hu_eq : (1 + h * γ) * ⟪ι u, ι φ⟫_ℝ + h ^ 2 * a u φ =
        (1 + h * γ) * ⟪ι f.pos, ι φ⟫_ℝ + h * ⟪f.vel, ι φ⟫_ℝ := by
      have hhu : bh u φ = ℓ φ := hu φ
      simp only [bh, innerBilinear, ℓ, add_apply, smul_apply, smul_eq_mul,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply] at hhu
      simpa using hhu
    have hmul : h ^ 2 * ⟪w.vel, ι φ⟫_ℝ = h ^ 2 * (a x.pos φ + γ * ⟪x.vel, ι φ⟫_ℝ) := by
      have hw_vel : w.vel = h⁻¹ • f.vel - (h ^ 2)⁻¹ • (ι u - ι f.pos) := by
        dsimp [w, x, v]
        rw [smul_sub, smul_smul, ← mul_inv_rev, ← pow_two]
      rw [hw_vel, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
      dsimp [x, v]
      rw [real_inner_smul_left, inner_sub_left]
      have hh0 : h ≠ 0 := hh.ne'
      field_simp [hh0]
      linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hh.ne') hmul
  · ext <;> simp [w, smul_smul, mul_inv_cancel₀ hh.ne']

/-- **Maximal monotonicity of the damped/conservative wave operator.** -/
@[main_result, folklore]
theorem waveOperator_isMaximallyMonotone (hγ : 0 ≤ γ) :
    (waveOperator ι ha_symm ha γ).IsMaximallyMonotone := by
  refine (isMaximallyMonotone_iff_iUnion_idAdd_eq_univ
    (waveOperator_isMonotone ι ha_symm ha γ hγ) one_pos).mpr ?_
  refine eq_univ_of_forall fun f ↦ mem_iUnion.mpr ?_
  obtain ⟨x, w, hw, hfx⟩ := waveOperator_resolvent_surjective ι ha_symm ha γ hγ zero_lt_one f
  exact ⟨x, ⟨w, hw, by simpa only [one_smul] using hfx.symm⟩⟩

/-- **Dense domain of the wave operator** (`closure M.domain = univ`) when `ι` is injective
with dense range. -/
@[main_result, folklore]
theorem waveOperator_closure_domain
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) :
    closure (waveOperator ι ha_symm ha γ).domain = univ := by
  let DA : Set V := {u : V | ∃ z : H, ∀ φ : V, a u φ = ⟪z, ι φ⟫_ℝ}
  have hmem : ∀ u ∈ DA, ∀ vV : V,
      (⟨u, ι vV⟩ : EnergySpace H ha_symm ha) ∈ (waveOperator ι ha_symm ha γ).domain := by
    rintro u ⟨z, hz⟩ vV
    refine ⟨⟨-vV, z + γ • ι vV⟩, ?_, fun φ ↦ ?_⟩
    · simp
    · dsimp only
      rw [inner_add_left, real_inner_smul_left, hz φ]
  let S : Submodule ℝ (EnergySpace H ha_symm ha) :=
    { carrier := {x : EnergySpace H ha_symm ha | x.vel = 0 ∧ x.pos ∈ DA}
      zero_mem' := ⟨rfl, 0, fun φ ↦ by simp⟩
      add_mem' := fun {x y} hx hy ↦ by
        rcases hx with ⟨hx0, zx, hzx⟩
        rcases hy with ⟨hy0, zy, hzy⟩
        refine ⟨by simp [hx0, hy0], zx + zy, fun φ ↦ ?_⟩
        simp [map_add, inner_add_left, hzx φ, hzy φ]
      smul_mem' := fun c {x} hx ↦ by
        rcases hx with ⟨hx0, zx, hzx⟩
        refine ⟨by simp [hx0], c • zx, fun φ ↦ ?_⟩
        simp [map_smul, real_inner_smul_left, hzx φ] }
  have hDA_dense : ∀ v : V,
      (⟨v, 0⟩ : EnergySpace H ha_symm ha) ∈ closure (S : Set (EnergySpace H ha_symm ha)) := by
    intro v
    let K := S.topologicalClosure
    obtain ⟨p, hpK, q, hqK, hpq⟩ := K.exists_add_mem_mem_orthogonal ⟨v, 0⟩
    have hp_vel : p.vel = 0 := by
      have hS_vel : (S : Set (EnergySpace H ha_symm ha)) ⊆
          (velProj (H := H) ha_symm ha) ⁻¹' {(0 : H)} := fun x hx ↦ hx.1
      have hclosed : IsClosed ((velProj (H := H) ha_symm ha) ⁻¹' {(0 : H)}) :=
        isClosed_singleton.preimage (velProj (H := H) ha_symm ha).continuous
      have hcl : (K : Set (EnergySpace H ha_symm ha)) ⊆
          (velProj (H := H) ha_symm ha) ⁻¹' {(0 : H)} := by
        simpa [K, Submodule.topologicalClosure_coe] using
          hclosed.closure_subset_iff.mpr hS_vel
      exact hcl hpK
    have hq_vel : q.vel = 0 := by
      have : q = ⟨v, 0⟩ - p := by
        calc q = (p + q) - p := by abel
          _ = ⟨v, 0⟩ - p := by rw [hpq]
      rw [this, sub_vel, hp_vel, sub_zero]
    let ℓ : StrongDual ℝ V := (innerSL ℝ (ι q.pos)).comp ι
    let u₀ := solutionOperator a ha ℓ
    have hu₀ : u₀ ∈ DA := ⟨ι q.pos, fun φ ↦ by simpa [ℓ] using solutionOperator_spec a ha ℓ φ⟩
    have h_u₀_S : (⟨u₀, 0⟩ : EnergySpace H ha_symm ha) ∈ K :=
      Submodule.le_topologicalClosure S ⟨rfl, hu₀⟩
    have h_ortho : ⟪⟨u₀, 0⟩, q⟫_ℝ = 0 := hqK _ h_u₀_S
    have h_a_zero : a u₀ q.pos = 0 := by
      simpa [energy_inner_def, hq_vel] using h_ortho
    have h_norm : ‖ι q.pos‖ ^ 2 = 0 := by
      have hspec : a u₀ q.pos = ⟪ι q.pos, ι q.pos⟫_ℝ := by
        simpa [u₀, ℓ] using solutionOperator_spec a ha ℓ q.pos
      rw [← real_inner_self_eq_norm_sq, ← hspec, h_a_zero]
    have hq_pos : q.pos = 0 := hι_inj (by
      simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm))
    have hq_zero : q = 0 := by ext <;> simp [hq_pos, hq_vel]
    have h_in_K : (⟨v, 0⟩ : EnergySpace H ha_symm ha) ∈ K := by
      rw [hpq, hq_zero, add_zero]
      exact hpK
    exact (Submodule.topologicalClosure_coe S).symm ▸ h_in_K
  rw [eq_univ_iff_forall]
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos_cl := hDA_dense x.pos
  rw [Metric.mem_closure_iff] at hpos_cl
  obtain ⟨s, hsS, hds⟩ := hpos_cl (ε / 2) (half_pos hε)
  have hvel_cl : x.vel ∈ closure (Set.range (ι : V → H)) := hι_dense x.vel
  rw [Metric.mem_closure_iff] at hvel_cl
  obtain ⟨zH, ⟨vV, rfl⟩, hdz⟩ := hvel_cl (ε / 2) (half_pos hε)
  refine ⟨⟨s.pos, ι vV⟩, hmem s.pos hsS.2 vV, ?_⟩
  have hs_eq : s = ⟨s.pos, 0⟩ := by ext <;> simp [hsS.1]
  have hsplit : dist x ⟨s.pos, ι vV⟩ ≤
      dist (⟨x.pos, 0⟩ : EnergySpace H ha_symm ha) s +
        dist (⟨0, x.vel⟩ : EnergySpace H ha_symm ha) ⟨0, ι vV⟩ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hs_eq]
    have hx_split : x - ⟨s.pos, ι vV⟩ =
        (⟨x.pos, 0⟩ - ⟨s.pos, 0⟩) + (⟨0, x.vel⟩ - ⟨0, ι vV⟩) := by
      ext <;> simp
    rw [hx_split]
    exact norm_add_le _ _
  have h1 : dist (⟨x.pos, 0⟩ : EnergySpace H ha_symm ha) s < ε / 2 := hds
  have h2 : dist (⟨0, x.vel⟩ : EnergySpace H ha_symm ha) ⟨0, ι vV⟩ < ε / 2 := by
    rw [dist_eq_norm]
    have hdiff : (⟨0, x.vel⟩ : EnergySpace H ha_symm ha) - ⟨0, ι vV⟩ =
        velInj ha_symm ha (x.vel - ι vV) := by
      ext <;> simp
    rw [hdiff, velInj_norm, ← dist_eq_norm]
    exact hdz
  exact hsplit.trans_lt (by linarith)

end WaveOperator

section WaveSemigroup

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)

private theorem waveEulerStep_mem {h : ℝ} (hh : 0 < h) (x : EnergySpace H ha_symm ha) :
    ∃ w ∈ waveOperator ι ha_symm ha γ
      ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h x),
      (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h x + h • w = x := by
  have hres := (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).isResolvent_eulerStep hh x
  rcases hres with ⟨w, hw, heq⟩
  exact ⟨w, hw, heq.symm⟩

private theorem waveEulerStep_add {h : ℝ} (hh : 0 < h) (x y : EnergySpace H ha_symm ha) :
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h (x + y) =
      (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h x +
        (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h y := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  obtain ⟨wx, hwx, hrx⟩ := waveEulerStep_mem ι ha_symm ha γ hγ hh x
  obtain ⟨wy, hwy, hry⟩ := waveEulerStep_mem ι ha_symm ha γ hγ hh y
  have hsum_w : wx + wy ∈ waveOperator ι ha_symm ha γ (hM.eulerStep h x + hM.eulerStep h y) :=
    waveOperator_add ι ha_symm ha γ hwx hwy
  have hsum_r : (hM.eulerStep h x + hM.eulerStep h y) + h • (wx + wy) = x + y := by
    rw [smul_add]
    calc (hM.eulerStep h x + hM.eulerStep h y) + (h • wx + h • wy)
      _ = (hM.eulerStep h x + h • wx) + (hM.eulerStep h y + h • wy) := by abel
      _ = x + y := by rw [hrx, hry]
  exact (waveOperator_isMonotone ι ha_symm ha γ hγ).eq_of_mem_resolvent hh.le
    (hM.isResolvent_eulerStep hh (x + y)) ⟨wx + wy, hsum_w, hsum_r.symm⟩

private theorem waveEulerStep_smul {h : ℝ} (hh : 0 < h) (c : ℝ)
    (x : EnergySpace H ha_symm ha) :
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h (c • x) =
      c • (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h x := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  obtain ⟨wx, hwx, hrx⟩ := waveEulerStep_mem ι ha_symm ha γ hγ hh x
  have hsm_w : c • wx ∈ waveOperator ι ha_symm ha γ (c • hM.eulerStep h x) :=
    waveOperator_smul ι ha_symm ha γ c hwx
  have hsm_r : c • hM.eulerStep h x + h • (c • wx) = c • x := by
    rw [smul_comm, ← smul_add, hrx]
  exact (waveOperator_isMonotone ι ha_symm ha γ hγ).eq_of_mem_resolvent hh.le
    (hM.isResolvent_eulerStep hh (c • x)) ⟨c • wx, hsm_w, hsm_r.symm⟩

private theorem waveEulerStep_timeFlip {h : ℝ} (hh : 0 < h)
    (x y : EnergySpace H ha_symm ha) :
    ⟪(waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h x,
        timeFlip ha_symm ha y⟫_ℝ =
      ⟪timeFlip ha_symm ha x,
        (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h y⟫_ℝ := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  obtain ⟨wx, hwx, hrx⟩ := waveEulerStep_mem ι ha_symm ha γ hγ hh x
  obtain ⟨wy, hwy, hry⟩ := waveEulerStep_mem ι ha_symm ha γ hγ hh y
  have hsym := waveOperator_timeFlip_symm ι ha_symm ha γ hwx hwy
  have h_tf : ∀ z : EnergySpace H ha_symm ha,
      ⟪hM.eulerStep h x, timeFlip ha_symm ha z⟫_ℝ =
        ⟪timeFlip ha_symm ha (hM.eulerStep h x), z⟫_ℝ := fun z ↦
    timeFlip_inner_right ha_symm ha _ z
  calc ⟪hM.eulerStep h x, timeFlip ha_symm ha y⟫_ℝ
    _ = ⟪hM.eulerStep h x, timeFlip ha_symm ha (hM.eulerStep h y + h • wy)⟫_ℝ := by rw [hry]
    _ = ⟪hM.eulerStep h x, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ +
          h * ⟪hM.eulerStep h x, timeFlip ha_symm ha wy⟫_ℝ := by
      rw [map_add, map_smul, inner_add_right, real_inner_smul_right]
    _ = ⟪hM.eulerStep h x, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ +
          h * ⟪timeFlip ha_symm ha (hM.eulerStep h x), wy⟫_ℝ := by
      rw [h_tf wy]
    _ = ⟪hM.eulerStep h x, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ +
          h * ⟪wx, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ := by
      rw [hsym]
    _ = ⟪hM.eulerStep h x + h • wx, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    _ = ⟪x, timeFlip ha_symm ha (hM.eulerStep h y)⟫_ℝ := by rw [hrx]
    _ = ⟪timeFlip ha_symm ha x, hM.eulerStep h y⟫_ℝ :=
      timeFlip_inner_right ha_symm ha _ _

private theorem iterate_waveEulerStep_add {h : ℝ} (hh : 0 < h) (n : ℕ)
    (x y : EnergySpace H ha_symm ha) :
    ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] (x + y) =
      ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] x +
        ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, waveEulerStep_add ι ha_symm ha γ hγ hh]

private theorem iterate_waveEulerStep_smul {h : ℝ} (hh : 0 < h) (n : ℕ) (c : ℝ)
    (x : EnergySpace H ha_symm ha) :
    ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] (c • x) =
      c • ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, waveEulerStep_smul ι ha_symm ha γ hγ hh]

private theorem iterate_waveEulerStep_sub {h : ℝ} (hh : 0 < h) (n : ℕ)
    (x y : EnergySpace H ha_symm ha) :
    ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] (x - y) =
      ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] x -
        ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, iterate_waveEulerStep_add ι ha_symm ha γ hγ hh,
    iterate_waveEulerStep_smul ι ha_symm ha γ hγ hh, neg_one_smul, sub_eq_add_neg]

private theorem iterate_waveEulerStep_timeFlip {h : ℝ} (hh : 0 < h) (n : ℕ)
    (x y : EnergySpace H ha_symm ha) :
    ⟪((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] x,
        timeFlip ha_symm ha y⟫_ℝ =
      ⟪timeFlip ha_symm ha x,
        ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] y⟫_ℝ := by
  induction n generalizing x y with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact timeFlip_inner_right ha_symm ha x y
  | succ n ih =>
    rw [Function.iterate_succ_apply', waveEulerStep_timeFlip ι ha_symm ha γ hγ hh,
      ← timeFlip_inner_right, ih, Function.iterate_succ_apply]

section Mild

include hι_inj hι_dense

theorem wave_mildEvolution_add_of_nonneg
    {t : ℝ} (ht : 0 ≤ t) (x y : EnergySpace H ha_symm ha) :
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t (x + y) =
      (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t x +
        (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t y := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hx := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ x) t
  have hy := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ y) t
  have hxy := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ (x + y)) t
  rcases ht.eq_or_lt with rfl | hpos
  · simp only [hM.mildEvolution_zero (hcl.symm ▸ mem_univ _)]
  · have hstep : ∀ n : ℕ,
        (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (x + y) =
          (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x +
            (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] y := fun n ↦
      iterate_waveEulerStep_add ι ha_symm ha γ hγ (div_pos hpos (by positivity)) (n + 1) x y
    have hsum := hx.add hy
    simp_rw [← hstep] at hsum
    exact tendsto_nhds_unique hxy hsum

theorem wave_mildEvolution_smul_of_nonneg
    {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (x : EnergySpace H ha_symm ha) :
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t (c • x) =
      c • (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t x := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hx := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ x) t
  have hcx := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ (c • x)) t
  rcases ht.eq_or_lt with rfl | hpos
  · simp only [hM.mildEvolution_zero (hcl.symm ▸ mem_univ _)]
  · have hstep : ∀ n : ℕ,
        (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (c • x) =
          c • (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x := fun n ↦
      iterate_waveEulerStep_smul ι ha_symm ha γ hγ (div_pos hpos (by positivity)) (n + 1) c x
    have hsm := hx.const_smul c
    simp_rw [← hstep] at hsm
    exact tendsto_nhds_unique hcx hsm

private theorem wave_mildEvolution_zero_vec {t : ℝ} (ht : 0 ≤ t) :
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t 0 = 0 := by
  simpa only [zero_smul] using
    wave_mildEvolution_smul_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht 0 0

/-- The constructed strongly continuous linear contraction wave semigroup `W(t)` on
`EnergySpace H ha_symm ha`, extended by the identity for nonpositive times. -/
def waveSemigroup (t : ℝ) : EnergySpace H ha_symm ha →L[ℝ] EnergySpace H ha_symm ha :=
  if ht : 0 ≤ t then
    { toFun := (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t
      map_add' := wave_mildEvolution_add_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht
      map_smul' := wave_mildEvolution_smul_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht
      cont := by
        have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
        have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
        exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          simpa only [NNReal.coe_one, one_mul] using
            hM.dist_mildEvolution_le (hcl.symm ▸ mem_univ x) (hcl.symm ▸ mem_univ y) t).continuous }
  else
    ContinuousLinearMap.id ℝ (EnergySpace H ha_symm ha)

theorem waveSemigroup_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EnergySpace H ha_symm ha) :
    waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x =
      (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution t x := by
  simp [waveSemigroup, ht]

theorem waveSemigroup_zero :
    waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ 0 =
      ContinuousLinearMap.id ℝ (EnergySpace H ha_symm ha) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  rw [waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ le_rfl,
    (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution_zero
      (hcl.symm ▸ mem_univ x)]
  rfl

theorem waveSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : EnergySpace H ha_symm ha) :
    waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s + t) x =
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x) := by
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  rw [waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ (add_nonneg hs ht),
    waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ hs,
    waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht]
  exact (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).mildEvolution_add
    (hcl.symm ▸ mem_univ x) hs ht

theorem waveSemigroup_norm_le (t : ℝ) (x : EnergySpace H ha_symm ha) :
    ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x‖ ≤ ‖x‖ := by
  by_cases ht : 0 ≤ t
  · have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
    have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
    rw [waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht]
    have hd := hM.dist_mildEvolution_le (hcl.symm ▸ mem_univ x) (hcl.symm ▸ mem_univ 0) t
    rwa [wave_mildEvolution_zero_vec ι hι_inj hι_dense ha_symm ha γ hγ ht,
      dist_zero_right, dist_zero_right] at hd
  · simp [waveSemigroup, ht]

theorem waveSemigroup_opNorm_le_one (t : ℝ) :
    ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ t x

theorem continuousOn_waveSemigroup_apply (x : EnergySpace H ha_symm ha) :
    ContinuousOn (fun t ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x) (Ici 0) := by
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hc := (waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).continuousOn_mildEvolution
    (hcl.symm ▸ mem_univ x)
  exact hc.congr fun t ht ↦ waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht x

theorem continuous_waveSemigroup_joint :
    Continuous (fun p : NNReal × EnergySpace H ha_symm ha ↦
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (p.1 : ℝ) p.2) := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  let e : NNReal × EnergySpace H ha_symm ha →
      NNReal × closure (waveOperator ι ha_symm ha γ).domain :=
    fun p ↦ (p.1, ⟨p.2, hcl.symm ▸ mem_univ p.2⟩)
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.subtype_mk _)
  have hjoint := hM.continuous_mildEvolution_joint.comp he
  refine hjoint.congr fun p ↦ ?_
  exact (waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ p.1.2 p.2).symm

/-- **Wave semigroup time-reversal adjointness.** For every `γ ≥ 0` and `t : ℝ`,
`(W(t))* = R ∘ W(t) ∘ R` where `R = timeFlip` maps `(y, z) ↦ (y, -z)`. -/
@[main_result, folklore]
theorem waveSemigroup_adjoint (t : ℝ) :
    (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t).adjoint =
      (timeFlip ha_symm ha).comp
        ((waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t).comp (timeFlip ha_symm ha)) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, timeFlip_inner_right]
  have h_tf : ∀ z : EnergySpace H ha_symm ha,
      ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z,
          timeFlip ha_symm ha (timeFlip ha_symm ha y)⟫_ℝ =
        ⟪timeFlip ha_symm ha z,
          waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t (timeFlip ha_symm ha y)⟫_ℝ := by
    intro z
    by_cases ht : 0 ≤ t
    · rcases ht.eq_or_lt with rfl | hpos
      · simp only [waveSemigroup_zero, ContinuousLinearMap.id_apply, timeFlip_timeFlip]
        simpa only [timeFlip_timeFlip] using
          timeFlip_inner_right ha_symm ha z (timeFlip ha_symm ha y)
      · have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
        have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
        have h1 := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ z) t
        have h2 := hM.nonlinearExponentialFormula (hcl.symm ▸ mem_univ (timeFlip ha_symm ha y)) t
        have hl : Tendsto (fun n : ℕ ↦
            ⟪(hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] z,
                timeFlip ha_symm ha (timeFlip ha_symm ha y)⟫_ℝ)
            atTop (𝓝 ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z,
              timeFlip ha_symm ha (timeFlip ha_symm ha y)⟫_ℝ) := by
          simpa only [waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht] using
            h1.inner tendsto_const_nhds
        have hr : Tendsto (fun n : ℕ ↦
            ⟪timeFlip ha_symm ha z,
                (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (timeFlip ha_symm ha y)⟫_ℝ)
            atTop (𝓝 ⟪timeFlip ha_symm ha z,
              waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t (timeFlip ha_symm ha y)⟫_ℝ) := by
          simpa only [waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht] using
            tendsto_const_nhds.inner h2
        have heq : ∀ n : ℕ,
            ⟪(hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] z,
                timeFlip ha_symm ha (timeFlip ha_symm ha y)⟫_ℝ =
              ⟪timeFlip ha_symm ha z,
                (hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (timeFlip ha_symm ha y)⟫_ℝ := by
          intro n
          exact iterate_waveEulerStep_timeFlip ι ha_symm ha γ hγ
            (div_pos hpos (by positivity)) (n + 1) z (timeFlip ha_symm ha y)
        simp_rw [heq] at hl
        exact tendsto_nhds_unique hl hr
    · simp only [waveSemigroup, ht, dite_false, ContinuousLinearMap.id_apply, timeFlip_timeFlip]
      simpa only [timeFlip_timeFlip] using
        timeFlip_inner_right ha_symm ha z (timeFlip ha_symm ha y)
  simpa only [timeFlip_timeFlip] using h_tf x

omit hι_inj hι_dense in
private theorem wave_resolvent_telescope (h : ℝ) (hh : 0 < h)
    {x₀ w₀ : EnergySpace H ha_symm ha} (hw : w₀ ∈ waveOperator ι ha_symm ha γ x₀) (n : ℕ) :
    x₀ - ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[n] x₀ =
      h • ∑ k ∈ Finset.range n,
        ((waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ).eulerStep h)^[k + 1] w₀ := by
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hmem : x₀ = hM.eulerStep h (x₀ + h • w₀) :=
    (waveOperator_isMonotone ι ha_symm ha γ hγ).eq_of_mem_resolvent hh.le
      ⟨w₀, hw, rfl⟩ (hM.isResolvent_eulerStep hh (x₀ + h • w₀))
  have hstep1 : x₀ - hM.eulerStep h x₀ = h • hM.eulerStep h w₀ := by
    have hlin : hM.eulerStep h (x₀ + h • w₀) = hM.eulerStep h x₀ + h • hM.eulerStep h w₀ := by
      rw [waveEulerStep_add ι ha_symm ha γ hγ hh, waveEulerStep_smul ι ha_symm ha γ hγ hh]
    rw [sub_eq_iff_eq_add, add_comm, ← hlin, ← hmem]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add, ← ih]
    have hdiff := congrArg ((hM.eulerStep h)^[n]) hstep1
    rw [iterate_waveEulerStep_sub ι ha_symm ha γ hγ hh,
      iterate_waveEulerStep_smul ι ha_symm ha γ hγ hh,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at hdiff
    rw [← hdiff]
    abel

/-- Every domain trajectory of `waveSemigroup` satisfies `W(t) x₀ = x₀ - ∫ 0..t, W(s) w₀`. -/
theorem waveSemigroup_integral_eq_of_mem {x₀ w₀ : EnergySpace H ha_symm ha}
    (hw : w₀ ∈ waveOperator ι ha_symm ha γ x₀) {t : ℝ} (ht : 0 ≤ t) :
    waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀ =
      x₀ - ∫ s in (0 : ℝ)..t, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀ := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [waveSemigroup_zero]
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hw_cl : w₀ ∈ closure (waveOperator ι ha_symm ha γ).domain := hcl.symm ▸ mem_univ w₀
  have hx_cl : x₀ ∈ closure (waveOperator ι ha_symm ha γ).domain := hcl.symm ▸ mem_univ x₀
  have hcont : ContinuousOn
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (Icc 0 t) :=
    (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀).mono fun _ hs ↦ hs.1
  have hL : Tendsto (fun n : ℕ ↦
      x₀ - ((hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1]) x₀)
      atTop (𝓝 (x₀ - waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀)) := by
    have hlim := hM.nonlinearExponentialFormula hx_cl t
    rw [← waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht x₀] at hlim
    exact tendsto_const_nhds.sub hlim
  have hR : Tendsto (fun n : ℕ ↦
      (t / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1),
        ((hM.eulerStep (t / ((n : ℝ) + 1)))^[k + 1]) w₀)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀)) := by
    have hu_cont : UniformContinuousOn
        (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    have hstep_lim : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    have hunif := hM.implicit_euler_uniform_convergence hw_cl
      (fun n ↦ div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hstep_lim t
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : 0 < ε / (3 * t) := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu_cont (ε / (3 * t)) hη
    have hu_ev := Metric.tendstoUniformlyOn_iff.mp hunif (ε / (3 * t)) hη
    filter_upwards [hu_ev, hstep_lim.eventually (gt_mem_nhds hδ)] with n hn hstep_lt
    let h := t / ((n : ℝ) + 1)
    have hh : 0 < h := div_pos hpos (by positivity)
    have hmesh : ((n : ℝ) + 1) * h = t := by dsimp [h]; field_simp
    have hsum_int :
        ∑ k ∈ Finset.range (n + 1), ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀ =
          ∫ s in (0 : ℝ)..t, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀ := by
      have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n + 1)
        (a := fun k ↦ (k : ℝ) * h)
        (f := fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (fun k hk ↦ ?_)
      · simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one, hmesh] at hpart
        exact hpart
      · have hk1 : (k : ℝ) * h ∈ Icc 0 t := ⟨by positivity, by
          nlinarith only [show (k : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hk.le, hmesh, hh.le]⟩
        have hk2 : ((k + 1 : ℕ) : ℝ) * h ∈ Icc 0 t := ⟨by positivity, by
          rw [Nat.cast_add, Nat.cast_one, ← hmesh]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh.le⟩
        exact (hcont.mono (Icc_subset_Icc hk1.1 hk2.2)).intervalIntegrable_of_Icc
          (by rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hh.le])
    have hsum_const :
        h • ∑ k ∈ Finset.range (n + 1), ((hM.eulerStep h)^[k + 1]) w₀ =
          ∑ k ∈ Finset.range (n + 1), ∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            ((hM.eulerStep h)^[k + 1]) w₀ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]
    rw [dist_eq_norm, hsum_const, ← hsum_int, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hcell : ∀ k ∈ Finset.range (n + 1),
        ‖(∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), ((hM.eulerStep h)^[k + 1]) w₀) -
          ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀‖ ≤
          h * (ε / (3 * t) + ε / (3 * t)) := by
      intro k hk
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hk_le : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by nlinarith only [hh.le]
      have hk1_mem : ((k : ℝ) + 1) * h ∈ Icc 0 t := ⟨by positivity, by
        rw [← hmesh]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk_lt) hh.le⟩
      have hfloor : ⌊(((k : ℝ) + 1) * h) / h⌋₊ = k + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne']
        exact_mod_cast Nat.floor_natCast (k + 1)
      have hunif_k : dist (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (((k : ℝ) + 1) * h) w₀)
          (((hM.eulerStep h)^[k + 1]) w₀) < ε / (3 * t) := by
        have h' := hn (((k : ℝ) + 1) * h) hk1_mem
        rw [hfloor,
          ← waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ hk1_mem.1] at h'
        exact h'
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((hcont.mono (Icc_subset_Icc (by positivity) hk1_mem.2)).intervalIntegrable_of_Icc hk_le)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / (3 * t) + ε / (3 * t)) (fun s hs ↦ ?_)).trans ?_
      · have hs' : s ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
          ⟨(uIoc_of_le hk_le ▸ hs).1.le, (uIoc_of_le hk_le ▸ hs).2⟩
        have hs_mem : s ∈ Icc 0 t :=
          ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) * h).trans hs'.1, hs'.2.trans hk1_mem.2⟩
        have hdist_s : dist (((k : ℝ) + 1) * h) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.2)]
          have : ((k : ℝ) + 1) * h - s ≤ h := by linarith only [hs'.1]
          exact this.trans_lt hstep_lt
        have hmod_s := hmod _ hk1_mem _ hs_mem hdist_s
        rw [dist_comm] at hunif_k
        have htri := (dist_triangle (((hM.eulerStep h)^[k + 1]) w₀)
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (((k : ℝ) + 1) * h) w₀)
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀)).trans_lt
            (add_lt_add hunif_k hmod_s)
        rw [dist_eq_norm] at htri
        exact htri.le
      · rw [abs_of_nonneg (by ring_nf; positivity : 0 ≤ ((k : ℝ) + 1) * h - (k : ℝ) * h),
          show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, mul_comm]
    calc ∑ k ∈ Finset.range (n + 1),
        ‖(∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), ((hM.eulerStep h)^[k + 1]) w₀) -
          ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀‖
      _ ≤ ∑ _ ∈ Finset.range (n + 1), h * (ε / (3 * t) + ε / (3 * t)) :=
        Finset.sum_le_sum hcell
      _ = t * (ε / (3 * t) + ε / (3 * t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          Nat.cast_add, Nat.cast_one, hmesh]
      _ = (2 / 3 : ℝ) * ε := by field_simp; ring
      _ < ε := by linarith only [hε]
  have heq : ∀ n : ℕ,
      x₀ - ((hM.eulerStep (t / ((n : ℝ) + 1)))^[n + 1]) x₀ =
      (t / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1),
        ((hM.eulerStep (t / ((n : ℝ) + 1)))^[k + 1]) w₀ := fun n ↦
    wave_resolvent_telescope ι ha_symm ha γ hγ _ (div_pos hpos (by positivity)) hw (n + 1)
  simp_rw [heq] at hL
  have hfin := tendsto_nhds_unique hL hR
  rw [← hfin]
  abel

/-- Every domain trajectory of `waveSemigroup` is differentiable on `(0, ∞)` and stays
in `waveOperator.domain` with `d/dt (W(t) x₀) = -W(t) w₀ ∈ - waveOperator (W(t) x₀)`. -/
theorem hasDerivAt_waveSemigroup_of_mem {x₀ w₀ : EnergySpace H ha_symm ha}
    (hw : w₀ ∈ waveOperator ι ha_symm ha γ x₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀)
      (-waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀) t ∧
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀ ∈
        waveOperator ι ha_symm ha γ
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀) := by
  have hcont : ContinuousOn
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (Ici 0) :=
    continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀
  have hi : HasDerivAt
      (fun s ↦ x₀ - ∫ r in (0 : ℝ)..s, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ r w₀)
      (-waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀) t := by
    have hcont_Ioi : ContinuousOn
        (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (Ioi 0) :=
      hcont.mono Ioi_subset_Ici_self
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
      ((hcont.mono (fun _ hs ↦ hs.1)).intervalIntegrable_of_Icc ht.le)
      (hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hcont_Ioi t ht).continuousAt (Ioi_mem_nhds ht))
    have hsub := (hasDerivAt_const t x₀).sub h1
    rw [zero_sub] at hsub
    exact hsub
  have hd : HasDerivAt (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀)
      (-waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀) t :=
    hi.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact waveSemigroup_integral_eq_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw hs.le)
  have hM := waveOperator_isMaximallyMonotone ι ha_symm ha γ hγ
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hint := hM.mildEvolution_isIntegralSolution (hcl.symm ▸ mem_univ x₀)
  have hd_mild : HasDerivAt (fun s ↦ hM.mildEvolution s x₀)
      (-waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀) t :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ hs.le x₀).symm)
  have hmem := hint.neg_mem_of_hasDerivAt hM ht hd_mild
  rw [neg_neg, ← waveSemigroup_apply_of_nonneg ι hι_inj hι_dense ha_symm ha γ hγ ht.le x₀] at hmem
  exact ⟨hd, hmem⟩

private theorem waveSemigroup_energy_identity_of_mem {x₀ w₀ : EnergySpace H ha_symm ha}
    (hw : w₀ ∈ waveOperator ι ha_symm ha γ x₀) {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x₀‖ ^ 2 +
      γ * ∫ t in (0 : ℝ)..T,
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀).vel‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [waveSemigroup_zero]
  let y (t : ℝ) := waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀
  have hcont_y : ContinuousOn y (Icc 0 T) :=
    (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ x₀).mono fun _ hs ↦ hs.1
  have hcont_w : ContinuousOn
      (fun t ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀) (Icc 0 T) :=
    (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀).mono fun _ hs ↦ hs.1
  have hcont_e : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖y t‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.mul (hcont_y.norm.pow 2)
  have hcont_g : ContinuousOn
      (fun t ↦ -⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀, y t⟫_ℝ) (Icc 0 T) :=
    (hcont_w.inner hcont_y).neg
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖y s‖ ^ 2)
        (-⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀, y t⟫_ℝ) t := by
    intro t ht
    have hd := (hasDerivAt_waveSemigroup_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw ht.1).1
    have hsq := (hd.inner ℝ hd).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    · ext s
      rw [real_inner_self_eq_norm_sq]
    · simp only [y, inner_neg_left, inner_neg_right, real_inner_comm]
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT_pos hderiv
    (hcont_g.intervalIntegrable_of_Icc hT)
    ((hcont_e 0 (left_mem_Icc.mpr hT)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hT_pos)))
    ((hcont_e T (right_mem_Icc.mpr hT)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hT_pos)))
  have h0 : y 0 = x₀ := by simp [y, waveSemigroup_zero]
  have heq_int : ∫ t in (0 : ℝ)..T,
      (-⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀, y t⟫_ℝ) =
      -(γ * ∫ t in (0 : ℝ)..T, ‖(y t).vel‖ ^ 2) := by
    rw [intervalIntegral.integral_neg]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (uIcc_of_le hT ▸ ht).1
    have hmem : waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t w₀ ∈
        waveOperator ι ha_symm ha γ (y t) := by
      rcases ht0.eq_or_lt with rfl | hpos
      · simpa [y, waveSemigroup_zero] using hw
      · exact (hasDerivAt_waveSemigroup_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw hpos).2
    simpa [y] using waveOperator_inner_self ι ha_symm ha γ hmem
  dsimp only [y] at hftc heq_int h0
  rw [heq_int, h0] at hftc
  linarith only [hftc]

private theorem continuous_waveVel_sq_integral {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun x : EnergySpace H ha_symm ha ↦
      ∫ t in (0 : ℝ)..T,
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hT1 : 0 < T + 1 := by linarith
  let M := ‖x‖ + 1
  have hM : 0 ≤ M := by positivity
  let δ := min (1 : ℝ) (ε / ((T + 1) * (2 * M + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hy1 : ‖y - x‖ < 1 := by
    simpa only [dist_eq_norm] using hy.trans_le (min_le_left _ _)
  have hyM : ‖y‖ ≤ M := by
    have := norm_sub_norm_le y x
    linarith
  have hcont_fn : ∀ z : EnergySpace H ha_symm ha, ContinuousOn (fun t ↦
      ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z).vel‖ ^ 2) (Icc 0 T) := fun z ↦
    (((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
      (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ z)).mono
        fun _ ht ↦ ht.1).norm.pow 2
  have hsub_int : (∫ t in (0 : ℝ)..T,
      ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ ^ 2) -
      (∫ t in (0 : ℝ)..T,
      ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2) =
      ∫ t in (0 : ℝ)..T,
      (‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ ^ 2 -
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2) :=
    (intervalIntegral.integral_sub
      ((hcont_fn y).intervalIntegrable_of_Icc hT)
      ((hcont_fn x).intervalIntegrable_of_Icc hT)).symm
  rw [Real.dist_eq, hsub_int]
  have h_vel_norm_le : ∀ z : EnergySpace H ha_symm ha, ∀ t : ℝ,
      ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z).vel‖ ≤ ‖z‖ := by
    intro z t
    have h1 := (velProj ha_symm ha).le_opNorm
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z)
    have h2 : ‖velProj (H := H) ha_symm ha‖ ≤ 1 := by
      dsimp only [velProj]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h3 := waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ t z
    calc ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z).vel‖
      _ ≤ ‖velProj ha_symm ha‖ * ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t z‖ := h1
      _ ≤ 1 * ‖z‖ := mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _
  have hpt : ∀ t ∈ uIoc 0 T,
      ‖‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ ^ 2 -
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2‖ ≤
        (2 * M + 1) * ‖y - x‖ := by
    intro t _
    have hny : ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ ≤ M :=
      (h_vel_norm_le y t).trans hyM
    have hnx : ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ≤ M :=
      (h_vel_norm_le x t).trans (by dsimp [M]; linarith)
    have hdiff_vel :
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel -
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ≤ ‖y - x‖ := by
      have heq : (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel -
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel =
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t (y - x)).vel := by
        simp [map_sub]
      rw [heq]
      exact h_vel_norm_le (y - x) t
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
    have hadd : |‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ +
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖| ≤ 2 * M + 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hsub : |‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t y).vel‖ -
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖| ≤ ‖y - x‖ :=
      (abs_norm_sub_norm_le _ _).trans hdiff_vel
    exact mul_le_mul hadd hsub (abs_nonneg _) (by positivity)
  have hint_b := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hint_b
  have hyδ : ‖y - x‖ < ε / ((T + 1) * (2 * M + 1)) := by
    simpa only [dist_eq_norm] using hy.trans_le (min_le_right _ _)
  have hmul : ((2 * M + 1) * ‖y - x‖) * |T - 0| < ε := by
    rw [sub_zero, abs_of_nonneg hT]
    have h1 : (2 * M + 1) * ‖y - x‖ < ε / (T + 1) := by
      have := mul_lt_mul_of_pos_left hyδ (by positivity : 0 < 2 * M + 1)
      convert this using 1
      field_simp
    have h2 : ((2 * M + 1) * ‖y - x‖) * T ≤ ((2 * M + 1) * ‖y - x‖) * (T + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ((2 * M + 1) * ‖y - x‖) * (T + 1) < (ε / (T + 1)) * (T + 1) :=
      mul_lt_mul_of_pos_right h1 hT1
    rw [div_mul_cancel₀ _ hT1.ne'] at h3
    exact h2.trans_lt h3
  exact hint_b.trans_lt hmul

/-- **Energy dissipation and conservation identity** on the entire energy space `EnergySpace`:
for every `x₀ ∈ V × H` and `T ≥ 0`,
`1/2 ‖W(T) x₀‖_E² + γ ∫₀^T ‖(W(t) x₀).vel‖_H² = 1/2 ‖x₀‖_E²`. -/
@[main_result, folklore]
theorem waveSemigroup_energy_identity (x₀ : EnergySpace H ha_symm ha) {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x₀‖ ^ 2 +
      γ * ∫ t in (0 : ℝ)..T,
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀).vel‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := by
  let Φ (x : EnergySpace H ha_symm ha) : ℝ :=
    (1 / 2 : ℝ) * ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x‖ ^ 2 +
      γ * (∫ t in (0 : ℝ)..T,
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2) -
      (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hΦ_zero : ∀ x ∈ (waveOperator ι ha_symm ha γ).domain, Φ x = 0 := by
    rintro x ⟨w, hw⟩
    dsimp only [Φ]
    exact sub_eq_zero.mpr
      (waveSemigroup_energy_identity_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw hT)
  have hcT : Continuous (fun x : EnergySpace H ha_symm ha ↦
      (1 / 2 : ℝ) * ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x‖ ^ 2) :=
    continuous_const.mul ((waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T).continuous.norm.pow 2)
  have hcInt : Continuous (fun x : EnergySpace H ha_symm ha ↦
      γ * (∫ t in (0 : ℝ)..T,
        ‖(waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x).vel‖ ^ 2)) :=
    continuous_const.mul (continuous_waveVel_sq_integral ι hι_inj hι_dense ha_symm ha γ hγ hT)
  have hc0 : Continuous (fun x : EnergySpace H ha_symm ha ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hΦ_cont : Continuous Φ := by
    convert (hcT.add hcInt).sub hc0 using 1
  have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
  have hx_mem : x₀ ∈ closure (waveOperator ι ha_symm ha γ).domain := hcl.symm ▸ mem_univ x₀
  have h0 : Φ x₀ = 0 :=
    (isClosed_singleton.preimage hΦ_cont).closure_subset_iff.mpr hΦ_zero hx_mem
  dsimp only [Φ] at h0
  exact sub_eq_zero.mp h0

/-- **Exact energy conservation for the undamped wave semigroup** (`γ = 0`):
`‖W(t) x‖_E = ‖x‖_E` for every `x ∈ EnergySpace` and `t ≥ 0`. -/
@[main_result, folklore]
theorem waveSemigroup_energy_conserved (x₀ : EnergySpace H ha_symm ha) {T : ℝ} (hT : 0 ≤ T) :
    ‖waveSemigroup ι hι_inj hι_dense ha_symm ha 0 le_rfl T x₀‖ = ‖x₀‖ := by
  have he := waveSemigroup_energy_identity ι hι_inj hι_dense ha_symm ha 0 le_rfl x₀ hT
  simp only [zero_mul, add_zero] at he
  have hsq : ‖waveSemigroup ι hι_inj hι_dense ha_symm ha 0 le_rfl T x₀‖ ^ 2 = ‖x₀‖ ^ 2 := by
    linarith only [he]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

end Mild

end WaveSemigroup

end OptimizationDynamics.PDE.Hyperbolic
