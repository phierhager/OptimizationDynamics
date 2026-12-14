/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# A lower barrier for the power-rate family

A power anchor changes the width of the slow types while preserving the
direct term and damping coefficient. The barrier compares to the stationary
profile and attains the claimed algebraic rate at an explicit moving type.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

/-- The power-law anchor in the sharpness family. -/
noncomputable def powerCost (α c : ℝ) : ℝ := 1 - (1 - c) ^ α

/-- The explicit terminal stationary profile for the power-law anchor. -/
noncomputable def powerCostStationary (α c : ℝ) : ℝ :=
  1 - (1 / (1 + α)) * (1 - c) ^ α

/-- The derivative of the stationary profile below the terminal type. -/
noncomputable def powerCostSlope (α c : ℝ) : ℝ :=
  α / (1 + α) * (1 - c) ^ (α - 1)

theorem powerCost_continuous {α : ℝ} (hα : 0 < α) : Continuous (powerCost α) := by
  exact continuous_const.sub
    ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr hα.le))

theorem powerCost_monotone {α : ℝ} (hα : 0 < α) :
    MonotoneOn (powerCost α) (Icc 0 1) := by
  intro a _ b hb hab
  exact sub_le_sub_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hb.2) (sub_le_sub_left hab 1) hα.le) 1

theorem powerCostStationary_continuous {α : ℝ} (hα : 0 < α) :
    Continuous (powerCostStationary α) := by
  exact continuous_const.sub (continuous_const.mul
    ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr hα.le)))

theorem powerCostStationary_hasDerivAt {α c : ℝ} (_hα : 0 < α) (hc : c < 1) :
    HasDerivAt (powerCostStationary α) (powerCostSlope α c) c := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have hd := ((((hasDerivAt_id c).const_sub 1).rpow_const (p := α) (Or.inl hr.ne')).const_mul
    (1 / (1 + α))).const_sub 1
  convert! hd using 1
  dsimp [powerCostSlope]
  ring

theorem powerCost_balance {α c : ℝ} (hα : 0 < α) (hc : c < 1) :
    (1 - c) * powerCostSlope α c = powerCostStationary α c - powerCost α c := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have hp : (1 - c) * (1 - c) ^ (α - 1) = (1 - c) ^ α := by
    calc
      _ = (1 - c) ^ (1 : ℝ) * (1 - c) ^ (α - 1) := by rw [Real.rpow_one]
      _ = (1 - c) ^ ((1 : ℝ) + (α - 1)) := (Real.rpow_add hr _ _).symm
      _ = (1 - c) ^ α := by congr 1; ring
  dsimp [powerCostSlope, powerCostStationary, powerCost]
  have hn : 1 + α ≠ 0 := by linarith
  field_simp
  linear_combination α * hp

/-- The stationary profile plus a positive power perturbation at initial time. -/
noncomputable def powerSharpInitial (α k c : ℝ) : ℝ :=
  powerCostStationary α c + k * (1 - c) ^ α

theorem powerSharpInitial_strictMono {α k : ℝ} (hα : 0 < α)
    (hk : k < 1 / (1 + α)) :
    StrictMonoOn (powerSharpInitial α k) (Icc 0 1) := by
  intro a _ b hb hab
  have hp := Real.rpow_lt_rpow (sub_nonneg.mpr hb.2)
    (sub_lt_sub_left hab 1) hα
  have hm := mul_lt_mul_of_pos_left hp (sub_pos.mpr hk)
  dsimp [powerSharpInitial, powerCostStationary]
  nlinarith

theorem powerSharpInitial_feasible {α k : ℝ} (hα : 0 < α) (hk : 0 ≤ k)
    (hk1 : k ≤ 1 / (1 + α)) :
    ContinuousOn (powerSharpInitial α k) (Icc 0 1) ∧
      MonotoneOn (powerSharpInitial α k) (Icc 0 1) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, powerCost α c ≤ powerSharpInitial α k c ∧
        powerSharpInitial α k c ≤ powerCost α 1 := by
  have hκ : 0 < 1 / (1 + α) := by positivity
  have hκ1 : 1 / (1 + α) ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 1 + α)).mpr
    linarith
  have hform : ∀ c, powerSharpInitial α k c = 1 - (1 / (1 + α) - k) * (1 - c) ^ α := by
    intro c
    dsimp [powerSharpInitial, powerCostStationary]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact ((powerCostStationary_continuous hα).add (continuous_const.mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr hα.le)))).continuousOn
  · intro a _ b hb hab
    rw [hform a, hform b]
    have hp := Real.rpow_le_rpow (sub_nonneg.mpr hb.2) (sub_le_sub_left hab 1) hα.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hk1)) 1
  · intro c hc
    have hp := Real.rpow_nonneg (sub_nonneg.mpr hc.2) α
    change powerCost α c ≤ powerSharpInitial α k c ∧ powerSharpInitial α k c ≤ powerCost α 1
    rw [hform c]
    simp only [powerCost, sub_self, Real.zero_rpow hα.ne', sub_zero]
    constructor
    · nlinarith
    · nlinarith

/-- The spatially dependent decaying perturbation used for the lower rate bound. -/
noncomputable def powerSharpBarrier (α k C t c : ℝ) : ℝ :=
  k * (1 - c) ^ α * Real.exp (-(C * t * (1 - c) ^ (1 - α)))

/-- The time derivative of the lower-barrier perturbation. -/
noncomputable def powerSharpTime (α k C t c : ℝ) : ℝ :=
  -C * k * (1 - c) * Real.exp (-(C * t * (1 - c) ^ (1 - α)))

/-- The spatial derivative of the lower-barrier perturbation. -/
noncomputable def powerSharpCost (α k C t c : ℝ) : ℝ :=
  -(k * α * (1 - c) ^ (α - 1)) * Real.exp (-(C * t * (1 - c) ^ (1 - α))) +
    k * (1 - c) ^ α * Real.exp (-(C * t * (1 - c) ^ (1 - α))) *
      (C * t * (1 - α) * (1 - c) ^ ((1 - α) - 1))

theorem powerSharpBarrier_continuous {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (k C : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ powerSharpBarrier α k C q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.2) ^ α) :=
    (continuous_const.sub continuous_snd).rpow_const (fun _ ↦ Or.inr hα.le)
  have h2 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.2) ^ (1 - α)) :=
    (continuous_const.sub continuous_snd).rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hα1))
  exact (continuous_const.mul h1).mul
    (Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul h2).neg))

theorem powerSharpBarrier_time {α c : ℝ} (hc : c < 1) (k C t : ℝ) :
    HasDerivAt (fun s ↦ powerSharpBarrier α k C s c) (powerSharpTime α k C t c) t := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have hp : (1 - c) ^ α * (1 - c) ^ (1 - α) = 1 - c := by
    rw [← Real.rpow_add hr]
    rw [show α + (1 - α) = (1 : ℝ) by ring, Real.rpow_one]
  have hin : HasDerivAt (fun s : ℝ ↦ C * s * (1 - c) ^ (1 - α))
      (C * (1 - c) ^ (1 - α)) t := by
    simpa using! ((hasDerivAt_id t).const_mul C).mul_const ((1 - c) ^ (1 - α))
  have hd := hin.neg.exp.const_mul
    (k * (1 - c) ^ α)
  convert! hd using 1
  dsimp [powerSharpTime]
  linear_combination C * k * Real.exp (-(C * t * (1 - c) ^ (1 - α))) * hp

theorem powerSharpBarrier_cost {α c : ℝ} (hc : c < 1) (k C t : ℝ) :
    HasDerivAt (powerSharpBarrier α k C t) (powerSharpCost α k C t c) c := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have h1 := (((hasDerivAt_id c).const_sub 1).rpow_const (p := α) (Or.inl hr.ne')).const_mul k
  have h2 := (((((hasDerivAt_id c).const_sub 1).rpow_const
    (p := 1 - α) (Or.inl hr.ne')).const_mul (C * t)).neg).exp
  convert! h1.mul h2 using 1
  dsimp [powerSharpCost]
  ring

/-- The positive amplitude used in the sharp power family. -/
noncomputable def sharpFamilyK (α : ℝ) : ℝ := (1 / (1 + α)) / 2

/-- The positive exponential decay coefficient in the moving lower barrier. -/
noncomputable def sharpFamilyC (α : ℝ) : ℝ := 2 * (1 + α) ^ 2 / α

theorem sharpFamily_constants {α : ℝ} (hα : 0 < α) :
    0 < sharpFamilyK α ∧ sharpFamilyK α < 1 / (1 + α) ∧
      0 < sharpFamilyC α ∧
      sharpFamilyC α * α * (1 / (1 + α) - sharpFamilyK α) = 1 + α := by
  have hκ : 0 < 1 / (1 + α) := by positivity
  refine ⟨by exact half_pos hκ, by dsimp [sharpFamilyK]; linarith, ?_, ?_⟩
  · unfold sharpFamilyC
    positivity
  · dsimp [sharpFamilyC, sharpFamilyK]
    have hn : 1 + α ≠ 0 := by linarith
    field_simp
    ring

variable {p α : ℝ}

/-! ### The exponent `α = 1/p` and the constants -/

theorem powerFamily_alpha_eq (hp : 1 < p) (hαp : α * p = 1) : α = 1 / p :=
  (eq_div_iff (by linarith : p ≠ 0)).mpr hαp

theorem powerFamily_alpha_pos (hp : 1 < p) (hαp : α * p = 1) : 0 < α := by
  rw [powerFamily_alpha_eq hp hαp]
  exact div_pos one_pos (by linarith)

theorem powerFamily_alpha_lt_one (hp : 1 < p) (hαp : α * p = 1) : α < 1 := by
  rw [powerFamily_alpha_eq hp hαp]
  exact (div_lt_one (by linarith)).mpr hp

/-- `α/(1-α) = 1/(p-1)`. -/
theorem powerFamily_exponent (hp : 1 < p) (hαp : α * p = 1) :
    -α / (1 - α) = -1 / (p - 1) := by
  have hα1 := powerFamily_alpha_lt_one hp hαp
  apply (div_eq_div_iff (sub_pos.mpr hα1).ne' (by linarith : p - 1 ≠ 0)).mpr
  linear_combination (-1 : ℝ) * hαp

/-- `κ - k = k`. -/
theorem powerFamily_kappa_sub_k (α : ℝ) : 1 / (1 + α) - sharpFamilyK α = sharpFamilyK α := by
  unfold sharpFamilyK
  ring

theorem powerFamily_k_pos (hp : 1 < p) (hαp : α * p = 1) : 0 < sharpFamilyK α :=
  (sharpFamily_constants (powerFamily_alpha_pos hp hαp)).1

theorem powerFamily_D_pos (hp : 1 < p) (hαp : α * p = 1) : 0 < sharpFamilyC α :=
  (sharpFamily_constants (powerFamily_alpha_pos hp hαp)).2.2.1

/-- `D α k = 1 + α`. -/
theorem powerFamily_D_alpha_k (hp : 1 < p) (hαp : α * p = 1) :
    sharpFamilyC α * α * sharpFamilyK α = 1 + α := by
  have h := (sharpFamily_constants (powerFamily_alpha_pos hp hαp)).2.2.2
  rwa [powerFamily_kappa_sub_k] at h

theorem powerFamily_alpha_mul_k_pos (hp : 1 < p) (hαp : α * p = 1) :
    0 < α * sharpFamilyK α :=
  mul_pos (powerFamily_alpha_pos hp hαp) (powerFamily_k_pos hp hαp)

/-! ### Step (a): the anchor `μ = powerCost α` -/

theorem powerCost_one_eq (hα : 0 < α) : powerCost α 1 = 1 := by
  simp [powerCost, Real.zero_rpow hα.ne']

/-- **Step (a).** `μ` is continuous and monotone on `[0,1]`, `μ 1 = 1`, and `A = w^p` with
`w = 1 - μ`. -/
theorem powerFamily_anchor (hp : 1 < p) (hαp : α * p = 1) :
    ContinuousOn (powerCost α) (Icc 0 1) ∧ MonotoneOn (powerCost α) (Icc 0 1) ∧
      powerCost α 1 = 1 ∧ ∀ c ∈ Icc (0 : ℝ) 1, 1 - c = (1 - powerCost α c) ^ p := by
  have hα := powerFamily_alpha_pos hp hαp
  refine ⟨(powerCost_continuous hα).continuousOn, powerCost_monotone hα, powerCost_one_eq hα,
    fun c hc ↦ ?_⟩
  rw [show 1 - powerCost α c = (1 - c) ^ α by unfold powerCost; ring,
    ← Real.rpow_mul (sub_nonneg.mpr hc.2), hαp, Real.rpow_one]

/-! ### Step (b): the rest point `s = powerCostStationary α` -/

theorem powerCostSlope_eq (α c : ℝ) :
    powerCostSlope α c = 1 / (1 + α) * α * (1 - c) ^ (α - 1) := by
  unfold powerCostSlope
  ring

/-- **Step (b).** `s` is continuous on `[0,1]`, `s 1 = 1`, and on `[0,1)` it has slope
`κ α (1-c)^(α-1)` with `A s' = B (s - μ)`. -/
theorem powerFamily_rest (hp : 1 < p) (hαp : α * p = 1) :
    ContinuousOn (powerCostStationary α) (Icc 0 1) ∧ powerCostStationary α 1 = 1 ∧
      ∀ c ∈ Ico (0 : ℝ) 1,
        HasDerivAt (powerCostStationary α) (1 / (1 + α) * α * (1 - c) ^ (α - 1)) c ∧
        (1 - c) * (1 / (1 + α) * α * (1 - c) ^ (α - 1)) =
          1 * (powerCostStationary α c - powerCost α c) := by
  have hα := powerFamily_alpha_pos hp hαp
  refine ⟨(powerCostStationary_continuous hα).continuousOn, ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · simp [powerCostStationary, Real.zero_rpow hα.ne']
  · rw [← powerCostSlope_eq]
    exact powerCostStationary_hasDerivAt hα hc.2
  · rw [← powerCostSlope_eq, one_mul]
    exact powerCost_balance hα hc.2

/-! ### Step (c): the initial strategy `b = powerSharpInitial α k` -/

theorem powerSharpInitial_family_eq (α c : ℝ) :
    powerSharpInitial α (sharpFamilyK α) c = 1 - sharpFamilyK α * (1 - c) ^ α := by
  unfold powerSharpInitial powerCostStationary sharpFamilyK
  ring

/-- **Step (c).** `b c = 1 - k (1-c)^α` is continuous and strictly increasing on `[0,1]`,
with `μ ≤ b ≤ 1` there. -/
theorem powerFamily_initial (hp : 1 < p) (hαp : α * p = 1) :
    (∀ c, powerSharpInitial α (sharpFamilyK α) c = 1 - sharpFamilyK α * (1 - c) ^ α) ∧
    ContinuousOn (powerSharpInitial α (sharpFamilyK α)) (Icc 0 1) ∧
    StrictMonoOn (powerSharpInitial α (sharpFamilyK α)) (Icc 0 1) ∧
    ∀ c ∈ Icc (0 : ℝ) 1, powerCost α c ≤ powerSharpInitial α (sharpFamilyK α) c ∧
      powerSharpInitial α (sharpFamilyK α) c ≤ 1 := by
  have hα := powerFamily_alpha_pos hp hαp
  obtain ⟨hk, hkκ, -, -⟩ := sharpFamily_constants hα
  have hb := powerSharpInitial_feasible hα hk.le hkκ.le
  refine ⟨powerSharpInitial_family_eq α, hb.1, powerSharpInitial_strictMono hα hkκ,
    fun c hc ↦ ?_⟩
  have h := hb.2.2 c hc
  exact ⟨h.1, h.2.trans_eq (powerCost_one_eq hα)⟩

/-! ### Step (d): the barrier `W = s + ψ` -/

/-- `Q = exp(-D t (1-c)^(1-α))`. -/
noncomputable def powerFamilyQ (α t c : ℝ) : ℝ :=
  Real.exp (-(sharpFamilyC α * t * (1 - c) ^ (1 - α)))

/-- The lower barrier `W = s + ψ` with `ψ = powerSharpBarrier α k D`. -/
noncomputable def powerFamilyW (α t c : ℝ) : ℝ :=
  powerCostStationary α c + powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c

/-- `∂ₜψ = ∂ₜW = -D k (1-c) Q`. -/
noncomputable def powerFamilyPsiT (α t c : ℝ) : ℝ :=
  -(sharpFamilyC α * sharpFamilyK α * (1 - c) * powerFamilyQ α t c)

/-- `∂_c ψ = -k α (1-c)^(α-1) Q + k D t (1-α) Q`. -/
noncomputable def powerFamilyPsiC (α t c : ℝ) : ℝ :=
  -(sharpFamilyK α * α * (1 - c) ^ (α - 1) * powerFamilyQ α t c) +
    sharpFamilyK α * sharpFamilyC α * t * (1 - α) * powerFamilyQ α t c

/-- `∂_c W = s' + ∂_c ψ = κ α (1-c)^(α-1) + ∂_c ψ`. -/
noncomputable def powerFamilyWc (α t c : ℝ) : ℝ :=
  1 / (1 + α) * α * (1 - c) ^ (α - 1) + powerFamilyPsiC α t c

theorem powerFamilyQ_pos (α t c : ℝ) : 0 < powerFamilyQ α t c := Real.exp_pos _

theorem powerFamilyQ_le_one (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c ≤ 1) : powerFamilyQ α t c ≤ 1 := by
  have hα1 := powerFamily_alpha_lt_one hp hαp
  have hD := powerFamily_D_pos hp hαp
  unfold powerFamilyQ
  apply Real.exp_le_one_iff.mpr
  have h := mul_nonneg (mul_nonneg hD.le ht)
    (Real.rpow_nonneg (sub_nonneg.mpr hc) (1 - α))
  linarith

theorem powerSharpBarrier_family_eq (α t c : ℝ) :
    powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c =
      sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c := rfl

theorem powerFamilyPsiT_eq (α t c : ℝ) :
    powerFamilyPsiT α t c = powerSharpTime α (sharpFamilyK α) (sharpFamilyC α) t c := by
  unfold powerFamilyPsiT powerSharpTime powerFamilyQ
  ring

theorem powerFamilyPsiC_eq {α t c : ℝ} (hc : c < 1) :
    powerFamilyPsiC α t c = powerSharpCost α (sharpFamilyK α) (sharpFamilyC α) t c := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have hpow : (1 - c) ^ α * (1 - c) ^ ((1 - α) - 1) = 1 := by
    rw [← Real.rpow_add hr, show α + ((1 - α) - 1) = 0 by ring, Real.rpow_zero]
  unfold powerFamilyPsiC powerSharpCost powerFamilyQ
  linear_combination (-(sharpFamilyK α * sharpFamilyC α * t * (1 - α) *
    Real.exp (-(sharpFamilyC α * t * (1 - c) ^ (1 - α))))) * hpow

theorem powerFamilyWc_eq {α t c : ℝ} (hc : c < 1) :
    powerFamilyWc α t c =
      powerCostSlope α c + powerSharpCost α (sharpFamilyK α) (sharpFamilyC α) t c := by
  rw [powerFamilyWc, powerFamilyPsiC_eq hc, powerCostSlope_eq]

theorem powerFamilyW_continuous (hp : 1 < p) (hαp : α * p = 1) :
    Continuous (fun q : ℝ × ℝ ↦ powerFamilyW α q.1 q.2) :=
  ((powerCostStationary_continuous (powerFamily_alpha_pos hp hαp)).comp continuous_snd).add
    (powerSharpBarrier_continuous (powerFamily_alpha_pos hp hαp)
      (powerFamily_alpha_lt_one hp hαp).le _ _)

/-- The time derivative of `ψ`, hence of `W`: `∂ₜW = -D k (1-c) Q`. -/
theorem powerFamilyW_hasDerivAt_time {α t c : ℝ} (hc : c < 1) :
    HasDerivAt (fun τ ↦ powerFamilyW α τ c) (powerFamilyPsiT α t c) t := by
  rw [powerFamilyPsiT_eq]
  exact (powerSharpBarrier_time (α := α) hc (sharpFamilyK α) (sharpFamilyC α) t).const_add
    (powerCostStationary α c)

/-- The cost derivative of `W`: `∂_c W = κ α (1-c)^(α-1) - k α (1-c)^(α-1) Q + k D t (1-α) Q`. -/
theorem powerFamilyW_hasDerivAt_cost {α t c : ℝ} (hα : 0 < α) (hc : c < 1) :
    HasDerivAt (fun x ↦ powerFamilyW α t x) (powerFamilyWc α t c) c := by
  rw [powerFamilyWc_eq hc]
  exact (powerCostStationary_hasDerivAt hα hc).fun_add (powerSharpBarrier_cost hc _ _ t)

/-- `∂_c ψ ≥ -k α (1-c)^(α-1) Q`. -/
theorem powerFamilyPsiC_ge (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t) :
    -(sharpFamilyK α * α * (1 - c) ^ (α - 1) * powerFamilyQ α t c) ≤
      powerFamilyPsiC α t c := by
  have hα1 := powerFamily_alpha_lt_one hp hαp
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (powerFamily_k_pos hp hαp).le
    (powerFamily_D_pos hp hαp).le) ht) (sub_nonneg.mpr hα1.le)) (powerFamilyQ_pos α t c).le
  unfold powerFamilyPsiC
  linarith

/-- `∂_c W ≥ α (κ - k) (1-c)^(α-1)`. -/
theorem powerFamilyWc_ge_rpow (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c ∈ Ico (0 : ℝ) 1) :
    α * (1 / (1 + α) - sharpFamilyK α) * (1 - c) ^ (α - 1) ≤ powerFamilyWc α t c := by
  have hα := powerFamily_alpha_pos hp hαp
  have hk := powerFamily_k_pos hp hαp
  have hlow := powerFamilyPsiC_ge hp hαp (c := c) ht
  have hQ1 := powerFamilyQ_le_one hp hαp ht hc.2.le
  have hR : 0 < (1 - c) ^ (α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hc.2) _
  have hm := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg (mul_nonneg hk.le hα.le) hR.le)
  unfold powerFamilyWc
  linarith

/-- `∂_c W ≥ α k > 0`. -/
theorem powerFamilyWc_ge (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c ∈ Ico (0 : ℝ) 1) : α * sharpFamilyK α ≤ powerFamilyWc α t c := by
  have h := powerFamilyWc_ge_rpow hp hαp ht hc
  rw [powerFamily_kappa_sub_k] at h
  have h1 : 1 ≤ (1 - c) ^ (α - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hc.2) (by linarith [hc.1])
      (by linarith [powerFamily_alpha_lt_one hp hαp])
  have hm := mul_le_mul_of_nonneg_left h1 (powerFamily_alpha_mul_k_pos hp hαp).le
  linarith

/-- `(1-c) ∂_c ψ - ψ ≥ -(1+α) k (1-c)^α Q`. -/
theorem powerFamily_flux_ge (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c < 1) :
    -((1 + α) * sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c) ≤
      (1 - c) * powerFamilyPsiC α t c -
        powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c := by
  have hr : 0 < 1 - c := sub_pos.mpr hc
  have hpow : (1 - c) * (1 - c) ^ (α - 1) = (1 - c) ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hm := mul_le_mul_of_nonneg_left (powerFamilyPsiC_ge hp hαp (c := c) ht) hr.le
  have heq : (1 - c) * -(sharpFamilyK α * α * (1 - c) ^ (α - 1) * powerFamilyQ α t c) -
      sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c =
        -((1 + α) * sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c) := by
    linear_combination (-(sharpFamilyK α * α * powerFamilyQ α t c)) * hpow
  rw [powerSharpBarrier_family_eq]
  linarith

/-- `∂ₜψ ∂_c W ≤ -D α k² (1-c)^α Q`. -/
theorem powerFamily_time_mul_le (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c ∈ Ico (0 : ℝ) 1) :
    powerFamilyPsiT α t c * powerFamilyWc α t c ≤
      -(sharpFamilyC α * α * sharpFamilyK α ^ 2 * (1 - c) ^ α * powerFamilyQ α t c) := by
  have hr : 0 < 1 - c := sub_pos.mpr hc.2
  have hW := powerFamilyWc_ge_rpow hp hαp ht hc
  rw [powerFamily_kappa_sub_k] at hW
  have hψt : powerFamilyPsiT α t c ≤ 0 := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg (powerFamily_D_pos hp hαp).le
      (powerFamily_k_pos hp hαp).le) hr.le) (powerFamilyQ_pos α t c).le
    unfold powerFamilyPsiT
    linarith
  have h1 := mul_le_mul_of_nonpos_left hW hψt
  have hpow : (1 - c) * (1 - c) ^ (α - 1) = (1 - c) ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
  have heq : powerFamilyPsiT α t c * (α * sharpFamilyK α * (1 - c) ^ (α - 1)) =
      -(sharpFamilyC α * α * sharpFamilyK α ^ 2 * (1 - c) ^ α * powerFamilyQ α t c) := by
    unfold powerFamilyPsiT
    linear_combination
      (-(sharpFamilyC α * α * sharpFamilyK α ^ 2 * powerFamilyQ α t c)) * hpow
  linarith

/-- `A - B (s + ψ - μ)/(s' + ψ_c) = (A ψ_c - B ψ)/(s' + ψ_c)` whenever `A s' = B (s - μ)`. -/
theorem subsolution_identity {A B s μ s' ψ ψc : ℝ} (hbal : A * s' = B * (s - μ))
    (hd : s' + ψc ≠ 0) :
    A - B * (s + ψ - μ) / (s' + ψc) = (A * ψc - B * ψ) / (s' + ψc) := by
  rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  linear_combination hbal

/-- **The subsolution inequality** `∂ₜW ≤ A - B (W - μ)/∂_c W` on `t ≥ 0`, `c ∈ [0,1)`. -/
theorem powerFamily_subsolution (hp : 1 < p) (hαp : α * p = 1) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c ∈ Ico (0 : ℝ) 1) :
    powerFamilyPsiT α t c ≤
      (1 - c) - 1 * (powerFamilyW α t c - powerCost α c) / powerFamilyWc α t c := by
  have hpos : 0 < 1 / (1 + α) * α * (1 - c) ^ (α - 1) + powerFamilyPsiC α t c :=
    (powerFamily_alpha_mul_k_pos hp hαp).trans_le (powerFamilyWc_ge hp hαp ht hc)
  have hbal := ((powerFamily_rest hp hαp).2.2 c hc).2
  have hid := subsolution_identity
    (ψ := powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c)
    (ψc := powerFamilyPsiC α t c) hbal hpos.ne'
  change powerFamilyPsiT α t c ≤ (1 - c) - 1 * (powerCostStationary α c +
      powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c - powerCost α c) /
        (1 / (1 + α) * α * (1 - c) ^ (α - 1) + powerFamilyPsiC α t c)
  rw [hid, le_div_iff₀ hpos]
  have h1 : powerFamilyPsiT α t c *
      (1 / (1 + α) * α * (1 - c) ^ (α - 1) + powerFamilyPsiC α t c) ≤
        -(sharpFamilyC α * α * sharpFamilyK α ^ 2 * (1 - c) ^ α * powerFamilyQ α t c) :=
    powerFamily_time_mul_le hp hαp ht hc
  have h2 := powerFamily_flux_ge hp hαp ht hc.2
  have h4 : sharpFamilyC α * α * sharpFamilyK α ^ 2 * (1 - c) ^ α * powerFamilyQ α t c =
      (1 + α) * sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c := by
    linear_combination (sharpFamilyK α * (1 - c) ^ α * powerFamilyQ α t c) *
      powerFamily_D_alpha_k hp hαp
  linarith

/-- **Step (d).** Continuity, partial derivatives, the slope floor `∂_c W ≥ α k > 0`, the
ordering `W ≥ s ≥ μ`, the boundary values `W 0 = b`, `W t 1 = 1`, and the subsolution
inequality `∂ₜW ≤ A - B (W - μ)/∂_c W`. -/
theorem powerFamily_barrier (hp : 1 < p) (hαp : α * p = 1) :
    ContinuousOn (fun q : ℝ × ℝ ↦ powerFamilyW α q.1 q.2) (Ici 0 ×ˢ Icc 0 1) ∧
    (∀ t ≥ (0 : ℝ), ∀ c ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ powerFamilyW α τ c) (powerFamilyPsiT α t c) t ∧
      HasDerivAt (fun x ↦ powerFamilyW α t x) (powerFamilyWc α t c) c) ∧
    0 < α * sharpFamilyK α ∧
    (∀ t ≥ (0 : ℝ), ∀ c ∈ Ico (0 : ℝ) 1, α * sharpFamilyK α ≤ powerFamilyWc α t c) ∧
    (∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1,
      powerCost α c ≤ powerCostStationary α c ∧ powerCostStationary α c ≤ powerFamilyW α t c) ∧
    (∀ c, powerFamilyW α 0 c = powerSharpInitial α (sharpFamilyK α) c) ∧
    (∀ t, powerFamilyW α t 1 = 1) ∧
    (∀ t ≥ (0 : ℝ), ∀ c ∈ Ico (0 : ℝ) 1,
      powerFamilyPsiT α t c ≤
        (1 - c) - 1 * (powerFamilyW α t c - powerCost α c) / powerFamilyWc α t c) := by
  have hα := powerFamily_alpha_pos hp hαp
  have hk := powerFamily_k_pos hp hαp
  refine ⟨(powerFamilyW_continuous hp hαp).continuousOn,
    fun t _ c hc ↦ ⟨powerFamilyW_hasDerivAt_time hc.2, powerFamilyW_hasDerivAt_cost hα hc.2⟩,
    powerFamily_alpha_mul_k_pos hp hαp, fun t ht c hc ↦ powerFamilyWc_ge hp hαp ht hc,
    fun t _ c hc ↦ ⟨?_, ?_⟩, fun c ↦ ?_, fun t ↦ ?_,
    fun t ht c hc ↦ powerFamily_subsolution hp hαp ht hc⟩
  · have hκ : 1 / (1 + α) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := Real.rpow_nonneg (sub_nonneg.mpr hc.2) α
    have hm := mul_le_mul_of_nonneg_right hκ hr
    unfold powerCost powerCostStationary
    linarith
  · have hψ : 0 ≤ powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c := by
      rw [powerSharpBarrier_family_eq]
      exact mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (sub_nonneg.mpr hc.2) α))
        (powerFamilyQ_pos α t c).le
    unfold powerFamilyW
    linarith
  · simp [powerFamilyW, powerSharpInitial, powerSharpBarrier]
  · simp [powerFamilyW, powerCostStationary, powerSharpBarrier, Real.zero_rpow hα.ne']

/-! ### Step (e): the lower-bound evaluation -/

/-- At `1 - c = (1+t)^(-1/(1-α))`: `ψ t c ≥ k e^{-D} (1+t)^(-1/(p-1))`. -/
theorem powerFamily_peak_at (hp : 1 < p) (hαp : α * p = 1) {t : ℝ} (ht : 0 ≤ t) :
    sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-1 / (p - 1)) ≤
      powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t
        (1 - (1 + t) ^ (-1 / (1 - α))) := by
  have hα1 := powerFamily_alpha_lt_one hp hαp
  have hk := powerFamily_k_pos hp hαp
  have hC := powerFamily_D_pos hp hαp
  have hx : 0 < 1 + t := by linarith
  have hq : 0 < 1 - α := sub_pos.mpr hα1
  have hcr : 1 - (1 - (1 + t) ^ (-1 / (1 - α))) = (1 + t) ^ (-1 / (1 - α)) := by ring
  have hrq : ((1 + t) ^ (-1 / (1 - α))) ^ (1 - α) = (1 + t)⁻¹ := by
    rw [← Real.rpow_mul hx.le, show (-1 / (1 - α)) * (1 - α) = (-1 : ℝ) by field_simp,
      Real.rpow_neg_one]
  have hra : ((1 + t) ^ (-1 / (1 - α))) ^ α = (1 + t) ^ (-1 / (p - 1)) := by
    rw [← Real.rpow_mul hx.le, ← powerFamily_exponent hp hαp]
    congr 1
    ring
  have htfrac : t * (1 + t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hx).mpr (by linarith)
  have he : Real.exp (-sharpFamilyC α) ≤
      Real.exp (-(sharpFamilyC α * t * ((1 + t) ^ (-1 / (1 - α))) ^ (1 - α))) := by
    apply Real.exp_le_exp.mpr
    rw [hrq]
    have hm := mul_le_mul_of_nonneg_left htfrac hC.le
    linarith
  unfold powerSharpBarrier
  rw [hcr, hra]
  calc
    sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-1 / (p - 1)) =
        sharpFamilyK α * (1 + t) ^ (-1 / (p - 1)) * Real.exp (-sharpFamilyC α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he
      (mul_nonneg hk.le (Real.rpow_pos_of_pos hx _).le)

/-- **Step (e).** For every `t ≥ 0` some `c ∈ [0,1)` has
`ψ t c ≥ k e^{-D} (1+t)^(-1/(p-1))`. -/
theorem powerFamily_peak (hp : 1 < p) (hαp : α * p = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c ∈ Ico (0 : ℝ) 1,
      sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-1 / (p - 1)) ≤
        powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c := by
  have hq : 0 < 1 - α := sub_pos.mpr (powerFamily_alpha_lt_one hp hαp)
  refine ⟨1 - (1 + t) ^ (-1 / (1 - α)), ⟨?_, ?_⟩, powerFamily_peak_at hp hαp ht⟩
  · have h : (1 + t) ^ (-1 / (1 - α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le)
    linarith
  · have h : 0 < (1 + t) ^ (-1 / (1 - α)) := Real.rpow_pos_of_pos (by linarith) _
    linarith

/-! ### Flow-level consequence: the sharp rate for a real exponent -/

/-- The game of Theorem 1(iii): `A = 1 − c`, `B = 1`, `μ = 1 − (1 − c)^α` with `α p = 1`. -/
noncomputable def familyGame (hp : 1 < p) (hαp : α * p = 1) : PricingGame where
  A := fun c ↦ 1 - c
  B := fun _ ↦ 1
  μ := powerCost α
  hAc := continuousOn_const.sub continuousOn_id
  hBc := continuousOn_const
  hμc := (powerFamily_anchor hp hαp).1
  hApos := fun _ hc ↦ by linarith [hc.2]
  hBpos := fun _ _ ↦ one_pos
  hμ := (powerFamily_anchor hp hαp).2.1

theorem familyGame_A_one (hp : 1 < p) (hαp : α * p = 1) : (familyGame hp hαp).A 1 = 0 :=
  sub_self 1

theorem familyGame_R (hp : 1 < p) (hαp : α * p = 1) : (familyGame hp hαp).R = 1 := by
  have hα := powerFamily_alpha_pos hp hαp
  change powerCost α 1 - powerCost α 0 = 1
  simp [powerCost, Real.zero_rpow hα.ne']

theorem familyGame_growth (hp : 1 < p) (hαp : α * p = 1) :
    ∀ c ∈ Ico (0 : ℝ) 1, 1 * (familyGame hp hαp).w c ^ p ≤ (familyGame hp hαp).A c := by
  intro c hc
  have h := (powerFamily_anchor hp hαp).2.2.2 c (Ico_subset_Icc_self hc)
  have h1 := (powerFamily_anchor hp hαp).2.2.1
  change 1 * (powerCost α 1 - powerCost α c) ^ p ≤ 1 - c
  rw [h1, one_mul, ← h]

/-- The explicit stationary profile of the power family. -/
theorem familyGame_rest (hp : 1 < p) (hαp : α * p = 1) :
    EqOn (familyGame hp hαp).rest (powerCostStationary α) (Icc 0 1) := by
  let G := familyGame hp hαp
  have hα := powerFamily_alpha_pos hp hαp
  apply TransportDamping.IsTerminalStationaryProfile.unique G.hApos (fun c hc ↦ (G.hBpos c hc).le)
    G.rest_is_stationary
  refine ⟨(powerCostStationary_continuous hα).continuousOn, ?_, ?_⟩
  · simp [G, familyGame, powerCostStationary, powerCost, Real.zero_rpow hα.ne']
  · intro c hc
    have hh := powerCostStationary_hasDerivAt hα hc.2
    refine hh.congr_deriv ?_
    change powerCostSlope α c = 1 / (1 - c) * (powerCostStationary α c - powerCost α c)
    rw [← powerCost_balance hα hc.2]
    field_simp [sub_ne_zero.mpr hc.2.ne']

theorem familyGame_datum_feasible (hp : 1 < p) (hαp : α * p = 1) :
    (familyGame hp hαp).Feasible (powerSharpInitial α (sharpFamilyK α)) := by
  obtain ⟨-, hc, hm, hb⟩ := powerFamily_initial hp hαp
  refine ⟨hc, hm.monotoneOn, fun c hcI ↦ ⟨(hb c hcI).1, ?_⟩⟩
  change _ ≤ powerCost α 1
  rw [(powerFamily_anchor hp hαp).2.2.1]
  exact (hb c hcI).2

end OptimizationDynamics.Game.MobiusPricing
