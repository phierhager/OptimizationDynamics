/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.TransportDamping.Singular
public import OptimizationDynamics.Foundations.Analysis.Calculus.CoordinatePartials
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import OptimizationDynamics.Meta.Provenance

/-!
# Classical solution breakdown in the uniform duopoly

Three affine barriers yield a positive-time interior obstruction to
continued classical regularity for a smooth feasible initial profile.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology Real

open PDE.Viscosity TransportDamping Metric
open scoped NNReal ContDiff

section Datum

/-- **The steep datum** `b(c) = (1 + c)/2 + (√40001 − √(1 + 160000 (c − 1 / 2)²))/1600`:
a smoothed kink at `c = 1 / 2` on top of the equilibrium `(1 + c)/2`. -/
noncomputable def uniformDuopolySmoothDatum (c : ℝ) : ℝ :=
  (1 + c) / 2 + (Real.sqrt 40001 - Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2)) / 1600

/-- The datum is analytic (`C^ω`, in particular `C^∞`). -/
theorem uniformDuopolySmoothDatum_contDiff : ContDiff ℝ ⊤ uniformDuopolySmoothDatum := by
  have h : ContDiff ℝ ⊤ (fun c : ℝ ↦ Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2)) :=
    ContDiff.sqrt (by fun_prop) (fun c ↦ by positivity)
  unfold uniformDuopolySmoothDatum
  exact ((contDiff_const.add contDiff_id).div_const 2).add ((contDiff_const.sub h).div_const 1600)

/-- The datum meets the boundary condition: `b(1) = 1`. -/
theorem uniformDuopolySmoothDatum_one : uniformDuopolySmoothDatum 1 = 1 := by
  unfold uniformDuopolySmoothDatum
  norm_num

/-- The derivative of the datum: `b′(c) = 1 / 2 − 100 (c − 1 / 2)/√(1 + 160000 (c − 1 / 2)²)`. -/
theorem uniformDuopolySmoothDatum_hasDerivAt (c : ℝ) :
    HasDerivAt uniformDuopolySmoothDatum
      (1 / 2 - 100 * (c - 1 / 2) / Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2)) c := by
  have hpos : 0 < 1 + 160000 * (c - 1 / 2) ^ 2 := by positivity
  have hS : 0 < Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 160000 * (x - 1 / 2) ^ 2)
      (160000 * (2 * (c - 1 / 2))) c := by
    have := (((hasDerivAt_id' c).sub_const (1 / 2)).fun_pow 2).const_mul 160000 |>.const_add 1
    refine this.congr_deriv ?_
    ring
  have h2 := h1.sqrt hpos.ne'
  have h3 := (((hasDerivAt_id' c).const_add 1).div_const 2).fun_add
    ((h2.const_sub (Real.sqrt 40001)).div_const 1600)
  unfold uniformDuopolySmoothDatum
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- The derivative of the datum as a function. -/
theorem deriv_uniformDuopolySmoothDatum :
    deriv uniformDuopolySmoothDatum
      = fun c ↦ 1 / 2 - 100 * (c - 1 / 2) / Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) :=
  funext fun c ↦ (uniformDuopolySmoothDatum_hasDerivAt c).deriv

/-- The slope of the datum lies strictly inside `(1/4, 3/4)`, everywhere. -/
theorem uniformDuopolySmoothDatum_deriv_bounds (c : ℝ) :
    1/4 < deriv uniformDuopolySmoothDatum c ∧ deriv uniformDuopolySmoothDatum c < 3/4 := by
  rw [deriv_uniformDuopolySmoothDatum]
  have hpos : 0 < 1 + 160000 * (c - 1 / 2) ^ 2 := by positivity
  have hS : 0 < Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := Real.sqrt_pos.mpr hpos
  have hlt : |400 * (c - 1 / 2)| < Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    nlinarith
  have hab := abs_lt.mp hlt
  constructor
  · have : 100 * (c - 1 / 2) / Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) < 1/4 := by
      rw [div_lt_iff₀ hS]; linarith
    linarith
  · have : -(1/4) < 100 * (c - 1 / 2) / Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := by
      rw [lt_div_iff₀ hS]; linarith
    linarith

/-- The kink of the datum: `b″(1 / 2) = −100`. -/
theorem uniformDuopolySmoothDatum_deriv_deriv_half : deriv (deriv uniformDuopolySmoothDatum)
  (1 / 2) = -100 := by
  rw [deriv_uniformDuopolySmoothDatum]
  have hpos : 0 < 1 + 160000 * ((1:ℝ)/2 - 1 / 2) ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 160000 * (x - 1 / 2) ^ 2)
      (160000 * (2 * ((1:ℝ)/2 - 1 / 2))) (1 / 2) := by
    have := (((hasDerivAt_id' (1 / 2:ℝ)).sub_const (1 / 2)).fun_pow 2).const_mul 160000
      |>.const_add 1
    refine this.congr_deriv ?_
    ring
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_const (1 / 2:ℝ) (1 / 2:ℝ)).fun_sub
    ((((hasDerivAt_id' (1 / 2:ℝ)).sub_const (1 / 2)).const_mul 100).fun_div h2
      (Real.sqrt_pos.mpr hpos).ne')
  rw [h3.deriv]
  norm_num

/-- The datum lies between cost and the choke price: `c ≤ b(c) ≤ 1` on `[0,1]`. -/
theorem uniformDuopolySmoothDatum_mem (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    c ≤ uniformDuopolySmoothDatum c ∧ uniformDuopolySmoothDatum c ≤ 1 := by
  constructor
  · unfold uniformDuopolySmoothDatum
    have hle : Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) ≤ Real.sqrt 40001 := by
      apply Real.sqrt_le_sqrt
      nlinarith [hc.1, hc.2]
    have : 0 ≤ (Real.sqrt 40001 - Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2)) / 1600 := by
      apply div_nonneg <;> linarith
    linarith [hc.2]
  · have hmono : Monotone uniformDuopolySmoothDatum :=
      monotone_of_deriv_nonneg (uniformDuopolySmoothDatum_contDiff.differentiable (by simp))
        (fun x ↦ by linarith [(uniformDuopolySmoothDatum_deriv_bounds x).1])
    calc uniformDuopolySmoothDatum c ≤ uniformDuopolySmoothDatum 1 := hmono hc.2
      _ = 1 := uniformDuopolySmoothDatum_one

/-- **The steep datum satisfies every hypothesis of `paper_blowup`**: it is analytic,
`b(1) = 1`, `1/4 ≤ b′ ≤ 3/4` on `[0,1]`, `b″(1 / 2) = −100`, and `c ≤ b(c) ≤ 1` on `[0,1]`. -/
theorem uniformDuopolySmoothDatum_spec :
    ContDiff ℝ ⊤ uniformDuopolySmoothDatum ∧ uniformDuopolySmoothDatum 1 = 1 ∧
      (∀ c ∈ Icc (0 : ℝ) 1, 1/4 ≤ deriv uniformDuopolySmoothDatum c ∧ deriv
        uniformDuopolySmoothDatum c ≤ 3/4) ∧
      deriv (deriv uniformDuopolySmoothDatum) (1 / 2) = -100 ∧
      ∀ c ∈ Icc (0 : ℝ) 1, c ≤ uniformDuopolySmoothDatum c ∧ uniformDuopolySmoothDatum c ≤ 1 :=
  ⟨uniformDuopolySmoothDatum_contDiff, uniformDuopolySmoothDatum_one,
    fun c _ ↦ ⟨(uniformDuopolySmoothDatum_deriv_bounds c).1.le,
      (uniformDuopolySmoothDatum_deriv_bounds c).2.le⟩,
    uniformDuopolySmoothDatum_deriv_deriv_half, uniformDuopolySmoothDatum_mem⟩

end Datum
open scoped ContDiff

namespace C1Blowup

/-- Amplitude of the smooth perturbation at the central type. -/
noncomputable def amplitude : ℝ := (Real.sqrt 40001 - 1) / 1600

/-- The upper comparison barrier near the central type. -/
noncomputable def middle (t c : ℝ) : ℝ :=
  (1 + c) / 2 + amplitude * Real.exp (-2 * t)

/-- The upper comparison barrier used on the left comparison domain. -/
noncomputable def left (t c : ℝ) : ℝ :=
  (3/4 - 2/3 * t) * c + 8001/16000 + 103/300 * t

/-- The upper comparison barrier used on the right comparison domain. -/
noncomputable def right (t c : ℝ) : ℝ :=
  (1/4 + 2 * t) * c + 12001/16000 - 11/6 * t

lemma sqrt_bounds : (200 : ℝ) ≤ Real.sqrt 40001 ∧ Real.sqrt 40001 ≤ 2001/10 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

lemma amplitude_bounds : (199/1600 : ℝ) ≤ amplitude ∧ amplitude ≤ 1/8 := by
  unfold amplitude
  constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]

lemma middle_time (t c : ℝ) :
    HasDerivAt (fun s ↦ middle s c) (-2 * amplitude * Real.exp (-2 * t)) t := by
  unfold middle
  have h := ((((hasDerivAt_id' t).const_mul (-2)).exp).const_mul amplitude).const_add
    ((1 + c) / 2)
  exact h.congr_deriv (by ring)

lemma middle_cost (t c : ℝ) : HasDerivAt (middle t) (1 / 2) c := by
  unfold middle
  simpa using (((hasDerivAt_id c).const_add 1).div_const 2).add_const
    (amplitude * Real.exp (-2 * t))

lemma left_time (t c : ℝ) :
    HasDerivAt (fun s ↦ left s c) (-2/3 * c + 103/300) t := by
  unfold left
  have h := (((((hasDerivAt_id' t).const_mul (2/3)).const_sub (3/4)).mul_const c).add_const
    (8001/16000)).add ((hasDerivAt_id' t).const_mul (103/300))
  exact h.congr_deriv (by ring)

lemma left_cost (t c : ℝ) : HasDerivAt (left t) (3/4 - 2/3 * t) c := by
  unfold left
  have h := (((hasDerivAt_id' c).const_mul (3/4 - 2/3 * t)).add_const (8001/16000)).add_const
    (103/300 * t)
  exact h.congr_deriv (by ring)

lemma right_time (t c : ℝ) :
    HasDerivAt (fun s ↦ right s c) (2 * c - 11/6) t := by
  unfold right
  have h := (((((hasDerivAt_id' t).const_mul 2).const_add (1/4)).mul_const c).add_const
    (12001/16000)).sub ((hasDerivAt_id' t).const_mul (11/6))
  exact h.congr_deriv (by ring)

lemma right_cost (t c : ℝ) : HasDerivAt (right t) (1/4 + 2 * t) c := by
  unfold right
  have h := (((hasDerivAt_id' c).const_mul (1/4 + 2 * t)).add_const (12001/16000)).sub_const
    (11/6 * t)
  exact h.congr_deriv (by ring)

lemma datum_upper (c : ℝ) :
    uniformDuopolySmoothDatum c ≤ left 0 c ∧ uniformDuopolySmoothDatum c ≤ right 0 c ∧
      uniformDuopolySmoothDatum c ≤ middle 0 c := by
  have hs := Real.sqrt_nonneg (1 + 160000 * (c - 1 / 2) ^ 2)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 160000 * (c - 1 / 2) ^ 2 by positivity)
  have hpos : 400 * (c - 1 / 2) ≤ Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) - 400 * (c - 1 / 2))]
  have hneg : -(400 * (c - 1 / 2)) ≤ Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) + 400 * (c - 1 / 2))]
  have hone : (1 : ℝ) ≤ Real.sqrt (1 + 160000 * (c - 1 / 2) ^ 2) := by
    nlinarith [sq_nonneg (c - 1 / 2)]
  unfold uniformDuopolySmoothDatum left right middle amplitude
  simp only [mul_zero, sub_zero, add_zero, Real.exp_zero, mul_one]
  exact ⟨by linarith [sqrt_bounds.2], by linarith [sqrt_bounds.2], by linarith⟩

lemma datum_contact : uniformDuopolySmoothDatum (1 / 2) = middle 0 (1 / 2) := by
  norm_num [uniformDuopolySmoothDatum, middle, amplitude]

lemma middle_lower {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 200)) :
    (1 + c) / 2 + 19701/160000 ≤ middle t c := by
  have he : (99/100 : ℝ) ≤ Real.exp (-2 * t) := by
    linarith [Real.add_one_le_exp (-2 * t), ht.2]
  have hmul := mul_le_mul amplitude_bounds.1 he (by norm_num : (0 : ℝ) ≤ 99/100)
    (by linarith [amplitude_bounds.1] : 0 ≤ amplitude)
  unfold middle
  norm_num at hmul ⊢
  linarith

lemma barriers_above_cost {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 200))
    (hc : c ∈ Icc (0 : ℝ) 1) : c ≤ left t c ∧ c ≤ right t c ∧ c ≤ middle t c := by
  have htc : 0 ≤ t * c := mul_nonneg ht.1 hc.1
  have htc' : t * c ≤ t := mul_le_of_le_one_right ht.1 hc.2
  have hm := middle_lower (c := c) ht
  dsimp [left, right]
  constructor
  · nlinarith [ht.1, ht.2, hc.2]
  constructor
  · nlinarith [ht.1, ht.2, hc.2]
  · linarith [hc.2]

lemma left_super {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 200))
    (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ (-2/3 * c + 103/300) + singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c
      (left t c) (3/4 - 2/3 * t) := by
  have hp : 0 < (3/4 : ℝ) - 2/3 * t := by linarith [ht.2]
  have h : (1 - c-(-2/3*c+103/300)) * (3/4-2/3*t) ≤ left t c - c := by
    dsimp [left]
    nlinarith [mul_nonneg ht.1 hc.1, mul_le_of_le_one_right ht.1 hc.2, ht.1, ht.2]
  have := (le_div_iff₀ hp).mpr h
  dsimp [singularH]
  simp only [one_mul]
  linarith

lemma right_super {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 200))
    (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ (2 * c - 11/6) + singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c
      (right t c) (1/4 + 2 * t) := by
  have hp : 0 < (1/4 : ℝ) + 2 * t := by linarith [ht.1]
  have h : (1 - c-(2*c-11/6)) * (1/4+2*t) ≤ right t c - c := by
    dsimp [right]
    nlinarith [mul_nonneg ht.1 hc.1, ht.1, ht.2]
  have := (le_div_iff₀ hp).mpr h
  dsimp [singularH]
  simp only [one_mul]
  linarith

lemma middle_super (t c : ℝ) :
    0 ≤ (-2 * amplitude * Real.exp (-2*t)) +
      singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c (middle t c) (1 / 2) := by
  dsimp [singularH, middle]
  ring_nf
  exact le_rfl

lemma terminal_gap (c : ℝ) :
    (36/73 : ℝ) * left (1 / 200) c + (37/73 : ℝ) * right (1 / 200) c + 3/20000 <
      middle (1 / 200) c := by
  have h := middle_lower (c := c) (t := (1 / 200 : ℝ)) ⟨by norm_num, le_rfl⟩
  dsimp [left, right] at *
  linarith

lemma upper_barriers {β : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) ((strip (1 / 200) 0 1)))
    (hsub : IsSingularSub (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1,
      β t c ≤ left t c ∧ β t c ≤ right t c ∧ β t c ≤ middle t c := by
  have compare (W Wt Wc : ℝ → ℝ → ℝ)
      (hW : Continuous (Function.uncurry W))
      (hWt : ∀ t c, HasDerivAt (fun s ↦ W s c) (Wt t c) t)
      (hWc : ∀ t c, HasDerivAt (W t) (Wc t c) c)
      (hcost : ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1, c ≤ W t c)
      (hPDE : ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1,
        0 ≤ Wt t c + singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c (W t c) (Wc t c))
      (hdata : ∀ c ∈ Icc (0 : ℝ) 1, uniformDuopolySmoothDatum c ≤ W 0 c) :
      ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1, β t c ≤ W t c := by
    apply singular_comparison (by fun_prop) continuousOn_const continuousOn_id
      (fun _ _ ↦ by norm_num) hcont hW.continuousOn hcost hsub
    · apply isSingularSuper_of_classical (fun _ _ ↦ by norm_num)
        (fun t _ c _ ↦ hWt t c) (fun t _ c _ ↦ hWc t c)
        (fun t ht c hc ↦ hcost t ⟨ht.1.le, ht.2⟩ c ⟨hc.1, hc.2.le⟩)
      exact fun t ht c hc ↦ hPDE t ⟨ht.1.le, ht.2⟩ c ⟨hc.1, hc.2.le⟩
    · intro c hc
      rw [hinit c hc]
      exact hdata c hc
    · intro t ht
      rw [htop t ht]
      exact hcost t ht 1 ⟨zero_le_one, le_rfl⟩
  have hL := compare left (fun _ c ↦ -2/3*c + 103/300) (fun t _ ↦ 3/4-2/3*t)
    (by unfold left Function.uncurry; fun_prop) left_time left_cost
    (fun t ht c hc ↦ (barriers_above_cost ht hc).1) (fun _ ht _ hc ↦ left_super ht hc)
    (fun c _ ↦ (datum_upper c).1)
  have hR := compare right (fun _ c ↦ 2*c - 11/6) (fun t _ ↦ 1/4+2*t)
    (by unfold right Function.uncurry; fun_prop) right_time right_cost
    (fun t ht c hc ↦ (barriers_above_cost ht hc).2.1) (fun _ ht _ hc ↦ right_super ht hc)
    (fun c _ ↦ (datum_upper c).2.1)
  have hM := compare middle (fun t _ ↦ -2*amplitude*Real.exp (-2*t)) (fun _ _ ↦ 1 / 2)
    (by unfold middle Function.uncurry; fun_prop) middle_time middle_cost
    (fun t ht c hc ↦ (barriers_above_cost ht hc).2.2) (fun t _ c _ ↦ middle_super t c)
    (fun c _ ↦ (datum_upper c).2.2)
  exact fun t ht c hc ↦ ⟨hL t ht c hc, hR t ht c hc, hM t ht c hc⟩

/-- The elementary obstruction: an interior affine support cannot disappear
while the solution remains differentiable and satisfies the supersolution
inequality at slope `1 / 2`. No second derivatives or slope bounds are used. -/
lemma contact_obstruction {β βt βc : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) ((strip (1 / 200) 0 1)))
    (hdt : ∀ t ∈ Ioo (0 : ℝ) (1 / 200), ∀ c ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ β s c) (βt t c) t)
    (hdc : ∀ t ∈ Ioo (0 : ℝ) (1 / 200), ∀ c ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (β t) (βc t c) c)
    (hpde : ∀ t ∈ Ioo (0 : ℝ) (1 / 200), ∀ c ∈ Ioo (0 : ℝ) 1,
      βc t c = 1 / 2 → 1 + c - 2 * β t c ≤ βt t c)
    (hcontact : β 0 (1 / 2) = middle 0 (1 / 2))
    (hupper : ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1,
      β t c ≤ left t c ∧ β t c ≤ right t c ∧ β t c ≤ middle t c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1) : False := by
  let f : ℝ → ℝ → ℝ := fun t c ↦ β t c - middle t c + t/100
  have hf : ContinuousOn (Function.uncurry f) ((strip (1 / 200) 0 1)) :=
    (hcont.sub (by dsimp [middle]; fun_prop)).add (by fun_prop)
  have hslice : ContinuousOn (fun t ↦ f t (1 / 2)) (Icc (0 : ℝ) (1 / 200)) :=
    hf.comp (f := fun t : ℝ ↦ (t, (1 / 2 : ℝ))) (by fun_prop)
      (fun t ht ↦ ⟨ht, by norm_num⟩)
  have hzero : f 0 (1 / 2) = 0 := by dsimp [f]; rw [hcontact]; ring
  have hlim : Tendsto (fun t ↦ f t (1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hslice 0 (by norm_num)).tendsto
    rw [hzero, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 1 / 200)] at h
    exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), -(1/40000 : ℝ) < f t (1 / 2) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨τ, hnearτ, hτ⟩ :=
    (hnear.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 200))).exists
  have hτT : τ ≤ (1 / 200 : ℝ) := hτ.2.le
  have hsubset : Icc τ (1 / 200) ×ˢ Icc (0 : ℝ) 1 ⊆ (strip (1 / 200) 0 1) :=
    fun q hq ↦ ⟨⟨hτ.1.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
  obtain ⟨⟨tm, cm⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(τ, 1 / 2), ⟨⟨le_rfl, hτT⟩, by norm_num⟩⟩ (hf.mono hsubset)
  have htm : tm ∈ Icc (0 : ℝ) (1 / 200) := (hsubset hmem).1
  have hcm : cm ∈ Icc (0 : ℝ) 1 := hmem.2
  have hmax' : ∀ t ∈ Icc τ (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1,
      f t c ≤ f tm cm := fun t ht c hc ↦
        hmax (show (t, c) ∈ Icc τ (1 / 200) ×ˢ Icc (0 : ℝ) 1 from ⟨ht, hc⟩)
  have hnonneg : -(1/40000 : ℝ) < f tm cm :=
    hnearτ.trans_le (hmax' τ ⟨le_rfl, hτT⟩ (1 / 2) (by norm_num))
  have hleft : cm ≠ 0 := by
    intro heq
    subst cm
    have h := (hupper tm htm 0 (by norm_num)).1
    have hm := middle_lower (c := 0) htm
    dsimp [f, left] at hnonneg h
    linarith [htm.2]
  have hright : cm ≠ 1 := by
    intro heq
    subst cm
    have hm := middle_lower (c := 1) htm
    dsimp [f] at hnonneg
    rw [htop tm htm] at hnonneg
    linarith [htm.2]
  have hlast : tm ≠ 1 / 200 := by
    intro heq
    subst tm
    have h := hupper (1 / 200) (by norm_num) cm hcm
    have hL := mul_le_mul_of_nonneg_left h.1 (by norm_num : (0 : ℝ) ≤ 36/73)
    have hR := mul_le_mul_of_nonneg_left h.2.1 (by norm_num : (0 : ℝ) ≤ 37/73)
    have hg := terminal_gap cm
    dsimp [f] at hnonneg
    linarith
  have hci : cm ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hcm.1 (Ne.symm hleft),
    lt_of_le_of_ne hcm.2 hright⟩
  have hti : tm ∈ Ioo (0 : ℝ) (1 / 200) :=
    ⟨hτ.1.trans_le hmem.1.1, lt_of_le_of_ne htm.2 hlast⟩
  have hcder : HasDerivAt (f tm) (βc tm cm - 1 / 2) cm :=
    ((hdc tm hti cm hci).sub (middle_cost tm cm)).add_const (tm/100)
  have hcpos := deriv_nonneg_of_isMaxOn_Icc_right hci.1
    (isMaxOn_iff.mpr (fun c hc ↦ hmax' tm hmem.1 c ⟨hc.1, hc.2.trans hcm.2⟩)) hcder
  have hcneg := deriv_nonpos_of_isMaxOn_Icc_left hci.2
    (isMaxOn_iff.mpr (fun c hc ↦ hmax' tm hmem.1 c ⟨hcm.1.trans hc.1, hc.2⟩)) hcder
  have hslope : βc tm cm = 1 / 2 := by linarith
  have htder : HasDerivAt (fun t ↦ f t cm)
      (βt tm cm + 2*amplitude*Real.exp (-2*tm) + 1/100) tm := by
    have h := ((hdt tm hti cm hci).sub (middle_time tm cm)).add
      ((hasDerivAt_id' tm).div_const 100)
    exact h.congr_deriv (by ring)
  have htneg := deriv_nonpos_of_isMaxOn_Icc_left (lt_of_le_of_ne htm.2 hlast)
    (isMaxOn_iff.mpr (fun t ht ↦ hmax' t ⟨hmem.1.1.trans ht.1, ht.2⟩ cm hcm)) htder
  have hineq := hpde tm hti cm hci hslope
  have hM := (hupper tm htm cm hcm).2.2
  dsimp [middle] at hM
  linarith

end C1Blowup

/-- Local C¹ regularity is enough to recover the supersolution inequality.
A smooth cutoff turns the local germ into an admissible global lower test. -/
theorem c1At_singularSuper_pointwise {β : ℝ → ℝ → ℝ} {T t c : ℝ}
    (hβ : ContDiffAt ℝ 1 (Function.uncurry β) (t, c))
    (hnonneg : ∀ q ∈ (strip T 0 1), 0 ≤ β q.1 q.2)
    (hsol : IsSingularSuper (fun c ↦ 1 - c) (fun _ ↦ 1) id T 0 1 β)
    (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Ico (0 : ℝ) 1)
    (hpos : 0 < partialSnd (Function.uncurry β) (t, c)) :
    0 ≤ partialFst (Function.uncurry β) (t, c) +
      singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c (β t c)
        (partialSnd (Function.uncurry β) (t, c)) := by
  let F := Function.uncurry β
  obtain ⟨V, hV, hreg⟩ := hβ.contDiffOn le_rfl (by norm_num)
  obtain ⟨U, hUV, hU, hxU⟩ := _root_.mem_nhds_iff.mp hV
  obtain ⟨χ, hsupport, _, hχ, hrange, hχone⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (hU.mem_nhds hxU)
  let φ : ℝ × ℝ → ℝ := fun q ↦ χ q * F q
  have hφ : ContDiff ℝ 1 φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ U
    · exact hχ.contDiffAt.mul (((hreg.mono hUV) q hq).contDiffAt (hU.mem_nhds hq))
    · have hn : q ∉ tsupport χ := fun h ↦ hq (hsupport h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with y hy
      simp only [φ, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hχmax : IsLocalMax χ (t, c) := by
    apply Filter.Eventually.of_forall
    intro q
    rw [hχone]
    exact (hrange (mem_range_self q)).2
  have hφD : fderiv ℝ φ (t, c) = fderiv ℝ F (t, c) := by
    dsimp [φ]
    rw [fderiv_fun_mul (hχ.differentiable (by norm_num) (t, c)) hβ.differentiableAt_one]
    simp only [F, hχone, hχmax.fderiv_eq_zero, one_smul, smul_zero, add_zero]
  have hφt := fun s x ↦ hasDerivAt_partialFst (hφ.differentiable (by norm_num) (s,x))
  have hφc := fun s x ↦ hasDerivAt_partialSnd (hφ.differentiable (by norm_num) (s,x))
  have hpt : partialFst φ (t, c) = partialFst F (t, c) := by
    unfold partialFst
    rw [hφD]
  have hpc : partialSnd φ (t, c) = partialSnd F (t, c) := by
    unfold partialSnd
    rw [hφD]
  have hmin : IsMinOn (fun q : ℝ × ℝ ↦ β q.1 q.2 - φ q) ((strip T 0 1)) (t, c) := by
    intro q hq
    change β t c - χ (t, c) * β t c ≤ β q.1 q.2 - χ q * β q.1 q.2
    rw [hχone, one_mul, sub_self]
    have h := mul_le_of_le_one_left (hnonneg q hq) (hrange (mem_range_self q)).2
    linarith
  have h := hsol (Function.curry φ) (fun s x ↦ partialFst φ (s,x))
    (fun s x ↦ partialSnd φ (s,x)) t c ht hc hφt hφc
    (contDiff_partialFst hφ (m := 0) (by norm_num)).continuous
    (contDiff_partialSnd hφ (m := 0) (by norm_num)).continuous hmin
    (by rw [hpc]; exact hpos)
  rwa [hpt, hpc] at h

/-- A C¹ singular supersolution satisfies the pointwise supersolution inequality
at positive slopes. The solution itself is an admissible test function. -/
theorem c1_singularSuper_pointwise {β : ℝ → ℝ → ℝ}
    (hβ : ContDiff ℝ 1 (Function.uncurry β))
    (hsol : IsSingularSuper (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    {t c : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 200)) (hc : c ∈ Ico (0 : ℝ) 1)
    (hpos : 0 < partialSnd (Function.uncurry β) (t, c)) :
    0 ≤ partialFst (Function.uncurry β) (t, c) +
      singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c (β t c)
        (partialSnd (Function.uncurry β) (t, c)) := by
  let F := Function.uncurry β
  have hd := hβ.differentiable (by norm_num)
  have htime := (contDiff_partialFst hβ (m := 0) (by norm_num)).continuous
  have hcost := (contDiff_partialSnd hβ (m := 0) (by norm_num)).continuous
  exact hsol β (fun s x ↦ partialFst F (s,x)) (fun s x ↦ partialSnd F (s,x))
    t c ht hc (fun s x ↦ hasDerivAt_partialFst (hd (s,x)))
    (fun s x ↦ hasDerivAt_partialSnd (hd (s,x))) htime hcost
    (isMinOn_iff.mpr (fun q _ ↦ by simp)) hpos

/-- **Actual C¹ breakdown for the paper's smooth datum.** Any continuous singular
viscosity solution from `uniformDuopolySmoothDatum`, with the top boundary fixed at one,
fails to be C¹ by time `1 / 200`. This conclusion has no positive-slope hypothesis. -/
theorem paper_blowup_not_c1 {β : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) ((strip (1 / 200) 0 1)))
    (hsol : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1) :
    ¬ ContDiff ℝ 1 (Function.uncurry β) := by
  intro hβ
  have hd := hβ.differentiable (by norm_num)
  apply C1Blowup.contact_obstruction (βt := fun t c ↦ partialFst (Function.uncurry β) (t, c))
    (βc := fun t c ↦ partialSnd (Function.uncurry β) (t, c)) hcont
    (fun t _ c _ ↦ hasDerivAt_partialFst (hd (t, c)))
    (fun t _ c _ ↦ hasDerivAt_partialSnd (hd (t, c)))
  · intro t ht c hc heq
    have h := c1_singularSuper_pointwise hβ hsol.2 ⟨ht.1, ht.2.le⟩ ⟨hc.1.le, hc.2⟩
      (by rw [heq]; norm_num)
    rw [heq] at h
    dsimp [singularH] at h
    linarith
  · rw [hinit (1 / 2) (by norm_num)]
    exact C1Blowup.datum_contact
  · exact C1Blowup.upper_barriers hcont hsol.1 hinit htop
  · exact htop

/-- **C¹ fails at a positive time and an interior cost**, rather than only at
an initial or spatial boundary. No slope or higher-regularity assumptions are
made on the continuous viscosity solution. -/
theorem paper_blowup_c1_singularity {β : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) ((strip (1 / 200) 0 1)))
    (hsol : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1)
    (hanchor : ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1, c ≤ β t c) :
    ∃ t ∈ Ioo (0 : ℝ) (1 / 200), ∃ c ∈ Ioo (0 : ℝ) 1,
      ¬ ContDiffAt ℝ 1 (Function.uncurry β) (t, c) := by
  by_contra h
  push Not at h
  apply C1Blowup.contact_obstruction
    (βt := fun t c ↦ partialFst (Function.uncurry β) (t, c))
    (βc := fun t c ↦ partialSnd (Function.uncurry β) (t, c)) hcont
    (fun t ht c hc ↦ hasDerivAt_partialFst (h t ht c hc).differentiableAt_one)
    (fun t ht c hc ↦ hasDerivAt_partialSnd (h t ht c hc).differentiableAt_one)
  · intro t ht c hc heq
    have hp := c1At_singularSuper_pointwise (h t ht c hc)
      (fun q hq ↦ hq.2.1.trans (hanchor q.1 hq.1 q.2 hq.2)) hsol.2
      ⟨ht.1, ht.2.le⟩ ⟨hc.1.le, hc.2⟩ (by rw [heq]; norm_num)
    rw [heq] at hp
    dsimp [singularH] at hp
    linarith
  · rw [hinit (1 / 2) (by norm_num)]
    exact C1Blowup.datum_contact
  · exact C1Blowup.upper_barriers hcont hsol.1 hinit htop
  · exact htop

/-- In mathlib's native `ContDiffOn` formulation the solution is not C¹ on the
open interior strip, so the conclusion is independent of any extension. -/
theorem paper_blowup_not_c1On {β : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) ((strip (1 / 200) 0 1)))
    (hsol : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1)
    (hanchor : ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ c ∈ Icc (0 : ℝ) 1, c ≤ β t c) :
    ¬ ContDiffOn ℝ 1 (Function.uncurry β)
      (Ioo (0 : ℝ) (1 / 200) ×ˢ Ioo (0 : ℝ) 1) := by
  intro hβ
  obtain ⟨t, ht, c, hc, hbad⟩ := paper_blowup_c1_singularity hcont hsol hinit htop hanchor
  exact hbad ((hβ (t, c) ⟨ht,hc⟩).contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht,hc⟩))

/-- The obstruction concerns the solution on the closed box itself, independent
of how its values outside the box have been defined: there is no C¹ extension. -/
theorem paper_blowup_no_c1_extension {β : ℝ → ℝ → ℝ}
    (hsol : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1 / 200), β t 1 = 1) :
    ¬ ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧
      EqOn F (Function.uncurry β) ((strip (1 / 200) 0 1)) := by
  rintro ⟨F, hF, heq⟩
  let γ := Function.curry F
  have hγ : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 γ := by
    constructor
    · intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
      have hp : (t, c) ∈ (strip (1 / 200) 0 1) := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
      have hm : IsMaxOn (fun q : ℝ × ℝ ↦ β q.1 q.2 - φ q.1 q.2)
          ((strip (1 / 200) 0 1)) (t, c) := by
        intro q hq
        have h := hmax hq
        change F q - φ q.1 q.2 ≤ F (t, c) - φ t c at h
        rw [heq hq, heq hp] at h
        exact h
      change (c < F (t, c) → 0 < φc t c ∧ φt t c +
        singularH (fun c ↦ 1 - c) (fun _ ↦ 1) id c (F (t, c)) (φc t c) ≤ 0) ∧
        (F (t, c) ≤ c → φt t c ≤ 1 - c)
      rw [heq hp]
      exact hsol.1 φ φt φc t c ht hc hφt hφc hφtc hφcc hm
    · intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
      have hp : (t, c) ∈ (strip (1 / 200) 0 1) := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
      have hm : IsMinOn (fun q : ℝ × ℝ ↦ β q.1 q.2 - φ q.1 q.2)
          ((strip (1 / 200) 0 1)) (t, c) := by
        intro q hq
        have h := hmin hq
        change F (t, c) - φ t c ≤ F q - φ q.1 q.2 at h
        rw [heq hq, heq hp] at h
        exact h
      change 0 < φc t c → 0 ≤ φt t c + singularH _ _ _ c (F (t, c)) (φc t c)
      rw [heq hp]
      exact hsol.2 φ φt φc t c ht hc hφt hφc hφtc hφcc hm
  exact paper_blowup_not_c1 (β := γ) hF.continuous.continuousOn hγ
    (fun c hc ↦ (heq ⟨by norm_num, hc⟩).trans (hinit c hc))
    (fun t ht ↦ (heq ⟨ht, by norm_num⟩).trans (htop t ht)) hF

/-- The nonexistence conclusion of [bichler2026], Proposition 2.6. The uniform-duopoly
equation has no feasible positive-slope classical solution with `C¹` regularity on any horizon
containing `[0, 1 / 200]` from the specified smooth datum. -/
@[main_result, cite bichler2026 "Proposition 2.6, classical nonexistence"
    (relation := specializes)]
theorem no_classical_solution_uniform_duopoly {T : ℝ} (hT : 1 / 200 ≤ T) :
    ¬ ∃ β : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry β) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, β 0 c = uniformDuopolySmoothDatum c) ∧
      (∀ t ∈ Icc (0 : ℝ) T, β t 1 = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1,
        0 < deriv (β t) c ∧ c ≤ β t c ∧ β t c ≤ 1 ∧
          deriv (fun s ↦ β s c) t = 1 - c-(β t c-c) / deriv (β t) c := by
  rintro ⟨β, hβ, hinit, htop, hpde⟩
  have hd := hβ.differentiable (by norm_num)
  have htime (t c : ℝ) : HasDerivAt (fun s ↦ β s c)
      (partialFst (Function.uncurry β) (t, c)) t := hasDerivAt_partialFst (hd (t, c))
  have hcost (t c : ℝ) : HasDerivAt (β t)
      (partialSnd (Function.uncurry β) (t, c)) c := hasDerivAt_partialSnd (hd (t, c))
  have hsol : IsSingularSolution (fun c ↦ 1 - c) (fun _ ↦ 1) id (1 / 200) 0 1 β := by
    apply isSingularSolution_of_classical (Ut := fun t c ↦ partialFst (Function.uncurry β) (t, c))
      (Uc := fun t c ↦ partialSnd (Function.uncurry β) (t, c)) (fun _ _ ↦ by norm_num)
      (fun t _ c _ ↦ htime t c) (fun t _ c _ ↦ hcost t c)
    · exact fun t ht c hc ↦ (hpde t ⟨ht.1.le, ht.2.trans hT⟩ c ⟨hc.1, hc.2.le⟩).2.1
    · intro t ht c hc
      rw [← (hcost t c).deriv]
      exact (hpde t ⟨ht.1.le, ht.2.trans hT⟩ c ⟨hc.1, hc.2.le⟩).1
    · intro t ht c hc
      have h := (hpde t ⟨ht.1.le, ht.2.trans hT⟩ c ⟨hc.1, hc.2.le⟩).2.2.2
      rw [(htime t c).deriv, (hcost t c).deriv] at h
      dsimp [singularH, Function.uncurry]
      simp only [one_mul]
      linarith
  exact paper_blowup_not_c1 hβ.continuous.continuousOn hsol hinit
    (fun t ht ↦ htop t ⟨ht.1, ht.2.trans hT⟩) hβ

end OptimizationDynamics.Game.MobiusPricing
