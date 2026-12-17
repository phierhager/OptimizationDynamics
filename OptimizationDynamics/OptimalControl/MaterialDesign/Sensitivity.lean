/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.MaterialDesign.TwoCell
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-!
# Native material sensitivities of the original physical transmission problem

The original positive left conductivity varies while right conductivity and
geometry stay fixed. Native parameter calculus derives the actual physical
state derivative, its local equations, original boundary and interface data,
and linearized weak equation. Original transmission uniqueness gives native
state and actual compliance derivatives for every original feasible parameter
family, without an assumed parameter derivative or state formula.

Native physical integration identifies the compliance derivative with negative
original cell gradient energy. Both conductivity cost derivatives and declared
linear-density sensitivities are computed. Material-preserving transfers have
a derived derivative, which vanishes at the constructed equal-density optimum;
unconstrained density partial derivatives there are strictly negative.

Only the declared two-cell, positive-phase, piecewise classical model is covered.
No arbitrary weak state, Sobolev trace, variable interface or geometry, nonlinear
phase law, continuum topology or void-limit sensitivity theorem is asserted.
-/

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
namespace OptimizationDynamics.MaterialDesign

/-- The actual derivative of the left local physical state with respect to the left conductivity
a, holding the right conductivity b and geometry fixed. -/
def leftCoefficientDerivativeLeft (l a b x : ℝ) : ℝ :=
  -x * (l - x) / (2 * a ^ 2) - l * x / (a + b) ^ 2

/-- The actual derivative of the reflected right local physical state with respect to the left
conductivity a, holding b and geometry fixed. The variation enters through the original
interface value. -/
def leftCoefficientDerivativeRight (l a b x : ℝ) : ℝ := -l * x / (a + b) ^ 2

/-- The assembled physical state derivative with respect to the left conductivity, with its
actual reflected right-cell coordinate. -/
def leftCoefficientStateDerivative (l a b : ℝ) : ℝ → ℝ :=
  physicalState l (leftCoefficientDerivativeLeft l a b) (leftCoefficientDerivativeRight l a b)

/-- The interface value derived from the original transmission problem has its native
left-conductivity derivative. -/
@[folklore]
theorem hasDerivAt_interfaceValue_left {l a b : ℝ} (hs : a + b ≠ 0) :
    HasDerivAt (fun q ↦ interfaceValue l q b) (-l ^ 2 / (a + b) ^ 2) a := by
  convert! (hasDerivAt_const a (l ^ 2)).div ((hasDerivAt_id a).add_const b) hs using 1
  simp

/-- Native parameter calculus differentiates the constructed original left-cell Poisson state
with respect to its physical conductivity. -/
@[folklore]
theorem hasDerivAt_cellState_left_coefficient {l a b : ℝ} (ha : a ≠ 0) (hs : a + b ≠ 0)
    (x : ℝ) : HasDerivAt (fun q ↦ cellState l q (interfaceValue l q b) x)
      (leftCoefficientDerivativeLeft l a b x) a := by
  have hden : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have h1 := (hasDerivAt_const a (x * (l - x))).div
    ((hasDerivAt_id a).const_mul 2) hden
  have h2 := ((hasDerivAt_interfaceValue_left (l := l) hs).mul_const x).div_const l
  convert! h1.add h2 using 1
  dsimp only [leftCoefficientDerivativeLeft, id_eq]
  field_simp
  ring

/-- The original right-cell state has its native left-conductivity derivative through the actual
shared interface trace. -/
@[folklore]
theorem hasDerivAt_cellState_right_trace {l a b : ℝ} (hl : l ≠ 0) (hs : a + b ≠ 0)
    (x : ℝ) : HasDerivAt (fun q ↦ cellState l b (interfaceValue l q b) x)
      (leftCoefficientDerivativeRight l a b x) a := by
  have hd := ((hasDerivAt_interfaceValue_left (l := l) hs).mul_const x).div_const l
  convert! hd.const_add (x * (l - x) / (2 * b)) using 1
  dsimp only [leftCoefficientDerivativeRight, id_eq]
  field_simp

/-- The actual assembled physical state has the computed native left-conductivity derivative at
every spatial point, including the material interface. This concerns the constructed
extension; arbitrary feasible extensions are compared only inside the physical domain. -/
@[main_result, folklore]
theorem hasDerivAt_physicalState_left_coefficient {l a b : ℝ} (hl : l ≠ 0) (ha : a ≠ 0)
    (hs : a + b ≠ 0) (x : ℝ) :
    HasDerivAt (fun q ↦ physicalState l (cellState l q (interfaceValue l q b))
      (cellState l b (interfaceValue l q b)) x)
      (leftCoefficientStateDerivative l a b x) a := by
  by_cases hx : x ≤ l
  · simp only [leftCoefficientStateDerivative, physicalState, ite_eq_left hx]
    exact hasDerivAt_cellState_left_coefficient ha hs x
  · simp only [leftCoefficientStateDerivative, physicalState, ite_eq_right hx]
    exact hasDerivAt_cellState_right_trace hl hs (2 * l - x)

/-- The local left component of the actual coefficient derivative has its computed native
spatial derivative. -/
@[folklore]
theorem hasDerivAt_leftCoefficientDerivativeLeft (l a b x : ℝ) :
    HasDerivAt (leftCoefficientDerivativeLeft l a b) (-(l / 2 - x) / a ^ 2 - l / (a + b) ^ 2) x :=
      by
  have h1 := ((hasDerivAt_id x).neg.mul
    ((hasDerivAt_const x l).sub (hasDerivAt_id x))).div_const (2 * a ^ 2)
  have h2 := ((hasDerivAt_id x).const_mul l).div_const ((a + b) ^ 2)
  convert! h1.sub h2 using 1
  dsimp only [id_eq, Pi.sub_apply, Pi.neg_apply]
  ring

/-- The local right component of the actual left-coefficient derivative has its computed native
spatial derivative. -/
@[folklore]
theorem hasDerivAt_leftCoefficientDerivativeRight (l a b x : ℝ) :
    HasDerivAt (leftCoefficientDerivativeRight l a b) (-l / (a + b) ^ 2) x := by
  convert! ((hasDerivAt_id x).const_mul (-l)).div_const ((a + b) ^ 2) using 1
  simp

/-- Native spatial calculus computes both local second derivatives of the actual coefficient
state derivative. -/
@[folklore]
theorem coefficientDerivative_second_derivative (l a b x : ℝ) :
    HasDerivAt (deriv (leftCoefficientDerivativeLeft l a b)) (1 / a ^ 2) x ∧
      HasDerivAt (deriv (leftCoefficientDerivativeRight l a b)) 0 x := by
  have heL : deriv (leftCoefficientDerivativeLeft l a b) = fun x ↦ -(l / 2 - x) / a ^ 2 - l / (a +
    b) ^ 2 := by
    funext x
    exact (hasDerivAt_leftCoefficientDerivativeLeft l a b x).deriv
  have heR : deriv (leftCoefficientDerivativeRight l a b) = fun _ ↦ -l / (a + b) ^ 2 := by
    funext x
    exact (hasDerivAt_leftCoefficientDerivativeRight l a b x).deriv
  rw [heL, heR]
  constructor
  · convert! ((((hasDerivAt_const x (l / 2)).sub (hasDerivAt_id x)).neg).div_const
      (a ^ 2)).sub_const (l / (a + b) ^ 2) using 1
    simp
  · exact hasDerivAt_const x _

/-- The coefficient state derivative has zero original outer boundary values and matching actual
interface traces. -/
@[folklore]
theorem coefficientDerivative_boundary (l a b : ℝ) :
    leftCoefficientDerivativeLeft l a b 0 = 0 ∧ leftCoefficientDerivativeRight l a b 0 = 0 ∧
      leftCoefficientDerivativeLeft l a b l = leftCoefficientDerivativeRight l a b l := by
  simp [leftCoefficientDerivativeLeft, leftCoefficientDerivativeRight]
  ring

/-- The native coefficient state derivative satisfies the differentiated original
conductive-flux condition, including the original state slope from differentiating the left
conductivity. Right-cell slopes use the reflected local coordinate. -/
@[main_result, folklore]
theorem coefficientDerivative_transmission {l a b : ℝ} (ha : a ≠ 0) (hs : a + b ≠ 0) :
    deriv (cellState l a (interfaceValue l a b)) l +
      a * deriv (leftCoefficientDerivativeLeft l a b) l + b * deriv (leftCoefficientDerivativeRight
        l a b) l = 0 := by
  rw [(hasDerivAt_leftCoefficientDerivativeLeft l a b l).deriv,
    (hasDerivAt_leftCoefficientDerivativeRight l a b l).deriv,
    deriv_cellState]
  dsimp [interfaceValue]
  field_simp
  ring

/-- The original physical compliance separates into reciprocal-conductivity terms on the
positive physical parameter domain. -/
@[folklore]
theorem compliance_reciprocal_formula {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    compliance l a b = l ^ 3 / (12 * a) + l ^ 3 / (12 * b) + l ^ 3 / (a + b) := by
  rw [compliance_formula hl ha hb]
  field_simp [ha.ne', hb.ne', ne_of_gt (add_pos ha hb)]
  ring

/-- Native calculus differentiates the actual physical compliance integral with respect to the
left conductivity. Positivity gives an open parameter neighborhood on which the original
integral formula holds. -/
@[main_result, folklore]
theorem hasDerivAt_compliance_left {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun q ↦ compliance l q b) (-l ^ 3 / (12 * a ^ 2) - l ^ 3 / (a + b) ^ 2) a := by
  have hs : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hlocal : (fun q ↦ compliance l q b) =ᶠ[nhds a]
      (fun q ↦ l ^ 3 / (12 * b) + l ^ 3 / (12 * q) + l ^ 3 / (q + b)) := by
    filter_upwards [Ioi_mem_nhds ha] with q hq
    have hq' : 0 < q := hq
    rw [compliance_reciprocal_formula hl hq' hb]
    ring
  have h1 := (hasDerivAt_const a (l ^ 3)).div ((hasDerivAt_id a).const_mul 12)
    (mul_ne_zero (by norm_num) ha.ne')
  have h2 := (hasDerivAt_const a (l ^ 3)).div ((hasDerivAt_id a).add_const b) hs
  have hd := (h1.const_add (l ^ 3 / (12 * b))).add h2
  apply (hd.congr_of_eventuallyEq hlocal).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring

/-- Every family satisfying the original transmission equations for positive left conductivities
has the derived native physical state derivative. No parameter regularity, derivative or
state-formula certificate is assumed. The comparison is throughout the original physical
closed domain. -/
@[main_result, folklore]
theorem hasDerivAt_original_state_family {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ → ℝ} (hf : ∀ q : ℝ, 0 < q → TransmissionState l q b (u q) (v q))
    {x : ℝ} (hx : x ∈ Icc 0 (2 * l)) :
    HasDerivAt (fun q ↦ physicalState l (u q) (v q) x)
      (leftCoefficientStateDerivative l a b x) a := by
  apply (hasDerivAt_physicalState_left_coefficient hl.ne' ha.ne' (ne_of_gt (add_pos ha hb))
    x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with q hq
  exact physical_state_unique hl hq hb (hf q hq) hx

/-- Every original positive-conductivity feasible state family has the computed native
derivative of its actual physical compliance, without an assumed parameter derivative. -/
@[folklore]
theorem hasDerivAt_original_cost_family {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ → ℝ} (hf : ∀ q : ℝ, 0 < q → TransmissionState l q b (u q) (v q)) :
    HasDerivAt (fun q ↦ cost l (u q) (v q))
      (-l ^ 3 / (12 * a ^ 2) - l ^ 3 / (a + b) ^ 2) a := by
  apply (hasDerivAt_compliance_left hl ha hb).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with q hq
  exact cost_of_transmission hl hq hb (hf q hq)

/-- Native physical integration computes the original left-cell state gradient energy used by
the compliance sensitivity. -/
@[folklore]
theorem cell_gradient_energy {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in 0..l, (deriv (cellState l a (interfaceValue l a b)) x) ^ 2) =
      l ^ 3 / (12 * a ^ 2) + l ^ 3 / (a + b) ^ 2 := by
  rw [deriv_cellState]
  let d := l / (2 * a) + interfaceValue l a b / l
  let P : ℝ → ℝ := fun x ↦ d ^ 2 * x - d * x ^ 2 / a + x ^ 3 / (3 * a ^ 2)
  have hd (x : ℝ) : HasDerivAt P (((l / 2 - x) / a + interfaceValue l a b / l) ^ 2) x := by
    convert! (((hasDerivAt_id x).const_mul (d ^ 2)).sub
      ((((hasDerivAt_id x).pow 2).const_mul d).div_const a)).add
      (((hasDerivAt_id x).pow 3).div_const (3 * a ^ 2)) using 1
    dsimp only [d, id_eq]
    field_simp [ha.ne']
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ ((l / 2 - x) / a + interfaceValue l a b / l) ^
      2)).intervalIntegrable 0 l)
  rw [hi]
  dsimp [P, d, interfaceValue]
  field_simp [hl.ne', ha.ne', ne_of_gt (add_pos ha hb)]
  ring

/-- The actual physical compliance derivative is the negative original left-cell gradient energy
of the constructed physical state. -/
@[folklore]
theorem hasDerivAt_compliance_energy {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun q ↦ compliance l q b)
      (-(∫ x in 0..l, (deriv (cellState l a (interfaceValue l a b)) x) ^ 2)) a := by
  rw [cell_gradient_energy hl ha hb]
  convert! hasDerivAt_compliance_left hl ha hb using 1
  ring

/-- For every original feasible positive-conductivity state family, the actual physical
compliance derivative equals the negative gradient energy of that family's original
left-cell state. The derivative and energy identity are derived from original equations. -/
@[main_result, folklore]
theorem hasDerivAt_original_cost_energy {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ → ℝ} (hf : ∀ q : ℝ, 0 < q → TransmissionState l q b (u q) (v q)) :
    HasDerivAt (fun q ↦ cost l (u q) (v q))
      (-(∫ x in 0..l, (deriv (u a) x) ^ 2)) a := by
  have he : (∫ x in 0..l, (deriv (u a) x) ^ 2) =
      ∫ x in 0..l, (deriv (cellState l a (interfaceValue l a b)) x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl.le] at hx
    have hp := transmission_trace hl ha hb (hf a ha).1 (hf a ha).2.1 (hf a ha).2.2
    change (deriv (u a) x) ^ 2 = (deriv (cellState l a (interfaceValue l a b)) x) ^ 2
    rw [boundary_derivative_formula hl ha (hf a ha).1 hx, hp, deriv_cellState]
    rfl
  rw [he, cell_gradient_energy hl ha hb]
  convert! hasDerivAt_original_cost_family hl ha hb hf using 1
  ring

/-- The actual modified sensitivity flux equals a derived constant away from the material
interface. It includes both the conductivity times the state derivative slope and the
original state slope on the varied cell. -/
@[folklore]
theorem coefficientDerivative_physical_flux {l a b : ℝ} (_hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : x ≠ l) :
    conductivity l a b x * deriv (leftCoefficientStateDerivative l a b) x +
      conductivity l 1 0 x * deriv (cellState l a (interfaceValue l a b)) x = l * b / (a + b) ^ 2 :=
        by
  rw [deriv_cellState]
  by_cases hxL : x < l
  · have he : leftCoefficientStateDerivative l a b =ᶠ[nhds x]
        leftCoefficientDerivativeLeft l a b := by
      filter_upwards [Iio_mem_nhds hxL] with z hz
      exact ite_eq_left (show z ≤ l from le_of_lt hz)
    rw [((hasDerivAt_leftCoefficientDerivativeLeft l a b x).congr_of_eventuallyEq he).deriv]
    simp only [conductivity, ite_eq_left hxL.le]
    dsimp [interfaceValue]
    field_simp [_hl.ne', ha.ne', ne_of_gt (add_pos ha hb)]
    ring
  · have hxR : l < x := lt_of_le_of_ne (le_of_not_gt hxL) (Ne.symm hx)
    have he : leftCoefficientStateDerivative l a b =ᶠ[nhds x]
        (fun z ↦ leftCoefficientDerivativeRight l a b (2 * l - z)) := by
      filter_upwards [Ioi_mem_nhds hxR] with z hz
      exact ite_eq_right (show ¬z ≤ l from not_le.mpr hz)
    have hd := (hasDerivAt_leftCoefficientDerivativeRight l a b (2 * l - x)).comp x
      ((hasDerivAt_const x (2 * l)).sub (hasDerivAt_id x))
    rw [(hd.congr_of_eventuallyEq he).deriv]
    simp only [conductivity, ite_eq_right (not_le.mpr hxR)]
    ring

/-- The actual two-cell physical coefficient or density is natively interval integrable, without
matching cell values. -/
@[folklore]
theorem conductivity_intervalIntegrable {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    IntervalIntegrable (conductivity l a b) volume 0 (2 * l) := by
  have hL : IntervalIntegrable (conductivity l a b) volume 0 l := by
    apply (intervalIntegrable_const (μ := volume) (c := a)).congr_uIoo
    rw [uIoo_of_le hl.le]
    intro x hx
    simp [conductivity, hx.2.le]
  have hR : IntervalIntegrable (conductivity l a b) volume l (2 * l) := by
    apply (intervalIntegrable_const (μ := volume) (c := b)).congr_uIoo
    rw [uIoo_of_le (by linarith : l ≤ 2 * l)]
    intro x hx
    simp [conductivity, not_le.mpr hx.1]
  exact hL.trans hR

/-- The actual coefficient state derivative satisfies the original linearized weak Poisson
equation for every declared classical Dirichlet test. Native integrability, the derived
modified physical flux, singleton nullity and the fundamental theorem derive the identity. -/
@[main_result, folklore]
theorem coefficientDerivative_weak_equation {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {ψ : ℝ → ℝ} (hψ : DirichletTest l ψ) :
    (∫ x in 0..(2 * l), conductivity l a b x *
      deriv (leftCoefficientStateDerivative l a b) x * deriv ψ x) =
      -(∫ x in 0..(2 * l), conductivity l 1 0 x *
        deriv (cellState l a (interfaceValue l a b)) x * deriv ψ x) := by
  have hl2 : 0 ≤ 2 * l := by positivity
  have he : (∫ x in 0..(2 * l), conductivity l a b x *
      deriv (leftCoefficientStateDerivative l a b) x * deriv ψ x) =
      ∫ x in 0..(2 * l), (l * b / (a + b) ^ 2) * deriv ψ x -
        conductivity l 1 0 x * deriv (cellState l a (interfaceValue l a b)) x * deriv ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne l] with x hx _
    have hh := coefficientDerivative_physical_flux hl ha hb hx
    nlinarith [congrArg (fun z : ℝ ↦ z * deriv ψ x) hh]
  rw [he]
  have hiψ : IntervalIntegrable (deriv ψ) volume 0 (2 * l) :=
    hψ.derivative_continuous.intervalIntegrable_of_Icc hl2
  have hi : IntervalIntegrable (fun x ↦ conductivity l 1 0 x *
      deriv (cellState l a (interfaceValue l a b)) x * deriv ψ x) volume 0 (2 * l) := by
    apply ((conductivity_intervalIntegrable hl 1 0).mul_continuousOn ?_).mul_continuousOn
      (by rw [uIcc_of_le hl2]; exact hψ.derivative_continuous)
    rw [deriv_cellState]
    fun_prop
  rw [intervalIntegral.integral_sub (hiψ.const_mul _) hi,
    intervalIntegral.integral_const_mul]
  have hzero : (∫ x in 0..(2 * l), deriv ψ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl2 hψ.continuous hψ.derivative hiψ,
      hψ.right, hψ.left, sub_self]
  rw [hzero, mul_zero, zero_sub]

/-- Reflection and native positive-parameter calculus derive the actual physical compliance
derivative with respect to the right conductivity. -/
@[main_result, folklore]
theorem hasDerivAt_compliance_right {l a b : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun q ↦ compliance l a q) (-l ^ 3 / (12 * b ^ 2) - l ^ 3 / (a + b) ^ 2) b := by
  have he : (fun q ↦ compliance l a q) =ᶠ[nhds b] (fun q ↦ compliance l q a) := by
    filter_upwards [Ioi_mem_nhds hb] with q hq
    exact compliance_symm hl ha hq
  simpa only [add_comm b] using (hasDerivAt_compliance_left hl hb ha).congr_of_eventuallyEq he

/-- The original declared linear phase interpolation gives the native left-density derivative of
actual physical compliance. The derivative concerns the positive-conductivity extension;
density box constraints need not admit two-sided variations at their boundary. -/
@[folklore]
theorem hasDerivAt_density_left {l α β b s : ℝ} (hl : 0 < l)
    (hα : 0 < α) (hβ : α < β) (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (fun q ↦ compliance l (phase α β q) b)
      ((β - α) * (-l ^ 3 / (12 * (phase α β s) ^ 2) - l ^ 3 / (phase α β s + b) ^ 2)) s := by
  have hp : HasDerivAt (phase α β) (β - α) s := by
    convert! ((hasDerivAt_id s).const_mul (β - α)).const_add α using 1
    simp
  convert! (hasDerivAt_compliance_left hl (phase_pos hα hβ hs) hb).comp s hp using 1
  ring

/-- The actual unconstrained left-density derivative is strictly negative for distinct positive
phases, positive geometry and right conductivity. Thus a box- or volume-constrained optimum
need not have zero unconstrained partial derivatives. -/
@[main_result, folklore]
theorem density_derivative_neg {l α β b s : ℝ} (hl : 0 < l)
    (hα : 0 < α) (hβ : α < β) (hb : 0 < b) (hs : 0 ≤ s) :
    deriv (fun q ↦ compliance l (phase α β q) b) s < 0 := by
  rw [(hasDerivAt_density_left hl hα hβ hb hs).deriv]
  have ha := phase_pos hα hβ hs
  have hp : 0 < l ^ 3 / (12 * (phase α β s) ^ 2) := by positivity
  have hq : 0 < l ^ 3 / (phase α β s + b) ^ 2 := by positivity
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hβ) (by simp only [neg_div]; linarith)

/-- The native original compliance derivative for transferring density from the right cell to
the left preserves total material and has the computed difference of reciprocal squared
conductivities. This is the positive-conductivity extension; original box feasibility of a
variation is separate. -/
@[main_result, folklore]
theorem density_transfer_derivative {l α β s t : ℝ} (hl : 0 < l)
    (hα : 0 < α) (hβ : α < β) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivAt (fun q ↦ compliance l (phase α β (s + q)) (phase α β (t - q)))
      ((β - α) * l ^ 3 / 12 * (1 / (phase α β t) ^ 2 - 1 / (phase α β s) ^ 2)) 0 := by
  let A : ℝ → ℝ := fun q ↦ phase α β (s + q)
  let B : ℝ → ℝ := fun q ↦ phase α β (t - q)
  have ha : 0 < A 0 := by simpa [A] using phase_pos hα hβ hs
  have hb : 0 < B 0 := by simpa [B] using phase_pos hα hβ ht
  have hA : HasDerivAt A (β - α) 0 := by
    convert! (((hasDerivAt_const (0 : ℝ) s).add (hasDerivAt_id 0)).const_mul
      (β - α)).const_add α using 1
    simp
  have hB : HasDerivAt B (-(β - α)) 0 := by
    convert! (((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id 0)).const_mul
      (β - α)).const_add α using 1
    simp
  have he : (fun q ↦ compliance l (A q) (B q)) =ᶠ[nhds 0]
      (fun q ↦ l ^ 3 / (12 * A q) + l ^ 3 / (12 * B q) + l ^ 3 / (A 0 + B 0)) := by
    filter_upwards [hA.continuousAt.eventually (Ioi_mem_nhds ha),
      hB.continuousAt.eventually (Ioi_mem_nhds hb)] with q hqa hqb
    have hp : A q + B q = A 0 + B 0 := by dsimp [A, B, phase]; ring
    rw [compliance_reciprocal_formula hl hqa hqb, hp]
  have h1 := (hasDerivAt_const 0 (l ^ 3)).div (hA.const_mul 12)
    (mul_ne_zero (by norm_num) ha.ne')
  have h2 := (hasDerivAt_const 0 (l ^ 3)).div (hB.const_mul 12)
    (mul_ne_zero (by norm_num) hb.ne')
  apply (((h1.add h2).add_const (l ^ 3 / (A 0 + B 0))).congr_of_eventuallyEq he).congr_deriv
  dsimp only [A, B, add_zero, sub_zero]
  field_simp [(phase_pos hα hβ hs).ne', (phase_pos hα hβ ht).ne']
  ring_nf

/-- The constructed equal-density optimum has zero native derivative along material-preserving
transfers. At endpoint budgets this is the derivative of the positive-conductivity
extension, rather than a claim that all small transfers remain box feasible. -/
@[main_result, folklore]
theorem balanced_density_transfer_derivative {l α β r : ℝ} (hl : 0 < l)
    (hα : 0 < α) (hβ : α < β) (hr : r ∈ Icc (0 : ℝ) 2) :
    HasDerivAt (fun q ↦ compliance l (phase α β (r / 2 + q)) (phase α β (r / 2 - q))) 0 0 := by
  have hp : 0 ≤ r / 2 := div_nonneg hr.1 (by norm_num)
  simpa using density_transfer_derivative hl hα hβ hp hp

/-- The actual coefficient state derivative satisfies the differentiated original cell Poisson
equations: the left equation has the original state second derivative as source, and the
right equation has zero source. -/
@[main_result, folklore]
theorem coefficientDerivative_equation {l a b : ℝ} (ha : 0 < a) (x : ℝ) :
    -a * deriv (deriv (leftCoefficientDerivativeLeft l a b)) x =
      deriv (deriv (cellState l a (interfaceValue l a b))) x ∧
      -b * deriv (deriv (leftCoefficientDerivativeRight l a b)) x = 0 := by
  rw [(coefficientDerivative_second_derivative l a b x).1.deriv,
    (coefficientDerivative_second_derivative l a b x).2.deriv,
    deriv_cellState]
  have hd : HasDerivAt (fun x : ℝ ↦ (l / 2 - x) / a + interfaceValue l a b / l) (-1 / a) x := by
    convert! (((hasDerivAt_const x (l / 2)).sub (hasDerivAt_id x)).div_const a).add_const
      (interfaceValue l a b / l) using 1
    simp
  rw [hd.deriv]
  constructor
  · field_simp [ha.ne']
  · ring

/-- Every original feasible transmission state pair supplies the source in the actual linearized
weak Poisson equation. Original state uniqueness and native derivatives identify the source,
without an assumed linearized PDE certificate. -/
@[main_result, folklore]
theorem original_coefficientDerivative_weak_equation {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 <
  b)
    {u v ψ : ℝ → ℝ} (huv : TransmissionState l a b u v) (hψ : DirichletTest l ψ) :
    (∫ x in 0..(2 * l), conductivity l a b x *
      deriv (leftCoefficientStateDerivative l a b) x * deriv ψ x) =
      -(∫ x in 0..(2 * l), conductivity l 1 0 x * deriv u x * deriv ψ x) := by
  rw [coefficientDerivative_weak_equation hl ha hb hψ]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by positivity : 0 ≤ 2 * l)] at hx
  change conductivity l 1 0 x * deriv (cellState l a (interfaceValue l a b)) x * deriv ψ x =
    conductivity l 1 0 x * deriv u x * deriv ψ x
  by_cases hxl : x ≤ l
  · have hp := transmission_trace hl ha hb huv.1 huv.2.1 huv.2.2
    rw [boundary_derivative_formula hl ha huv.1 ⟨hx.1, hxl⟩, hp, deriv_cellState]
    rfl
  · simp [conductivity, hxl]


end OptimizationDynamics.MaterialDesign
