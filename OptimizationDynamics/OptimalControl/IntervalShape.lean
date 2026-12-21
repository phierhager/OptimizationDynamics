/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance

/-!
# An original moving-domain Poisson shape optimum

The physical domain is `(0,l)`, with Dirichlet equation `-y'' = 1` and zero
endpoint states. The actual classical state is constructed, and native FTC
proves uniqueness throughout the physical closed interval against every
original classical feasible state. The original tracking integral is over
that changing domain, with a length penalty. Its native integral, derivative
and exact global gap construct an actual optimal length and compare against
every original feasible shape-state pair.

Linear reference-domain deformations have actual bijections and native
material and Eulerian state derivatives. The Eulerian derivative satisfies
the differentiated physical PDE and the nonzero moving-boundary datum.
Only the one-parameter real interval family is considered; no general shape,
Sobolev trace, multidimensional domain or topology theorem is asserted.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace OptimizationDynamics.IntervalShape

/-- The original open physical PDE domain, whose right endpoint is the shape parameter. -/
def domain (l : ℝ) : Set ℝ := Ioo 0 l

/-- Original classical Dirichlet Poisson feasibility on the actual changing interval.
The state and its native first derivative are continuous on the closed interval;
the original first derivative and Poisson equation hold in the interior. No
behavior or uniqueness outside the physical interval is prescribed. -/
structure StateEquation (l : ℝ) (y : ℝ → ℝ) : Prop where
  continuous : ContinuousOn y (Icc 0 l)
  derivative_continuous : ContinuousOn (deriv y) (Icc 0 l)
  derivative : ∀ x ∈ domain l, HasDerivAt y (deriv y x) x
  poisson : ∀ x ∈ domain l, HasDerivAt (deriv y) (-1) x
  left : y 0 = 0
  right : y l = 0

/-- The constructed physical Poisson state for the original load one and endpoint data zero. -/
def state (l x : ℝ) : ℝ := x * (l - x) / 2

/-- The constructed physical state has its computed native spatial derivative. -/
@[folklore]
theorem hasDerivAt_state (l x : ℝ) :
    HasDerivAt (state l) (l / 2 - x) x := by
  convert! ((hasDerivAt_id x).mul ((hasDerivAt_const x l).sub (hasDerivAt_id x))).div_const 2
    using 1
  simp only [id_eq, Pi.sub_apply]
  ring

/-- The original constructed state has native first derivative `l/2-x`. -/
@[folklore]
theorem deriv_state (l : ℝ) : deriv (state l) = fun x ↦ l / 2 - x := by
  funext x
  exact (hasDerivAt_state l x).deriv

/-- The constructed physical state satisfies the original classical PDE and both boundaries. -/
@[folklore]
theorem state_equation (l : ℝ) : StateEquation l (state l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by unfold state; fun_prop : Continuous (state l)).continuousOn
  · rw [deriv_state]
    fun_prop
  · intro x _
    rw [deriv_state]
    exact hasDerivAt_state l x
  · intro x _
    rw [deriv_state]
    convert! (hasDerivAt_const x (l / 2)).sub (hasDerivAt_id x) using 1
    simp
  · simp [state]
  · simp [state]

/-- Native FTC derives the first derivative of every original feasible state on its domain. -/
@[folklore]
theorem StateEquation.derivative_formula {l : ℝ} {y : ℝ → ℝ}
    (hy : StateEquation l y) {x : ℝ} (hx : x ∈ Icc 0 l) :
    deriv y x = deriv y 0 - x := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hy.derivative_continuous.mono (Icc_subset_Icc le_rfl hx.2))
    (fun s hs ↦ hy.poisson s ⟨hs.1, hs.2.trans_le hx.2⟩)
    (intervalIntegrable_const (a := 0) (b := x) (c := (-1 : ℝ)))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one] at hi
  linarith

/-- Native FTC derives every original feasible state from its original left slope. -/
@[folklore]
theorem StateEquation.state_formula {l : ℝ} {y : ℝ → ℝ}
    (hy : StateEquation l y) {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = deriv y 0 * x - x ^ 2 / 2 := by
  let q : ℝ → ℝ := fun s ↦ deriv y 0 * s - s ^ 2 / 2
  have hq (s : ℝ) : HasDerivAt q (deriv y 0 - s) s := by
    convert! ((hasDerivAt_id s).const_mul (deriv y 0)).sub
      (((hasDerivAt_id s).pow 2).div_const 2) using 1
    simp only [id_eq]
    ring
  have hc : ContinuousOn (fun s ↦ y s - q s) (Icc 0 x) :=
    (hy.continuous.mono (Icc_subset_Icc le_rfl hx.2)).sub
      ((by fun_prop : Continuous q).continuousOn)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc
    (f' := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by
      have hs' : s ∈ Ioo 0 l := ⟨hs.1, hs.2.trans_le hx.2⟩
      have hd := (hy.derivative s hs').sub (hq s)
      rw [hy.derivative_formula ⟨hs.1.le, hs'.2.le⟩, sub_self] at hd
      exact hd)
    (intervalIntegrable_const)
  simpa [q, hy.left, sub_eq_zero] using hi.symm

/-- Every original classical feasible state equals the constructed state throughout
the actual physical closed interval. This is not uniqueness of extensions outside that interval. -/
@[main_result, folklore]
theorem state_unique {l : ℝ} (hl : 0 < l) {y : ℝ → ℝ}
    (hy : StateEquation l y) : EqOn y (state l) (Icc 0 l) := by
  have hh := hy.state_formula (right_mem_Icc.mpr hl.le)
  rw [hy.right] at hh
  have hd : deriv y 0 = l / 2 := by
    apply mul_right_cancel₀ hl.ne'
    nlinarith
  intro x hx
  rw [hy.state_formula hx, hd]
  dsimp [state]
  ring

/-- The original physical tracking cost integrates only over the actual interval,
with target one-half and a length penalty of one twenty-fourth per unit length. -/
def cost (l : ℝ) (y : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in 0..l, (y x - 1 / 2) ^ 2) + l / 24

/-- The original changing-domain cost of the constructed actual physical PDE state. -/
def reducedCost (l : ℝ) : ℝ := cost l (state l)

/-- The actual open physical domain has Lebesgue volume equal to its nonnegative length. -/
@[folklore]
theorem domain_volume {l : ℝ} (hl : 0 ≤ l) :
    (volume : Measure ℝ).real (domain l) = l := by
  simp [Measure.real, domain, Real.volume_Ioo, hl]

/-- For physical lengths, the original cost is exactly the open-domain physical integral
plus the actual domain-volume penalty. -/
@[folklore]
theorem cost_eq_domain_integral {l : ℝ} (hl : 0 ≤ l) (y : ℝ → ℝ) :
    cost l y = (1 / 2 : ℝ) * (∫ x in domain l, (y x - 1 / 2) ^ 2) +
      (volume : Measure ℝ).real (domain l) / 24 := by
  rw [domain_volume hl]
  simp only [cost, domain, intervalIntegral.integral_of_le hl, integral_Ioc_eq_integral_Ioo]

/-- Every original classical feasible state has an integrable physical tracking cost. -/
@[folklore]
theorem StateEquation.tracking_intervalIntegrable {l : ℝ} (hl : 0 ≤ l)
    {y : ℝ → ℝ} (hy : StateEquation l y) :
    IntervalIntegrable (fun x ↦ (y x - 1 / 2) ^ 2) volume 0 l := by
  exact ContinuousOn.intervalIntegrable_of_Icc hl
    ((hy.continuous.sub continuousOn_const).pow 2)

/-- Native integration computes the original moving-domain physical tracking cost. -/
@[main_result, folklore]
theorem reducedCost_formula (l : ℝ) :
    reducedCost l = l ^ 5 / 240 - l ^ 3 / 24 + l / 6 := by
  let P : ℝ → ℝ := fun x ↦ x ^ 5 / 20 - l * x ^ 4 / 8 +
    (l ^ 2 + 2) * x ^ 3 / 12 - l * x ^ 2 / 4 + x / 4
  have hd (x : ℝ) : HasDerivAt P ((state l x - 1 / 2) ^ 2) x := by
    convert! ((((((hasDerivAt_id x).pow 5).div_const 20).sub
      (((hasDerivAt_id x).pow 4).const_mul l |>.div_const 8)).add
      (((hasDerivAt_id x).pow 3).const_mul (l ^ 2 + 2) |>.div_const 12)).sub
      (((hasDerivAt_id x).pow 2).const_mul l |>.div_const 4)).add
      ((hasDerivAt_id x).div_const 4) using 1
    dsimp [state]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x)
    ((by unfold state; fun_prop : Continuous (fun x ↦ (state l x - 1 / 2) ^ 2)).intervalIntegrable
      0 l)
  dsimp [reducedCost, cost]
  rw [hi]
  dsimp [P]
  ring

/-- Every original feasible state has the actual computed moving-domain cost. -/
@[folklore]
theorem cost_of_equation {l : ℝ} (hl : 0 < l) {y : ℝ → ℝ}
    (hy : StateEquation l y) : cost l y = reducedCost l := by
  unfold cost reducedCost
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hl.le] at hx
  dsimp only
  rw [state_unique hl hy hx]

/-- The exact global shape gap is computed from the original physical tracking integral. -/
@[main_result, folklore]
theorem reducedCost_gap (l : ℝ) :
    reducedCost l - reducedCost 2 =
      (l - 2) ^ 2 * (l ^ 3 + 4 * l ^ 2 + 2 * l - 8) / 240 := by
  rw [reducedCost_formula, reducedCost_formula]
  ring

/-- The exact shape-gap coefficient is strictly positive for every admissible length. -/
@[folklore]
theorem gap_coefficient_pos {l : ℝ} (hl : 3 / 2 ≤ l) :
    0 < l ^ 3 + 4 * l ^ 2 + 2 * l - 8 := by
  have hr : 0 ≤ l - 3 / 2 := by linarith
  nlinarith [pow_nonneg hr 3, sq_nonneg (l - 3 / 2)]

/-- The original constructed shape at length two beats every length at least three-halves. -/
@[folklore]
theorem reducedCost_minimal {l : ℝ} (hl : 3 / 2 ≤ l) :
    reducedCost 2 ≤ reducedCost l := by
  have h := div_nonneg (mul_nonneg (sq_nonneg (l - 2))
    (gap_coefficient_pos hl).le) (by norm_num : (0 : ℝ) ≤ 240)
  rw [← reducedCost_gap] at h
  linarith

/-- Only length two attains the original minimal physical cost in the admissible family. -/
@[folklore]
theorem reducedCost_eq_minimum_iff {l : ℝ} (hl : 3 / 2 ≤ l) :
    reducedCost l = reducedCost 2 ↔ l = 2 := by
  constructor
  · intro h
    have hh := reducedCost_gap l
    rw [h, sub_self] at hh
    have hz : (l - 2) ^ 2 * (l ^ 3 + 4 * l ^ 2 + 2 * l - 8) = 0 := by linarith
    have hs := (mul_eq_zero.mp hz).resolve_right (gap_coefficient_pos hl).ne'
    nlinarith [sq_nonneg (l - 2)]
  · rintro rfl
    rfl

/-- The constructed physical shape-state pair beats every original classical feasible pair. -/
@[folklore]
theorem original_cost_minimal {l : ℝ} (hl : 3 / 2 ≤ l) {y : ℝ → ℝ}
    (hy : StateEquation l y) : cost 2 (state 2) ≤ cost l y := by
  rw [cost_of_equation (by linarith) hy]
  exact reducedCost_minimal hl

/-- Every original classical feasible pair attains the minimum exactly at shape length two. -/
@[folklore]
theorem original_cost_eq_minimum_iff {l : ℝ} (hl : 3 / 2 ≤ l) {y : ℝ → ℝ}
    (hy : StateEquation l y) : cost l y = cost 2 (state 2) ↔ l = 2 := by
  rw [cost_of_equation (by linarith) hy]
  exact reducedCost_eq_minimum_iff hl

/-- An actual optimal physical Poisson domain and state are constructed from the original data.
The minimum is attained at length two with cost two-fifteenths; all original
classical feasible pairs are compared and the optimal length is unique.
Uniqueness of global state extensions outside the PDE domain is not claimed. -/
@[main_result, folklore]
theorem exists_optimal_shape :
    ∃ l ∈ Icc (3 / 2 : ℝ) 3, ∃ y : ℝ → ℝ, StateEquation l y ∧
      cost l y = 2 / 15 ∧
      ∀ k ∈ Icc (3 / 2 : ℝ) 3, ∀ z : ℝ → ℝ, StateEquation k z →
        cost l y ≤ cost k z ∧
          (cost k z = cost l y ↔ k = l) := by
  refine ⟨2, by norm_num, state 2, state_equation 2, ?_, ?_⟩
  · change reducedCost 2 = _
    rw [reducedCost_formula]
    norm_num
  · intro k hk z hz
    exact ⟨original_cost_minimal hk.1 hz, original_cost_eq_minimum_iff hk.1 hz⟩

/-- The actual reference-to-physical linear domain deformation. -/
def deformation (l ξ : ℝ) : ℝ := l * ξ

/-- The actual deformation maps exactly the reference interior onto the physical interior. -/
@[folklore]
theorem deformation_mem_domain {l : ℝ} (hl : 0 < l) (ξ : ℝ) :
    deformation l ξ ∈ domain l ↔ ξ ∈ Ioo (0 : ℝ) 1 := by
  unfold deformation domain
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨(mul_pos_iff_of_pos_left hl).mp ha, by nlinarith⟩
  · rintro ⟨ha, hb⟩
    exact ⟨mul_pos hl ha, by nlinarith⟩

/-- The original reference-domain perturbation is an actual bijection for every positive length. -/
@[main_result, folklore]
theorem deformation_bijOn {l : ℝ} (hl : 0 < l) :
    BijOn (deformation l) (Ioo (0 : ℝ) 1) (domain l) := by
  refine ⟨fun ξ hξ ↦ (deformation_mem_domain hl ξ).mpr hξ, ?_, ?_⟩
  · intro ξ _ ζ _ he
    exact mul_left_cancel₀ hl.ne' he
  · intro x hx
    refine ⟨x / l, (deformation_mem_domain hl (x / l)).mp ?_, ?_⟩
    · simpa only [deformation, mul_div_cancel₀ _ hl.ne'] using hx
    · exact mul_div_cancel₀ _ hl.ne'

/-- The actual original domain perturbation is continuous in its physical coordinate. -/
@[folklore]
theorem continuous_deformation (l : ℝ) : Continuous (deformation l) := by
  unfold deformation
  fun_prop

/-- Native differentiation computes the spatial Jacobian of the actual domain perturbation. -/
@[folklore]
theorem hasDerivAt_deformation_space (l ξ : ℝ) :
    HasDerivAt (deformation l) l ξ := by
  convert! (hasDerivAt_id ξ).const_mul l using 1
  simp

/-- Native differentiation computes the actual physical velocity of the domain perturbation. -/
@[folklore]
theorem hasDerivAt_deformation_shape (l ξ : ℝ) :
    HasDerivAt (fun k ↦ deformation k ξ) ξ l := by
  convert! (hasDerivAt_id l).mul_const ξ using 1
  simp

/-- The actual original physical PDE state pulled back by the domain deformation. -/
def materialState (l ξ : ℝ) : ℝ := state l (deformation l ξ)

/-- The actual pulled physical state is computed from the original deformation. -/
@[folklore]
theorem materialState_formula (l ξ : ℝ) :
    materialState l ξ = l ^ 2 * ξ * (1 - ξ) / 2 := by
  dsimp [materialState, state, deformation]
  ring

/-- Native differentiation gives the actual material derivative of the pulled physical state. -/
@[main_result, folklore]
theorem hasDerivAt_materialState (l ξ : ℝ) :
    HasDerivAt (fun k ↦ materialState k ξ) (l * ξ * (1 - ξ)) l := by
  simp_rw [materialState_formula]
  convert! (((hasDerivAt_id l).pow 2).mul_const ξ).mul_const (1 - ξ) |>.div_const 2
    using 1
  simp only [id_eq]
  ring

/-- Both actual material boundary values remain zero throughout the domain perturbation. -/
@[folklore]
theorem material_boundary (l : ℝ) : materialState l 0 = 0 ∧ materialState l 1 = 0 := by
  simp [materialState_formula]

/-- The actual material derivatives vanish at both moving Dirichlet boundary points. -/
@[folklore]
theorem material_boundary_derivative (l : ℝ) :
    HasDerivAt (fun k ↦ materialState k 0) 0 l ∧
      HasDerivAt (fun k ↦ materialState k 1) 0 l := by
  constructor
  · simpa using hasDerivAt_materialState l 0
  · simpa using hasDerivAt_materialState l 1

/-- The actual Eulerian state derivative at fixed physical coordinate. -/
def shapeDerivative (x : ℝ) : ℝ := x / 2

/-- The Eulerian derivative is the native derivative of the actual physical state
with respect to shape. -/
@[folklore]
theorem hasDerivAt_shape (l x : ℝ) :
    HasDerivAt (fun k ↦ state k x) (shapeDerivative x) l := by
  unfold state shapeDerivative
  convert! (((hasDerivAt_id l).sub_const x).const_mul x).div_const 2 using 1
  ring

/-- The original material derivative equals the Eulerian derivative plus the actual
spatial derivative times domain velocity. In particular they are different quantities. -/
@[folklore]
theorem material_eulerian_relation (l ξ : ℝ) :
    l * ξ * (1 - ξ) = shapeDerivative (deformation l ξ) +
      deriv (state l) (deformation l ξ) * ξ := by
  rw [deriv_state]
  dsimp [shapeDerivative, deformation]
  ring

/-- The actual Eulerian state derivative solves the homogeneous differentiated
Poisson equation and the original moving Dirichlet boundary condition.
The right boundary datum is minus the original physical outward state derivative. -/
@[main_result, folklore]
theorem shape_derivative_equation (l : ℝ) :
    (∀ x ∈ domain l, HasDerivAt (deriv shapeDerivative) 0 x) ∧
      shapeDerivative 0 = 0 ∧ shapeDerivative l = -deriv (state l) l := by
  have he : deriv shapeDerivative = fun _ ↦ (1 / 2 : ℝ) := by
    funext x
    exact (((hasDerivAt_id x).div_const 2) :
      HasDerivAt shapeDerivative (1 / 2) x).deriv
  refine ⟨fun x _ ↦ ?_, by simp [shapeDerivative], ?_⟩
  · rw [he]
    exact hasDerivAt_const x (1 / 2)
  · rw [deriv_state]
    dsimp [shapeDerivative]
    ring

/-- Native differentiation of the original moving-domain integral gives its physical
shape derivative. -/
@[main_result, folklore]
theorem hasDerivAt_reducedCost (l : ℝ) :
    HasDerivAt reducedCost ((l ^ 2 - 2) * (l ^ 2 - 4) / 48) l := by
  change HasDerivAt (fun k ↦ reducedCost k) _ _
  simp_rw [reducedCost_formula]
  convert! ((((hasDerivAt_id l).pow 5).div_const 240).sub
    (((hasDerivAt_id l).pow 3).div_const 24)).add
      ((hasDerivAt_id l).div_const 6) using 1
  simp only [id_eq]
  ring

end OptimizationDynamics.IntervalShape
