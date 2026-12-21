/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.IntervalShape
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OptimizationDynamics.Meta.Provenance

/-!
# Original physical two-cell Poisson transmission and compliance

On (0,2l), the original positive conductivity is a on the left cell and b on
its reflected right cell. The load is one and endpoint states are zero. Original
piecewise classical cell equations, state continuity and conductive-flux
continuity determine the actual physical state. Existing interval Poisson
uniqueness is reused after a boundary lift and conductivity normalization.
Native integration computes the original physical compliance. The actual
assembled state satisfies the weak divergence-form equation for every declared
classical Dirichlet test; no global classical derivative at the interface is
assumed. The result concerns the declared piecewise classical states, rather
than arbitrary weak or Sobolev solutions or global extensions outside the domain.
-/

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
namespace OptimizationDynamics.MaterialDesign

/-- Original piecewise classical Poisson feasibility in a local cell coordinate: conductivity
times the negative second derivative equals the unit load when the conductivity is positive.
The first native derivative exists also at both closed endpoints; extensions outside the
physical cell are otherwise unrestricted. -/
structure BoundaryPoisson (l a p : ℝ) (y : ℝ → ℝ) : Prop where
  continuous : ContinuousOn y (Icc 0 l)
  derivative_continuous : ContinuousOn (deriv y) (Icc 0 l)
  derivative : ∀ x ∈ Icc 0 l, HasDerivAt y (deriv y x) x
  equation : ∀ x ∈ Ioo 0 l, HasDerivAt (deriv y) (-1 / a) x
  left : y 0 = 0
  right : y l = p

/-- The actual local state after conductivity scaling and subtraction of its affine boundary
lift. -/
def normalized (l a p : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * y x - (a * p / l) * x

/-- Every original positive-conductivity cell state normalizes to the existing unit-load,
zero-boundary interval Poisson equation. -/
@[folklore]
theorem normalization_state {l a p : ℝ} (hl : 0 < l) (ha : 0 < a)
    {y : ℝ → ℝ} (hy : BoundaryPoisson l a p y) :
    IntervalShape.StateEquation l (normalized l a p y) := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 l) :
      HasDerivAt (normalized l a p y) (a * deriv y x - a * p / l) x := by
    convert! ((hy.derivative x hx).const_mul a).sub
      ((hasDerivAt_id x).const_mul (a * p / l)) using 1
    simp
  have he : EqOn (deriv (normalized l a p y))
      (fun x ↦ a * deriv y x - a * p / l) (Icc 0 l) := fun x hx ↦ (hd x hx).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_const.mul hy.continuous).sub (by fun_prop)
  · exact ((continuousOn_const.mul hy.derivative_continuous).sub continuousOn_const).congr he
  · intro x hx
    rw [he ⟨hx.1.le,hx.2.le⟩]
    exact hd x ⟨hx.1.le,hx.2.le⟩
  · intro x hx
    have hlocal : deriv (normalized l a p y) =ᶠ[nhds x]
        (fun x ↦ a * deriv y x - a * p / l) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact he ⟨hz.1.le,hz.2.le⟩
    have hh : HasDerivAt (fun z ↦ a * deriv y z - a * p / l) (-1) x := by
      convert! ((hy.equation x hx).const_mul a).sub_const (a * p / l) using 1
      field_simp [ha.ne']
    exact hh.congr_of_eventuallyEq hlocal
  · simp [normalized, hy.left]
  · dsimp [normalized]
    rw [hy.right]
    field_simp [hl.ne']
    ring

/-- The original local Poisson equation and boundary data determine every feasible state
throughout its physical closed cell. -/
@[folklore]
theorem boundary_state_formula {l a p : ℝ} (hl : 0 < l) (ha : 0 < a)
    {y : ℝ → ℝ} (hy : BoundaryPoisson l a p y) {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = x * (l - x) / (2 * a) + p * x / l := by
  have he := IntervalShape.state_unique hl (normalization_state hl ha hy) hx
  dsimp [normalized, IntervalShape.state] at he
  field_simp [ha.ne',hl.ne'] at he ⊢
  nlinarith [he]

/-- The original local equation determines the native first derivative of every feasible state,
including both closed-cell endpoints. -/
@[folklore]
theorem boundary_derivative_formula {l a p : ℝ} (hl : 0 < l) (ha : 0 < a)
    {y : ℝ → ℝ} (hy : BoundaryPoisson l a p y) {x : ℝ} (hx : x ∈ Icc 0 l) :
    deriv y x = (l / 2 - x) / a + p / l := by
  let z := normalized l a p y
  have hz := normalization_state hl ha hy
  have he := hz.state_formula (right_mem_Icc.mpr hl.le)
  rw [hz.right] at he
  have h0 : deriv z 0 = l / 2 := by
    apply mul_right_cancel₀ hl.ne'
    dsimp [z]
    nlinarith [he]
  have hd : deriv z x = a * deriv y x - a * p / l := by
    have hh : HasDerivAt z (a * deriv y x - a * p / l) x := by
      convert! ((hy.derivative x hx).const_mul a).sub
        ((hasDerivAt_id x).const_mul (a * p / l)) using 1
      simp
    exact hh.deriv
  have hh := hz.derivative_formula hx
  change deriv z x = deriv z 0 - x at hh
  rw [h0,hd] at hh
  field_simp [ha.ne',hl.ne'] at hh ⊢
  nlinarith [hh]

/-- The original interface flux equation determines the shared interface value; no prescribed
solution trace is an input. -/
@[main_result, folklore]
theorem transmission_trace {l a b p : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (hu : BoundaryPoisson l a p u) (hv : BoundaryPoisson l b p v)
    (hflux : a * deriv u l + b * deriv v l = 0) : p = l ^ 2 / (a + b) := by
  rw [boundary_derivative_formula hl ha hu (right_mem_Icc.mpr hl.le),
    boundary_derivative_formula hl hb hv (right_mem_Icc.mpr hl.le)] at hflux
  have hs : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ha.ne',hb.ne',hl.ne'] at hflux
  field_simp [hs]
  nlinarith [hflux]

/-- The constructed local cell state with the original unit load, conductivity and interface
value. -/
def cellState (l a p x : ℝ) : ℝ := x * (l - x) / (2 * a) + p * x / l

/-- The constructed local physical state has the computed native spatial derivative. -/
@[folklore]
theorem hasDerivAt_cellState (l a p x : ℝ) :
    HasDerivAt (cellState l a p) ((l / 2 - x) / a + p / l) x := by
  convert! ((((hasDerivAt_id x).mul
    ((hasDerivAt_const x l).sub (hasDerivAt_id x))).div_const (2 * a)).add
      (((hasDerivAt_id x).const_mul p).div_const l)) using 1
  dsimp only [Pi.sub_apply,id_eq]
  ring

/-- The native spatial derivative of the constructed local state is its affine slope. -/
@[folklore]
theorem deriv_cellState (l a p : ℝ) :
    deriv (cellState l a p) = fun x ↦ (l / 2 - x) / a + p / l := by
  funext x
  exact (hasDerivAt_cellState l a p x).deriv

/-- The constructed local state satisfies the original classical cell equation and both endpoint
values. -/
@[folklore]
theorem cellState_boundary {l : ℝ} (hl : 0 < l) (a p : ℝ) :
    BoundaryPoisson l a p (cellState l a p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cellState
    fun_prop
  · rw [deriv_cellState]
    fun_prop
  · intro x _
    rw [deriv_cellState]
    exact hasDerivAt_cellState l a p x
  · intro x _
    rw [deriv_cellState]
    convert! (((hasDerivAt_const x (l / 2)).sub (hasDerivAt_id x)).div_const a).add_const
      (p / l) using 1
    simp
  · simp [cellState]
  · simp [cellState,hl.ne']

/-- The interface value derived from the original two-cell flux and continuity equations. -/
def interfaceValue (l a b : ℝ) : ℝ := l ^ 2 / (a + b)

/-- Original two-cell feasibility on the physical domain (0,2l). The left coordinate is x and
the right coordinate is 2l-x. Both endpoint states are zero, the unknown interface value is
shared, and oppositely oriented conductive fluxes agree. Local classical regularity is
imposed, with no inverse or optimizer certificate. -/
def TransmissionState (l a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  BoundaryPoisson l a (u l) u ∧ BoundaryPoisson l b (u l) v ∧
    a * deriv u l + b * deriv v l = 0

/-- The explicitly constructed two-cell state satisfies every original Poisson, endpoint,
interface and conductive-flux condition. -/
@[main_result, folklore]
theorem constructed_transmission {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    TransmissionState l a b (cellState l a (interfaceValue l a b))
      (cellState l b (interfaceValue l a b)) := by
  have hr := (cellState_boundary hl a (interfaceValue l a b)).right
  unfold TransmissionState
  rw [hr]
  refine ⟨cellState_boundary hl a _, cellState_boundary hl b _, ?_⟩
  rw [deriv_cellState,deriv_cellState]
  dsimp [interfaceValue]
  field_simp [ha.ne',hb.ne',hl.ne',ne_of_gt (add_pos ha hb)]
  ring

/-- Every original feasible state agrees with the constructed state in both physical closed
cells. Uniqueness of global extensions is not asserted. -/
@[folklore]
theorem transmission_state_unique {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v) :
    EqOn u (cellState l a (interfaceValue l a b)) (Icc 0 l) ∧
      EqOn v (cellState l b (interfaceValue l a b)) (Icc 0 l) := by
  have hp := transmission_trace hl ha hb huv.1 huv.2.1 huv.2.2
  constructor
  · intro x hx
    rw [boundary_state_formula hl ha huv.1 hx,hp]
    rfl
  · intro x hx
    rw [boundary_state_formula hl hb huv.2.1 hx,hp]
    rfl

/-- The assembled actual physical state, using the reflected local coordinate on the right cell. -/
def physicalState (l : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ l then u x else v (2 * l - x)

/-- The actual piecewise constant physical coefficient. The same map represents a two-cell
material density. -/
def conductivity (l a b x : ℝ) : ℝ := if x ≤ l then a else b

/-- Every original transmission-feasible state equals the constructed assembled state throughout
the physical closed domain. -/
@[main_result, folklore]
theorem physical_state_unique {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v) :
    EqOn (physicalState l u v)
      (physicalState l (cellState l a (interfaceValue l a b))
        (cellState l b (interfaceValue l a b))) (Icc 0 (2 * l)) := by
  obtain ⟨hu,hv⟩ := transmission_state_unique hl ha hb huv
  intro x hx
  by_cases hxl : x ≤ l
  · simp only [physicalState, ite_eq_left hxl]
    exact hu ⟨hx.1,hxl⟩
  · simp only [physicalState, ite_eq_right hxl]
    exact hv ⟨by linarith [hx.2],by linarith⟩

/-- Interface continuity identifies the assembled state with its reflected right-cell
representation also at the interface. -/
@[folklore]
theorem physical_eq_right {l : ℝ} {u v : ℝ → ℝ} (hc : u l = v l)
    {x : ℝ} (hx : l ≤ x) : physicalState l u v x = v (2 * l - x) := by
  by_cases hxl : x ≤ l
  · have he : x = l := le_antisymm hxl hx
    subst x
    simp only [physicalState, le_refl, ite_true]
    simpa only [show 2 * l - l = l by ring] using hc
  · simp [physicalState,hxl]

/-- The constructed assembled physical state is continuous, including at the material interface. -/
@[folklore]
theorem constructed_state_continuous {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    Continuous (physicalState l (cellState l a (interfaceValue l a b))
      (cellState l b (interfaceValue l a b))) := by
  apply Continuous.if_le (by unfold cellState; fun_prop)
    (by unfold cellState; fun_prop) continuous_id continuous_const
  intro x hx
  change x = l at hx
  subst x
  have ha := (cellState_boundary hl a (interfaceValue l a b)).right
  have hb := (cellState_boundary hl b (interfaceValue l a b)).right
  simp only [show 2 * l - l = l by ring,ha,hb]

/-- The original compliance integral of the assembled physical state over the physical interval. -/
def cost (l : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in 0..(2 * l), physicalState l u v x

/-- Native interval integration splits the actual physical compliance into the two original
local-cell integrals. -/
@[folklore]
theorem cost_split {l : ℝ} (hl : 0 < l) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 l)) (hv : ContinuousOn v (Icc 0 l))
    (hc : u l = v l) :
    cost l u v = (∫ x in 0..l, u x) + ∫ x in 0..l, v x := by
  have hf : Set.EqOn u (physicalState l u v) (uIoo 0 l) := by
    rw [uIoo_of_le hl.le]
    intro x hx
    simp [physicalState,hx.2.le]
  have hg : Set.EqOn (fun x ↦ v (2 * l - x)) (physicalState l u v) (uIoo l (2 * l)) := by
    rw [uIoo_of_le (by linarith : l ≤ 2 * l)]
    intro x hx
    exact (physical_eq_right hc hx.1.le).symm
  have hiu : IntervalIntegrable (physicalState l u v) volume 0 l :=
    (hu.intervalIntegrable_of_Icc hl.le).congr_uIoo hf
  have hvr : ContinuousOn (fun x ↦ v (2 * l - x)) (Icc l (2 * l)) := by
    apply hv.comp (by fun_prop)
    intro x hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hiv : IntervalIntegrable (physicalState l u v) volume l (2 * l) :=
    (hvr.intervalIntegrable_of_Icc (by linarith)).congr_uIoo hg
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals hiu hiv]
  have hleft : (∫ x in 0..l, physicalState l u v x) = ∫ x in 0..l, u x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl.le] at hx
    simp [physicalState,hx.2]
  have hright : (∫ x in l..(2 * l), physicalState l u v x) =
      ∫ x in l..(2 * l), v (2 * l - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : l ≤ 2 * l)] at hx
    exact physical_eq_right hc hx.1
  rw [hleft,hright,intervalIntegral.integral_comp_sub_left]
  congr 2 <;> ring

/-- Native calculus and the fundamental theorem compute the integral of the constructed local
state. -/
@[folklore]
theorem cellState_integral (l a p : ℝ) :
    (∫ x in 0..l, cellState l a p x) = l ^ 3 / (12 * a) + p * l / 2 := by
  let P : ℝ → ℝ := fun x ↦ l * x ^ 2 / (4 * a) - x ^ 3 / (6 * a) + p * x ^ 2 / (2 * l)
  have hd (x : ℝ) : HasDerivAt P (cellState l a p x) x := by
    convert! (((((hasDerivAt_id x).pow 2).const_mul l).div_const (4 * a)).sub
      (((hasDerivAt_id x).pow 3).div_const (6 * a))).add
      ((((hasDerivAt_id x).pow 2).const_mul p).div_const (2 * l)) using 1
    dsimp only [cellState,id_eq]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by unfold cellState; fun_prop : Continuous (cellState l a p)).intervalIntegrable 0 l)
  rw [hi]
  dsimp [P]
  by_cases hl : l = 0
  · simp [hl]
  · field_simp [hl]
    ring

/-- The original physical compliance of the constructed transmission state for the given
positive conductivities. -/
def compliance (l a b : ℝ) : ℝ :=
  cost l (cellState l a (interfaceValue l a b)) (cellState l b (interfaceValue l a b))

/-- Native integration computes the original physical compliance from positive original
conductivities and cell length. -/
@[main_result, folklore]
theorem compliance_formula {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    compliance l a b = l ^ 3 * (a + b) / (12 * a * b) + l ^ 3 / (a + b) := by
  rw [compliance,cost_split hl (by unfold cellState; fun_prop) (by unfold cellState; fun_prop)]
  · rw [cellState_integral,cellState_integral]
    dsimp [interfaceValue]
    field_simp [ha.ne', hb.ne', ne_of_gt (add_pos ha hb)]
    ring
  · rw [(cellState_boundary hl a _).right,(cellState_boundary hl b _).right]

/-- Every original transmission-feasible state has the computed physical compliance; comparison
includes all states in the declared classical admissible class. -/
@[folklore]
theorem cost_of_transmission {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v) :
    cost l u v = compliance l a b := by
  unfold cost compliance
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by positivity : 0 ≤ 2 * l)] at hx
  exact physical_state_unique hl ha hb huv hx


/-- The constant in the actual affine physical conductive flux derived from the original
transmission solution. -/
def fluxIntercept (l a b : ℝ) : ℝ := l / 2 + a * l / (a + b)

/-- The original transmission conditions imply that the actual physical conductive flux equals
the derived affine flux away from the interface. -/
@[folklore]
theorem physical_flux {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v)
    {x : ℝ} (hx : x ∈ Icc 0 (2 * l)) (hxl : x ≠ l) :
    conductivity l a b x * deriv (physicalState l u v) x = fluxIntercept l a b - x := by
  have hp := transmission_trace hl ha hb huv.1 huv.2.1 huv.2.2
  by_cases hleft : x < l
  · have he : physicalState l u v =ᶠ[nhds x] u := by
      filter_upwards [Iio_mem_nhds hleft] with z hz
      exact ite_eq_left (show z ≤ l from le_of_lt hz)
    have hd := ((huv.1.derivative x ⟨hx.1, hleft.le⟩).congr_of_eventuallyEq he).deriv
    rw [hd, boundary_derivative_formula hl ha huv.1 ⟨hx.1, hleft.le⟩, hp]
    simp only [conductivity, ite_eq_left hleft.le]
    dsimp [fluxIntercept]
    field_simp [ha.ne', hl.ne', ne_of_gt (add_pos ha hb)]
    ring
  · have hright : l < x := lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hxl)
    have hxv : 2 * l - x ∈ Icc 0 l := ⟨by linarith [hx.2], by linarith⟩
    have he : physicalState l u v =ᶠ[nhds x] (fun z ↦ v (2 * l - z)) := by
      filter_upwards [Ioi_mem_nhds hright] with z hz
      exact ite_eq_right (show ¬z ≤ l from not_le.mpr hz)
    have hcomp := (huv.2.1.derivative (2 * l - x) hxv).comp x
      ((hasDerivAt_const x (2 * l)).sub (hasDerivAt_id x))
    have hd := (hcomp.congr_of_eventuallyEq he).deriv
    rw [hd, boundary_derivative_formula hl hb huv.2.1 hxv, hp]
    simp only [conductivity, ite_eq_right (not_le.mpr hright)]
    dsimp [fluxIntercept]
    field_simp [hb.ne', hl.ne', ne_of_gt (add_pos ha hb)]
    ring

/-- Every original transmission-feasible physical state is continuous on its closed domain. -/
@[folklore]
theorem physical_continuous {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v) :
    ContinuousOn (physicalState l u v) (Icc 0 (2 * l)) :=
  (constructed_state_continuous hl a b).continuousOn.congr (physical_state_unique hl ha hb huv)

/-- Every original transmission-feasible physical state has the prescribed zero physical
endpoint values. -/
@[folklore]
theorem physical_boundary {l a b : ℝ} (hl : 0 < l)
    {u v : ℝ → ℝ} (huv : TransmissionState l a b u v) :
    physicalState l u v 0 = 0 ∧ physicalState l u v (2 * l) = 0 := by
  constructor
  · simp [physicalState, hl.le, huv.1.left]
  · rw [physical_eq_right (huv.2.1.right.symm) (by linarith), sub_self, huv.2.1.left]

/-- An arbitrary original classical Dirichlet test on the physical interval, with continuous
native first derivative and zero boundary values. -/
structure DirichletTest (l : ℝ) (ψ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn ψ (Icc 0 (2 * l))
  derivative_continuous : ContinuousOn (deriv ψ) (Icc 0 (2 * l))
  derivative : ∀ x ∈ Ioo 0 (2 * l), HasDerivAt ψ (deriv ψ x) x
  left : ψ 0 = 0
  right : ψ (2 * l) = 0

/-- Every original transmission-feasible physical state satisfies the actual divergence-form
weak Poisson identity for every declared Dirichlet test. The interface is handled using its
zero Lebesgue measure, and the identity follows from the derived physical flux and native
integration by parts. -/
@[main_result, folklore]
theorem weak_equation {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    {u v ψ : ℝ → ℝ} (huv : TransmissionState l a b u v) (hψ : DirichletTest l ψ) :
    (∫ x in 0..(2 * l), conductivity l a b x * deriv (physicalState l u v) x * deriv ψ x) =
      ∫ x in 0..(2 * l), ψ x := by
  have hl2 : 0 ≤ 2 * l := by positivity
  have he : (∫ x in 0..(2 * l), conductivity l a b x * deriv (physicalState l u v) x * deriv ψ x) =
      ∫ x in 0..(2 * l), (fluxIntercept l a b - x) * deriv ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne l] with x hxne hx
    rw [uIoc_of_le hl2] at hx
    rw [physical_flux hl ha hb huv ⟨hx.1.le, hx.2⟩ hxne]
  rw [he]
  have hc : ContinuousOn (fun x ↦ fluxIntercept l a b - x) (uIcc 0 (2 * l)) := by fun_prop
  have hp : ContinuousOn ψ (uIcc 0 (2 * l)) := by
    rw [uIcc_of_le hl2]
    exact hψ.continuous
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc hp
    (fun x _ ↦ (hasDerivAt_const x (fluxIntercept l a b)).sub (hasDerivAt_id x))
    (fun x hx ↦ hψ.derivative x (by simpa only [min_eq_left hl2, max_eq_right hl2] using hx))
    intervalIntegrable_const (hψ.derivative_continuous.intervalIntegrable_of_Icc hl2)
  simpa [hψ.left, hψ.right] using hparts

/-- The actual physical integral of a two-cell coefficient or density is the cell length times
the sum of its two values. -/
@[folklore]
theorem conductivity_integral {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    (∫ x in 0..(2 * l), conductivity l a b x) = l * (a + b) := by
  have heL : EqOn (fun _ : ℝ ↦ a) (conductivity l a b) (uIoo 0 l) := by
    rw [uIoo_of_le hl.le]
    intro x hx
    simp [conductivity, hx.2.le]
  have heR : EqOn (fun _ : ℝ ↦ b) (conductivity l a b) (uIoo l (2 * l)) := by
    rw [uIoo_of_le (by linarith : l ≤ 2 * l)]
    intro x hx
    simp [conductivity, not_le.mpr hx.1]
  have hiL := (intervalIntegrable_const (μ := volume) (c := a) (a := 0) (b := l)).congr_uIoo heL
  have hiR := (intervalIntegrable_const (μ := volume) (c := b) (a := l) (b := 2 * l)).congr_uIoo heR
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hL : (∫ x in 0..l, conductivity l a b x) = l * a := by
    calc
      _ = ∫ _ : ℝ in 0..l, a := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hl.le] at hx
        simp [conductivity, hx.2]
      _ = _ := by simp
  have hR : (∫ x in l..(2 * l), conductivity l a b x) = l * b := by
    calc
      _ = ∫ _ : ℝ in l..(2 * l), b := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne l] with x hxne hx
        rw [uIoc_of_le (by linarith : l ≤ 2 * l)] at hx
        simp [conductivity, not_le.mpr hx.1]
      _ = _ := by simp [show 2 * l - l = l by ring]
  rw [hL, hR]
  ring

/-- The original compliance is the actual Lebesgue integral over the open physical PDE domain. -/
@[folklore]
theorem cost_eq_domain_integral {l : ℝ} (hl : 0 ≤ l) (u v : ℝ → ℝ) :
    cost l u v = ∫ x in Ioo (0 : ℝ) (2 * l), physicalState l u v x := by
  simp only [cost, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * l),
    integral_Ioc_eq_integral_Ioo]


end OptimizationDynamics.MaterialDesign
