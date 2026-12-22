/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Game.Transport.MeasureVI
import OptimizationDynamics.VI.TopologicalExistence
import OptimizationDynamics.Foundations.Probability.Kernel.WeakContinuity
import OptimizationDynamics.Meta.Provenance

/-!
# General native probability variational inequalities

Native probabilities are embedded by all their original continuous test-function
integrals into a real product space. Native weak compactness and actual native
mixtures give a compact convex range. The proved topological Ky Fan VI theorem
constructs a solution for every original weak-to-uniform continuous state-cost
field. Original native integrals identify every competitor pairing. No finite
features, potential or monotonicity assumption is used for existence.

Original continuous interaction kernels derive the required field continuity
through native parametric integration and continuous currying. Native Dirac
competitors derive pointwise and almost-everywhere minimum-cost conditions.
Strict native measure monotonicity gives full-law uniqueness.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Topology
namespace OptimizationDynamics.MeasureVI

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private abbrev E (X : Type*) [TopologicalSpace X] := C(X, ℝ) → ℝ
private def coords (μ : ProbabilityMeasure X) : E X := fun f ↦ ∫ x, f x ∂(μ : Measure X)

private theorem coords_continuous : Continuous (coords (X := X)) :=
  continuous_pi fun f ↦ ProbabilityMeasure.continuous_integral_continuousMap f

omit [CompactSpace X] in
private theorem coords_injective : Function.Injective (coords (X := X)) := by
  intro μ ν h
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact congrFun h (⟨f, f.continuous⟩ : C(X, ℝ))

private theorem coords_embedding : Topology.IsEmbedding (coords (X := X)) :=
  (coords_continuous.isClosedEmbedding coords_injective).isEmbedding

private theorem convex_range_coords : Convex ℝ (range (coords (X := X))) := by
  rintro v ⟨μ, rfl⟩ w ⟨ν, rfl⟩ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  refine ⟨mixture μ ν b ⟨hb, hb1⟩, ?_⟩
  funext f
  change (∫ x, f x ∂(mixture μ ν b _ : Measure X)) =
    a * (∫ x, f x ∂(μ : Measure X)) + b * ∫ x, f x ∂(ν : Measure X)
  rw [integral_mixture f μ ν b ⟨hb, hb1⟩]
  have ha' : 1 - b = a := by linarith
  rw [ha']

private theorem compact_range_coords : IsCompact (range (coords (X := X))) :=
  isCompact_range coords_continuous

private def coordsHomeo : ProbabilityMeasure X ≃ₜ range (coords (X := X)) :=
  coords_embedding.toHomeomorph

private theorem integral_coordsHomeo_symm (v : range (coords (X := X))) (f : C(X, ℝ)) :
    (∫ x, f x ∂(coordsHomeo.symm v : Measure X)) = v.1 f := by
  have h := congrArg Subtype.val (coordsHomeo.apply_symm_apply v)
  exact congrFun h f

private def decode (o : X) (v : E X) : ProbabilityMeasure X := by
  let : Nonempty (ProbabilityMeasure X) := ⟨⟨Measure.dirac o, inferInstance⟩⟩
  exact Classical.epsilon (fun μ ↦ coords μ = v)

omit [CompactSpace X] [BorelSpace X] in
private theorem decode_coords (o : X) (v : E X) (hv : v ∈ range (coords (X := X))) :
    coords (decode o v) = v := by
  unfold decode
  exact Classical.epsilon_spec hv

private theorem decode_range (o : X) (v : range (coords (X := X))) :
    decode o v.1 = coordsHomeo.symm v := by
  apply coords_injective
  have hh := congrArg Subtype.val (coordsHomeo.apply_symm_apply v)
  change coords (coordsHomeo.symm v) = v.1 at hh
  exact (decode_coords o v.1 v.property).trans hh.symm

private theorem decode_continuous (o : X) :
    Continuous (fun v : range (coords (X := X)) ↦ decode o v.1) := by
  simpa only [decode_range] using (coordsHomeo (X := X)).symm.continuous

private theorem integral_decode (o : X) (v : range (coords (X := X))) (f : C(X, ℝ)) :
    (∫ x, f x ∂(decode o v.1 : Measure X)) = v.1 f := by
  rw [decode_range]
  exact integral_coordsHomeo_symm v f

private theorem exists_general_vi (o : X) (F : ProbabilityMeasure X → C(X, ℝ))
    (hF : Continuous F) : ∃ μ : ProbabilityMeasure X, ∀ ν : ProbabilityMeasure X,
      (∫ x, F μ x ∂(μ : Measure X)) ≤ ∫ x, F μ x ∂(ν : Measure X) := by
  let G (v : E X) : Module.Dual ℝ (E X) := LinearMap.proj (F (decode o v))
  have hne : (range (coords (X := X))).Nonempty :=
    ⟨coords ⟨Measure.dirac o, inferInstance⟩, mem_range_self _⟩
  have hp := decode_continuous o
  have hjoint : Continuous (fun z : range (coords (X := X)) × X ↦
      F (decode o z.1.1) z.2) := by
    exact ((hF.comp hp).comp continuous_fst).eval continuous_snd
  have hl : ∀ y ∈ range (coords (X := X)),
      ContinuousOn (fun v ↦ G v (v - y)) (range (coords (X := X))) := by
    rintro _ ⟨ν, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 := ProbabilityTheory.continuous_integral_of_continuous_probabilityMeasure hp hjoint
    have h2 := ProbabilityTheory.continuous_integral_of_continuous_probabilityMeasure
      (μ := fun _ : range (coords (X := X)) ↦ ν) continuous_const hjoint
    convert h1.sub h2 using 1
    funext v
    change v.1 (F (decode o v.1)) - (∫ x, F (decode o v.1) x ∂(ν : Measure X)) =
      (∫ x, F (decode o v.1) x ∂(decode o v.1 : Measure X)) -
        ∫ x, F (decode o v.1) x ∂(ν : Measure X)
    rw [integral_decode o v]
  obtain ⟨v, hv, hvi⟩ := OptimizationDynamics.VI.exists_linearPairing_vi_of_continuousOn
    convex_range_coords compact_range_coords hne hl
  let μ := decode o v
  refine ⟨μ, fun ν ↦ ?_⟩
  have h := hvi (coords ν) (mem_range_self ν)
  change 0 ≤ (∫ x, F μ x ∂(ν : Measure X)) - v (F μ) at h
  have he := integral_decode o ⟨v, hv⟩ (F μ)
  change (∫ x, F μ x ∂(μ : Measure X)) = v (F μ) at he
  rw [he]
  exact sub_nonneg.mp h

/-- The original native probability variational inequality for a continuous state field
depending on the entire population law. Every original native probability is a competitor. -/
def IsFieldSolution (F : ProbabilityMeasure X → C(X, ℝ)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ν : ProbabilityMeasure X,
    (∫ x, F μ x ∂(μ : Measure X)) ≤ ∫ x, F μ x ∂(ν : Measure X)

private def kernelJoint (V : C(X, ℝ)) (k : C(X × X, ℝ)) (z : ProbabilityMeasure X × X) : ℝ :=
  V z.2 + ∫ y, k (z.2, y) ∂(z.1 : Measure X)

private theorem continuous_kernelJoint (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    Continuous (kernelJoint V k) := by
  apply (V.continuous.comp continuous_snd).add
  exact ProbabilityTheory.continuous_integral_of_continuous_probabilityMeasure continuous_fst
    (k.continuous.comp (continuous_fst.snd.prodMk continuous_snd))

/-- The original continuous state potential plus the actual native interaction integral against
the current population. Continuity in the native weak law is constructed from the original
continuous kernel. -/
def kernelField (V : C(X, ℝ)) (k : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  ⟨fun x ↦ V x + ∫ y, k (x, y) ∂(μ : Measure X), by
    change Continuous (fun x ↦ kernelJoint V k (μ, x))
    exact (continuous_kernelJoint V k).comp (continuous_const.prodMk continuous_id)⟩

/-- Original continuous kernel and potential data derive continuity from native weak
probabilities into the uniform topology of continuous state costs. No field-continuity
certificate is supplied. -/
@[folklore]
theorem continuous_kernelField (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    Continuous (kernelField V k) :=
  (ContinuousMap.curry ⟨kernelJoint V k, continuous_kernelJoint V k⟩).continuous

/-- The constructed field is exactly the original state potential plus the original native
interaction integral. -/
@[folklore]
theorem kernelField_apply (V : C(X, ℝ)) (k : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) (x : X) :
    kernelField V k μ x = V x + ∫ y, k (x, y) ∂(μ : Measure X) := rfl

private theorem integrable_continuous (f : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    Integrable f (μ : Measure X) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

/-- The original native field VI is equivalent to a pointwise global lower bound by the
candidate expected cost. Native Dirac competitors derive necessity. -/
@[folklore]
theorem isFieldSolution_iff_pointwise (F : ProbabilityMeasure X → C(X, ℝ))
    (μ : ProbabilityMeasure X) : IsFieldSolution F μ ↔
      ∀ x, (∫ y, F μ y ∂(μ : Measure X)) ≤ F μ x := by
  constructor
  · intro h x
    have hh := h (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X)
    change _ ≤ ∫ y, F μ y ∂Measure.dirac x at hh
    rw [integral_dirac] at hh
    exact hh
  · intro h ν
    have hi := integral_mono (integrable_const (∫ y, F μ y ∂(μ : Measure X)))
      (integrable_continuous (F μ) ν) h
    simpa using hi

/-- An original native field VI solution attains its minimum state-cost level almost everywhere
under its own law. Integrability and the zero integral are derived. -/
@[folklore]
theorem field_solution_ae_eq (F : ProbabilityMeasure X → C(X, ℝ))
    (μ : ProbabilityMeasure X) (h : IsFieldSolution F μ) :
    ∀ᵐ x ∂(μ : Measure X), F μ x = ∫ y, F μ y ∂(μ : Measure X) := by
  let c := ∫ y, F μ y ∂(μ : Measure X)
  have hp := (isFieldSolution_iff_pointwise F μ).mp h
  have hz : (∫ x, (F μ x - c) ∂(μ : Measure X)) = 0 := by
    rw [integral_sub (integrable_continuous (F μ) μ) (integrable_const c)]
    simp [c]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hp x))
    ((integrable_continuous (F μ) μ).sub (integrable_const c))).mp hz
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

/-- Strict monotonicity of the actual native measure pairing gives equality of the full
original probability laws of any two VI solutions. No finite-feature representation is
required. -/
@[folklore]
theorem field_solution_unique (F : ProbabilityMeasure X → C(X, ℝ))
    (hstrict : ∀ μ ν : ProbabilityMeasure X, μ ≠ ν →
      (∫ x, (F μ x - F ν x) ∂(ν : Measure X)) <
        ∫ x, (F μ x - F ν x) ∂(μ : Measure X))
    {μ ν : ProbabilityMeasure X} (hμ : IsFieldSolution F μ) (hν : IsFieldSolution F ν) :
    μ = ν := by
  by_contra hne
  have hs := hstrict μ ν hne
  rw [integral_sub (integrable_continuous (F μ) ν) (integrable_continuous (F ν) ν),
    integral_sub (integrable_continuous (F μ) μ) (integrable_continuous (F ν) μ)] at hs
  have h1 := hμ ν
  have h2 := hν μ
  linarith

/-- The solution expected state cost is attained at an actual original state and is a global
minimum of the frozen original field. The native probability and proved almost-everywhere
identity derive a witness. -/
@[folklore]
theorem field_solution_minimum_level (F : ProbabilityMeasure X → C(X, ℝ))
    (μ : ProbabilityMeasure X) (h : IsFieldSolution F μ) :
    ∃ x : X, F μ x = (∫ y, F μ y ∂(μ : Measure X)) ∧ ∀ y, F μ x ≤ F μ y := by
  obtain ⟨x, hx⟩ := (field_solution_ae_eq F μ h).exists
  refine ⟨x, hx, fun y ↦ ?_⟩
  rw [hx]
  exact (isFieldSolution_iff_pointwise F μ).mp h y

/-- **Constructed general native probability VI.** Every original weak-to-uniform continuous
state-cost field on a nonempty compact metric Borel state space has an actual native
probability VI solution against every original native competitor. No potential, finite-
feature representation, monotonicity, minimizer or VI certificate is supplied. -/
@[main_result, folklore]
theorem exists_field_solution [Nonempty X] (F : ProbabilityMeasure X → C(X, ℝ))
    (hF : Continuous F) : ∃ μ : ProbabilityMeasure X, IsFieldSolution F μ :=
  exists_general_vi (Classical.choice inferInstance) F hF

/-- **Unique native probability VI under strict measure monotonicity.** Original field
continuity constructs a solution; strict monotonicity of its actual native pairing proves
full-law uniqueness. -/
@[main_result, folklore]
theorem existsUnique_field_solution [Nonempty X] (F : ProbabilityMeasure X → C(X, ℝ))
    (hF : Continuous F)
    (hstrict : ∀ μ ν : ProbabilityMeasure X, μ ≠ ν →
      (∫ x, (F μ x - F ν x) ∂(ν : Measure X)) <
        ∫ x, (F μ x - F ν x) ∂(μ : Measure X)) :
    ∃! μ : ProbabilityMeasure X, IsFieldSolution F μ := by
  obtain ⟨μ, hμ⟩ := exists_field_solution F hF
  exact ⟨μ, hμ, fun ν hν ↦ field_solution_unique F hstrict hν hμ⟩

/-- **Constructed original continuous-kernel probability VI.** Original continuous state
potential and interaction kernel on a nonempty compact metric Borel state space construct a
native VI solution against every native probability. Weak-to-uniform field continuity and
all integrability are derived; no kernel symmetry, monotonicity, potential representation
or optimizer is supplied. -/
@[main_result, folklore]
theorem exists_kernel_solution [Nonempty X] (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    ∃ μ : ProbabilityMeasure X, IsFieldSolution (kernelField V k) μ :=
  exists_field_solution (kernelField V k) (continuous_kernelField V k)

end OptimizationDynamics.MeasureVI
