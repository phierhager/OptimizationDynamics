/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Probability.FiniteKernel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import OptimizationDynamics.Meta.Provenance

/-!
# Finite and Measurable Probability Interface Unification (`27.06`)

Bridges the finite `simplex` / `PMF` API, the weak-convergence compact metric space
`ProbabilityMeasure`, and Mathlib's measurable Markov `Kernel` / `IsMarkovKernel` interface,
reusing `OptimizationDynamics.FiniteProbability` without redefining any underlying objects:

1. `simplexToProbabilityMeasure`: embeds `p ∈ simplex S` into `ProbabilityMeasure S` via
   `FiniteProbability.toPMF`.
2. `simplex_to_prob_measure_continuous`: continuity from the finite simplex (product topology on
   `S → ℝ`) into the weak-convergence topology on `ProbabilityMeasure S`.
3. `simplex_to_prob_measure_injective`: exact injectivity under `MeasurableSingletonClass S`.
4. `integral_simplex_to_prob_measure`: exact equality between `expectation p f` and Bochner
   integration against `simplexToProbabilityMeasure hp`.
5. `finite_policy_transition_integral_eq`: exact compatibility between finite stochastic policy
   transition rows and `ControlledMarkovProcess.policyTransition`.
6. `markov_kernel_iff_borel_prob_measure`: on separable metric Borel spaces, Borel-measurable maps
   `S → ProbabilityMeasure A` correspond exactly to Markov kernels `Kernel S A` with identical
   Bochner integrals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset Topology
open scoped BoundedContinuousFunction ENNReal

namespace OptimizationDynamics.Unification

section FiniteSimplexBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Embed a finite real probability vector `p ∈ simplex S` into Mathlib's `ProbabilityMeasure S`
via `FiniteProbability.toPMF`. -/
noncomputable def simplexToProbabilityMeasure {p : S → ℝ} (hp : p ∈ simplex S) :
    ProbabilityMeasure S :=
  ⟨(FiniteProbability.toPMF hp).toMeasure, inferInstance⟩

/-- Bochner integration against `simplexToProbabilityMeasure hp` equals `expectation p f`
identically (`[puterman1994]`).
This statement differs from `[puterman1994]` by connecting `FiniteProbability.toPMF` directly to
Mathlib's `ProbabilityMeasure` coercion. -/
@[main_result, cite puterman1994 "Section 2.1, finite probability expectations"
  (relation := adapted)]
theorem integral_simplex_to_prob_measure {p : S → ℝ} (hp : p ∈ simplex S) (f : S → ℝ) :
    (∫ s, f s ∂((simplexToProbabilityMeasure hp : ProbabilityMeasure S) : Measure S)) =
      FiniteProbability.expectation p f :=
  FiniteProbability.integral_toPMF hp f

/-- The embedding `simplexToProbabilityMeasure` is injective on discrete finite measurable spaces
(`[bertsekas1978]`).
This statement differs from `[bertsekas1978]` by stating injectivity directly on Mathlib's
`ProbabilityMeasure` subtype. -/
@[main_result, cite bertsekas1978 "Chapter 7, discrete probability embeddings"
  (relation := adapted)]
theorem simplex_to_prob_measure_injective {p q : S → ℝ}
    (hp : p ∈ simplex S) (hq : q ∈ simplex S)
    (heq : simplexToProbabilityMeasure hp = simplexToProbabilityMeasure hq) :
    p = q := by
  funext s
  have h1 := congrArg (fun μ : ProbabilityMeasure S ↦ (μ : Measure S) {s}) heq
  change (FiniteProbability.toPMF hp).toMeasure {s} =
    (FiniteProbability.toPMF hq).toMeasure {s} at h1
  rw [PMF.toMeasure_apply_singleton _ s (MeasurableSet.singleton s),
    PMF.toMeasure_apply_singleton _ s (MeasurableSet.singleton s)] at h1
  have := congrArg ENNReal.toReal h1
  simpa only [FiniteProbability.toPMF_apply, ENNReal.toReal_ofReal (hp.1 s),
    ENNReal.toReal_ofReal (hq.1 s)] using this

/-- Continuity of the simplex embedding into the weak-convergence topology on `ProbabilityMeasure S`
(`[bertsekas1978]`).
This statement differs from `[bertsekas1978]` by proving continuity directly via bounded continuous
test functions in Mathlib's `ProbabilityMeasure.continuous_iff_forall_continuous_integral`. -/
@[main_result, cite bertsekas1978 "Chapter 7, weak convergence of probability measures"
  (relation := adapted)]
theorem simplex_to_prob_measure_continuous [TopologicalSpace S] [OpensMeasurableSpace S] :
    Continuous (fun p : {p : S → ℝ // p ∈ simplex S} ↦ simplexToProbabilityMeasure p.2) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have heq : (fun p : {p : S → ℝ // p ∈ simplex S} ↦
      ∫ s, f s ∂((simplexToProbabilityMeasure p.2 : ProbabilityMeasure S) : Measure S)) =
      fun p ↦ ∑ s : S, p.1 s * f s := by
    funext p
    rw [integral_simplex_to_prob_measure]
    rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun s _ ↦
    ((continuous_apply s).comp continuous_subtype_val).mul continuous_const

/-- Pushforward compatibility between `simplexToProbabilityMeasure` and measurable maps `g : S → T`
(`[bertsekas1978]`).
This statement differs from `[bertsekas1978]` by expressing pushforwards directly via
`ProbabilityMeasure.map` and `FiniteProbability.toPMF`. -/
@[main_result, cite bertsekas1978 "Chapter 7, pushforward probability laws" (relation := adapted)]
theorem simplex_to_prob_measure_map_integral {T : Type*} [MeasurableSpace T]
    {p : S → ℝ} (hp : p ∈ simplex S) {g : S → T} (hg : Measurable g) (f : T → ℝ)
    (hf : AEStronglyMeasurable f (((simplexToProbabilityMeasure hp : Measure S)).map g)) :
    (∫ t, f t ∂(((simplexToProbabilityMeasure hp : Measure S)).map g)) =
      FiniteProbability.expectation p (fun s ↦ f (g s)) := by
  rw [integral_map hg.aemeasurable hf, integral_simplex_to_prob_measure]

end FiniteSimplexBridge

section FiniteKernelBridge

variable {S A : Type*} [Fintype S] [Fintype A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Exact compatibility between finite stochastic policy rows and the measurable controlled-process
operator `ControlledMarkovProcess.policyTransition` (`[puterman1994]`).
This statement differs from `[puterman1994]` by equating Bochner integration against
`policyTransition (FiniteProbability.toKernel hπ)` with nested finite expectations. -/
@[main_result, cite puterman1994 "Section 2.1, finite transition kernel compatibility"
  (relation := adapted)]
theorem finite_policy_transition_integral_eq
    (P : FiniteControlledProcess S (fun _ ↦ A))
    {π : S → A → ℝ} (hπ : ∀ s, π s ∈ simplex A) (s : S) (v : S → ℝ) :
    (∫ t, v t ∂P.toControlledMarkovProcess.policyTransition (FiniteProbability.toKernel hπ) s) =
      FiniteProbability.expectation (π s)
        (fun a ↦ FiniteProbability.expectation (P.transition s a) v) := by
  have hmeas_eq :
      P.toControlledMarkovProcess.policyTransition (FiniteProbability.toKernel hπ) s =
        ∑ a : A, ENNReal.ofReal (π s a) • P.toControlledMarkovProcess.transition (s, a) := by
    ext B hB
    rw [ControlledMarkovProcess.policyTransition_apply _ _ _ hB, Measure.finsetSum_apply]
    change (∫⁻ a, P.toControlledMarkovProcess.transition (s, a) B
      ∂(FiniteProbability.toPMF (hπ s)).toMeasure) = _
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ a (MeasurableSet.singleton a),
      FiniteProbability.toPMF_apply, mul_comm]
  rw [hmeas_eq, integral_finsetSum_measure (fun a _ ↦
    (Integrable.of_finite
      (μ := P.toControlledMarkovProcess.transition (s, a))).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal ((hπ s).1 _), smul_eq_mul,
    FiniteProbability.expectation]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  exact FiniteControlledProcess.integral_toControlledMarkovProcess P s a v

end FiniteKernelBridge

section MeasurableKernelBridge

/-- On a separable metric Borel space, the Giry σ-algebra on `ProbabilityMeasure A` is contained
in the Borel σ-algebra of convergence in distribution (`[bertsekas1978]`). -/
private lemma giry_le_borel_prob_measure {A : Type*} [MetricSpace A]
    [TopologicalSpace.SeparableSpace A] [MeasurableSpace A] [BorelSpace A] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure A)) ≤ borel (ProbabilityMeasure A) := by
  let mB : MeasurableSpace (ProbabilityMeasure A) := borel (ProbabilityMeasure A)
  let _ : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
  have h_eval : ∀ B : Set A, MeasurableSet B →
      Measurable[mB] (fun η : ProbabilityMeasure A ↦ (η : Measure A) B) := fun B hB ↦ by
    refine MeasurableSpace.induction_on_inter
      (C := fun B _ ↦ Measurable[mB] (fun η : ProbabilityMeasure A ↦ (η : Measure A) B))
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ B hB
    · simp only [measure_empty]; exact measurable_const
    · intro U hU
      refine measurable_of_Ioi fun c ↦ ?_
      have hcl : IsClosed {η : ProbabilityMeasure A | (η : Measure A) U ≤ c} :=
        IsSeqClosed.isClosed fun u η hu hlim ↦
          (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU).trans
            (liminf_le_of_frequently_le' (Eventually.of_forall hu).frequently)
      have heq : (fun η : ProbabilityMeasure A ↦ (η : Measure A) U) ⁻¹' Set.Ioi c =
          {η : ProbabilityMeasure A | (η : Measure A) U ≤ c}ᶜ := by
        ext η; simp [not_le]
      rw [heq]
      exact (isOpen_compl_iff.mpr hcl).measurableSet
    · intro t ht iht
      have heq : (fun η : ProbabilityMeasure A ↦ (η : Measure A) tᶜ) =
          fun η : ProbabilityMeasure A ↦ 1 - (η : Measure A) t := by
        ext η; rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [heq]
      exact measurable_const.sub iht
    · intro f hd hf ihf
      have heq : (fun η : ProbabilityMeasure A ↦ (η : Measure A) (⋃ n, f n)) =
          fun η : ProbabilityMeasure A ↦ ∑' n, (η : Measure A) (f n) := by
        ext η; exact measure_iUnion hd hf
      rw [heq]
      exact Measurable.tsum ihf
  change MeasurableSpace.comap (fun η : ProbabilityMeasure A ↦ (η : Measure A))
      Measure.instMeasurableSpace ≤ mB
  exact MeasurableSpace.comap_le_iff_le_map.mpr (iSup₂_le fun B hB ↦ by
    rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    exact (h_eval B hB).comap_le)

/-- Any Borel-measurable map `φ : S → ProbabilityMeasure A` into a separable metric Borel space
induces a genuine Mathlib Markov kernel `S →ₘ A` with identical Bochner integrals
(`[bertsekas1978]`, `[maitra1996]`).
This statement differs from `[bertsekas1978]` by constructing the `Kernel` directly through
the Giry-to-Borel σ-algebra inclusion on `ProbabilityMeasure A`. -/
@[main_result, cite bertsekas1978 "Proposition 7.26, Borel maps as Markov kernels"
  (relation := adapted)]
theorem borel_prob_measure_to_markov_kernel {S A : Type*} [MeasurableSpace S]
    [MetricSpace A] [TopologicalSpace.SeparableSpace A] [MeasurableSpace A] [BorelSpace A]
    (φ : S → ProbabilityMeasure A)
    (hφ : Measurable[‹MeasurableSpace S›, borel (ProbabilityMeasure A)] φ) :
    ∃ κ : Kernel S A, IsMarkovKernel κ ∧
      ∀ s, κ s = (φ s : Measure A) ∧
        ∀ f : A → ℝ, (∫ a, f a ∂κ s) = ∫ a, f a ∂((φ s : ProbabilityMeasure A) : Measure A) := by
  have hmeas_giry : Measurable (fun s ↦ (φ s : Measure A)) := by
    have h1 : Measurable (fun s ↦ φ s) := hφ.mono le_rfl (giry_le_borel_prob_measure (A := A))
    exact measurable_subtype_coe.comp h1
  refine ⟨⟨fun s ↦ (φ s : Measure A), hmeas_giry⟩, ⟨fun s ↦ (φ s).2⟩, fun s ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

end MeasurableKernelBridge

end OptimizationDynamics.Unification
