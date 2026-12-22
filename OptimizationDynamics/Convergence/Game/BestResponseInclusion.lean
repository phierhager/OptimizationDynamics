/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# General best-response differential inclusion existence (`11.01`)

For any finite normal-form game (and any finite-dimensional continuous game with compact convex
strategy sets and own-convex continuous losses), the best-response drift `x ↦ BR(x) - x` satisfies
the Marchaud conditions (`ODE.IsMarchaudMap`). Consequently there exists a global locally
absolutely continuous forward trajectory starting from any feasible strategy profile and remaining
forward-invariant in the strategy profiles for all `t ≥ 0`.

## Main results

* `Game.isMarchaudMap_best_response_velocity`: the mixed best-response velocity field
  `x ↦ BR(x) - x` is a Marchaud map.
* `Game.exists_best_response_inclusion_solution`: existence of a forward-invariant global solution
  of `x' ∈ BR(x) - x` starting from any `x₀ ∈ (mixedExtension ℓ).profiles`.
* `Game.isNashEquilibrium_iff_zero_mem_best_response_velocity`: stationary points of the
  best-response inclusion coincide with mixed Nash equilibria.
* `Game.exists_best_response_inclusion_solution_of_convex`: general continuous-game best-response
  inclusion existence on nonempty compact convex strategy sets in finite dimensions.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OptimizationDynamics.Game

section ForwardInvariance

private lemma integrableOn_exp_smul_sub_const_ae_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {γ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hAC : AbsolutelyContinuousOnInterval γ 0 t)
    (h0 : γ 0 ∈ K)
    (hvel : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ v, HasDerivAt γ v s ∧ γ s + v ∈ K) :
    γ t ∈ K := by
  by_contra hnot
  obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  let ψ : ℝ → ℝ := fun s ↦ Real.exp s * (u - f (γ s))
  have hexp_AC : AbsolutelyContinuousOnInterval Real.exp 0 t :=
    ((Real.contDiff_exp (n := 1)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
  have hf_AC : AbsolutelyContinuousOnInterval (fun s ↦ u - f (γ s)) 0 t :=
    ((contDiff_const (c := u)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval.sub
      (f.lipschitzWith.comp_absolutelyContinuousOnInterval hAC)
  have hψ_AC : AbsolutelyContinuousOnInterval ψ 0 t := hexp_AC.mul hf_AC
  have hψ0 : ψ 0 ≤ 0 := by
    simp only [ψ, Real.exp_zero, one_mul, sub_nonpos]
    exact (hfu (γ 0) h0).le
  have hderiv_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv ψ s ≤ 0 := by
    filter_upwards [hvel] with s hs
    obtain ⟨v, hd, hmem⟩ := hs
    have hcomp := f.hasFDerivAt.comp_hasDerivAt s hd
    have hfd : HasDerivAt (fun r ↦ u - f (γ r)) (-f v) s := hcomp.const_sub u
    have hprod : HasDerivAt ψ (Real.exp s * (u - f (γ s + v))) s := by
      have hraw := (Real.hasDerivAt_exp s).mul hfd
      have hval : Real.exp s * (u - f (γ s)) + Real.exp s * (-f v) =
          Real.exp s * (u - f (γ s + v)) := by
        rw [map_add]
        ring
      change HasDerivAt ψ _ s at hraw
      rwa [hval] at hraw
    rw [hprod.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
      (sub_nonpos.mpr (hfu _ hmem).le)
  have hψ_int : IntervalIntegrable (deriv ψ) volume 0 t :=
    hψ_AC.intervalIntegrable_deriv
  have hnonpos_int : ∫ s in (0 : ℝ)..t, deriv ψ s ≤ 0 := by
    calc ∫ s in (0 : ℝ)..t, deriv ψ s
        ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
          intervalIntegral.integral_mono_ae_restrict ht hψ_int intervalIntegrable_const
            hderiv_nonpos
      _ = 0 := by simp
  have hftc := hψ_AC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hnonpos_int
  have hψt_le : ψ t ≤ 0 := by
    have heq : ∫ s in Ioc 0 t, deriv ψ s = ψ t - ψ 0 := by
      simpa [intervalIntegral.integral_of_le ht] using hftc
    linarith
  have hu_le : u ≤ f (γ t) := by
    have := mul_nonpos_iff.mp hψt_le
    rcases this with ⟨_, hle⟩ | ⟨hexp_le, _⟩
    · linarith
    · exact absurd hexp_le (not_le_of_gt (Real.exp_pos t))
  exact absurd hu_le (not_le_of_gt hfp)

end ForwardInvariance

section MixedExtensionInclusion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma bestResponse_mixedExtension_convex (ℓ : ι → (∀ j, A j) → ℝ)
    (i : ι) (x : ∀ j, A j → ℝ) : Convex ℝ ((mixedExtension ℓ).bestResponse i x) := by
  classical
  intro p hp q hq α β hα hβ hab
  refine ⟨convex_simplex hp.1 hq.1 hα hβ hab, ?_⟩
  intro y hy
  change (mixedExtension ℓ).loss i (deviate x i (α • p + β • q)) ≤
    (mixedExtension ℓ).loss i (deviate x i y)
  have hlin : (mixedExtension ℓ).loss i (deviate x i (α • p + β • q)) =
      α * (mixedExtension ℓ).loss i (deviate x i p) +
        β * (mixedExtension ℓ).loss i (deviate x i q) := by
    change expectedLoss ℓ i (deviate x i (α • p + β • q)) =
      α * expectedLoss ℓ i (deviate x i p) + β * expectedLoss ℓ i (deviate x i q)
    simp only [expectedLoss_deviate_eq_sum_mul_lossVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  have hp_le : (mixedExtension ℓ).loss i (deviate x i p) ≤
      (mixedExtension ℓ).loss i (deviate x i y) := hp.2 hy
  have hq_le : (mixedExtension ℓ).loss i (deviate x i q) ≤
      (mixedExtension ℓ).loss i (deviate x i y) := hq.2 hy
  have hsum :
      α * (mixedExtension ℓ).loss i (deviate x i y) +
        β * (mixedExtension ℓ).loss i (deviate x i y) =
      (mixedExtension ℓ).loss i (deviate x i y) := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hp_le hα, mul_le_mul_of_nonneg_left hq_le hβ]

private lemma bestResponse_mixedExtension_closedGraph (ℓ : ι → (∀ j, A j) → ℝ) :
    IsClosed {p : (∀ i, A i → ℝ) × (∀ i, A i → ℝ) |
      p.2 ∈ bestResponseVelocity ℓ p.1} := by
  classical
  have heq : {p : (∀ i, A i → ℝ) × (∀ i, A i → ℝ) | p.2 ∈ bestResponseVelocity ℓ p.1} =
      ⋂ i : ι, ({p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) | p.1 i + p.2 i ∈ simplex (A i)} ∩
        ⋂ y ∈ simplex (A i), {p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) |
          expectedLoss ℓ i (deviate p.1 i (p.1 i + p.2 i)) ≤
            expectedLoss ℓ i (deviate p.1 i y)}) := by
    ext ⟨x, v⟩
    simp only [bestResponseVelocity, Set.mem_ofPred_eq, mem_iInter, mem_inter_iff, bestResponse,
      IsMinOn, IsMinFilter, Filter.eventually_principal, mixedExtension]
  rw [heq]
  refine isClosed_iInter fun i ↦
    IsClosed.inter ?_ (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_)
  · exact isClosed_simplex.preimage
      (((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd))
  · have hcont_lhs : Continuous (fun p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) ↦
        expectedLoss ℓ i (deviate p.1 i (p.1 i + p.2 i))) := by
      simp_rw [expectedLoss_deviate_eq_sum_mul_lossVector]
      refine continuous_finsetSum _ fun b _ ↦ ?_
      have h1 : Continuous (fun p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) ↦ p.1 i b + p.2 i b) := by
        fun_prop
      have h2 : Continuous (fun p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) ↦ lossVector ℓ i p.1 b) :=
        (continuous_lossVector ℓ i b).comp continuous_fst
      exact h1.mul h2
    have hcont_rhs : Continuous (fun p : (∀ j, A j → ℝ) × (∀ j, A j → ℝ) ↦
        expectedLoss ℓ i (deviate p.1 i y)) := by
      simp_rw [expectedLoss_deviate_eq_sum_mul_lossVector]
      exact continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ((continuous_lossVector ℓ i b).comp continuous_fst)
    exact isClosed_le hcont_lhs hcont_rhs

private lemma norm_le_one_of_mem_simplex {K : Type*} [Fintype K] {p : K → ℝ}
    (hp : p ∈ simplex K) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 a)]
  exact le_one_of_mem_simplex hp a

/-- **Mixed best-response velocity is a Marchaud map (`11.01`).**
For any finite normal-form game `ℓ`, the correspondence `x ↦ BR(x) - x` has nonempty compact
convex values, a closed graph, and global linear growth with constant `1`, so it defines an
`ODE.IsMarchaudMap`. This differs from [benaim2005] by working directly in the mixed
extension of arbitrary finite `n`-player normal-form games rather than matrix games. -/
@[main_result, cite benaim2005 "Section 2, Marchaud best-response differential inclusion"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := bestResponse) (mode := flowTracking)]
theorem isMarchaudMap_best_response_velocity [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) :
    ODE.IsMarchaudMap (bestResponseVelocity ℓ) := by
  classical
  refine ODE.isMarchaudMap_of_isClosed_graph (C := 1) ?_ ?_
    (bestResponse_mixedExtension_closedGraph ℓ) ?_
  · intro x
    have hbr : ∀ i, ∃ p, p ∈ (mixedExtension ℓ).bestResponse i x := fun i ↦ by
      refine bestResponse_nonempty (mixedExtension ℓ) isCompact_simplex
        ⟨Pi.single (Classical.arbitrary (A i)) 1, OptimizationDynamics.single_mem_simplex _⟩ ?_
      change ContinuousOn (fun p ↦ expectedLoss ℓ i (deviate x i p)) (simplex (A i))
      simp_rw [expectedLoss_deviate_eq_sum_mul_lossVector]
      exact (continuous_finsetSum _ fun b _ ↦
        (continuous_apply b).mul continuous_const).continuousOn
    choose p hp using hbr
    exact ⟨p - x, fun i ↦ by simpa using hp i⟩
  · intro x v hv w hw α β hα hβ hab i
    have hcomb : x i + (α • v + β • w) i = α • (x i + v i) + β • (x i + w i) := by
      ext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc x i b + (α * v i b + β * w i b)
          = (α + β) * x i b + (α * v i b + β * w i b) := by rw [hab, one_mul]
        _ = α * (x i b + v i b) + β * (x i b + w i b) := by ring
    rw [hcomb]
    exact bestResponse_mixedExtension_convex ℓ i x (hv i) (hw i) hα hβ hab
  · intro x v hv
    have hxv_norm : ‖x + v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
      norm_le_one_of_mem_simplex (hv i).1
    have hv_eq : v = (x + v) - x := by abel
    rw [hv_eq]
    calc ‖(x + v) - x‖ ≤ ‖x + v‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 1 + ‖x‖ := add_le_add_left hxv_norm _
      _ = ((1 : NNReal) : ℝ) * (1 + ‖x‖) := by simp

/-- **General best-response differential inclusion existence (`11.01`).**
Every finite normal-form game admits an actual global locally absolutely continuous trajectory
`γ : ℝ → ∀ i, A i → ℝ` starting at any mixed profile `x₀ ∈ (mixedExtension ℓ).profiles`,
remaining forward-invariant in `(mixedExtension ℓ).profiles` for all `t ≥ 0`, and solving
`γ' t ∈ BR(γ t) - γ t` almost everywhere on `Ici 0`. This differs from [benaim2005] by working in
the mixed extension of arbitrary finite `n`-player games and proving simplex invariance via an
exponential integrating factor. -/
@[main_result, cite benaim2005 "Proposition 2.1, existence of best-response inclusion solutions"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := bestResponse) (mode := flowTracking)]
theorem exists_best_response_inclusion_solution [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {x₀ : ∀ i, A i → ℝ}
    (hx₀ : x₀ ∈ (mixedExtension ℓ).profiles) :
    ∃ γ : ℝ → ∀ i, A i → ℝ,
      γ 0 = x₀ ∧
      (∀ t ≥ 0, γ t ∈ (mixedExtension ℓ).profiles) ∧
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0), ∃ v, HasDerivAt γ v t ∧ v ∈ bestResponseVelocity ℓ (γ t) := by
  obtain ⟨γ, hγ0, hAC, _, _, hvel⟩ :=
    (isMarchaudMap_best_response_velocity ℓ).exists_global_solution 0 x₀
  have hprof_closed : IsClosed ((mixedExtension ℓ).profiles) := by
    have heq : (mixedExtension ℓ).profiles = Set.pi Set.univ fun i ↦ simplex (A i) := by
      ext p; simp [mem_profiles_mixedExtension]
    rw [heq]
    exact isClosed_set_pi fun _ _ ↦ isClosed_simplex
  have hprof_conv : Convex ℝ ((mixedExtension ℓ).profiles) :=
    convex_pi fun _ _ ↦ convex_simplex
  refine ⟨γ, hγ0, fun t ht ↦ ?_, hAC, hvel⟩
  refine integrableOn_exp_smul_sub_const_ae_nonpos hprof_closed hprof_conv ht (hAC t ht)
    (hγ0.symm ▸ hx₀) ?_
  have hrestrict : volume.restrict (Icc 0 t) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  filter_upwards [ae_mono hrestrict hvel] with s ⟨v, hdv, hv_mem⟩
  exact ⟨v, hdv, (mem_profiles_mixedExtension ℓ).2 fun i ↦ (hv_mem i).1⟩

/-- Rest points of the best-response differential inclusion are exact mixed Nash equilibria. -/
@[main_result, folklore,
  convergence (problem := finiteNormalForm) (algorithm := bestResponse) (mode := lastIterate)]
theorem isNashEquilibrium_iff_zero_mem_best_response_velocity
    (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) :
    (mixedExtension ℓ).IsNashEquilibrium x ↔ (0 : ∀ i, A i → ℝ) ∈ bestResponseVelocity ℓ x := by
  rw [isNashEquilibrium_iff_mem_bestResponse]
  simp [bestResponseVelocity]

end MixedExtensionInclusion

section GeneralContinuousGameInclusion

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Best-response velocity `x ↦ BR(x) - x` for an arbitrary continuous game `G : Game ι E`. -/
def gameBestResponseVelocity (G : Game ι E) (x : ∀ i, E i) : Set (∀ i, E i) :=
  {v | ∀ i, x i + v i ∈ G.bestResponse i x}

omit [Fintype ι] in
private lemma continuous_deviate_apply {G_E : ι → Type*} [∀ i, TopologicalSpace (G_E i)]
    (i : ι) {α : Type*} [TopologicalSpace α] {f : α → ∀ j, G_E j} {g : α → G_E i}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ deviate (f a) i (g a)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    exact hg.congr fun a ↦ (deviate_same (f a) j (g a)).symm
  · exact ((continuous_apply j).comp hf).congr fun a ↦ (deviate_of_ne (f a) hj (g a)).symm

omit [Fintype ι] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private lemma bestResponse_closedGraph_of_continuous (G : Game ι E)
    (hclosed : ∀ i, IsClosed (G.strategies i)) (hcont : ∀ i, Continuous (G.loss i)) :
    IsClosed {p : (∀ i, E i) × (∀ i, E i) | p.2 ∈ gameBestResponseVelocity G p.1} := by
  have heq : {p : (∀ i, E i) × (∀ i, E i) | p.2 ∈ gameBestResponseVelocity G p.1} =
      ⋂ i : ι, ({p : (∀ j, E j) × (∀ j, E j) | p.1 i + p.2 i ∈ G.strategies i} ∩
        ⋂ y ∈ G.strategies i, {p : (∀ j, E j) × (∀ j, E j) |
          G.loss i (deviate p.1 i (p.1 i + p.2 i)) ≤ G.loss i (deviate p.1 i y)}) := by
    ext ⟨x, v⟩
    simp only [gameBestResponseVelocity, Set.mem_ofPred_eq, mem_iInter, mem_inter_iff, bestResponse,
      IsMinOn, IsMinFilter, Filter.eventually_principal]
  rw [heq]
  refine isClosed_iInter fun i ↦
    IsClosed.inter ?_ (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_)
  · exact (hclosed i).preimage
      (((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd))
  · have hsum_cont : Continuous (fun p : (∀ j, E j) × (∀ j, E j) ↦ p.1 i + p.2 i) :=
      ((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd)
    have hL : Continuous (fun p : (∀ j, E j) × (∀ j, E j) ↦
        G.loss i (deviate p.1 i (p.1 i + p.2 i))) :=
      (hcont i).comp (continuous_deviate_apply i continuous_fst hsum_cont)
    have hR : Continuous (fun p : (∀ j, E j) × (∀ j, E j) ↦ G.loss i (deviate p.1 i y)) :=
      (hcont i).comp (continuous_deviate_apply i continuous_fst continuous_const)
    exact isClosed_le hL hR

/-- **General continuous-game best-response inclusion existence (`11.01`).**
For any finite-dimensional continuous game `G` with nonempty compact convex strategy sets and
continuous own-convex losses, `gameBestResponseVelocity G` is a Marchaud map and admits a
forward-invariant global locally absolutely continuous trajectory starting from any
`x₀ ∈ G.profiles`, generalizing the finite-game inclusion of [benaim2005] to general continuous
compact convex strategy spaces. -/
@[main_result, cite benaim2005 "Proposition 2.1, continuous-game best-response inclusion"
  (relation := generalizes),
  convergence (problem := general) (algorithm := bestResponse) (mode := flowTracking)]
theorem exists_best_response_inclusion_solution_of_convex (G : Game ι E)
    (hcomp : ∀ i, IsCompact (G.strategies i)) (hne : ∀ i, (G.strategies i).Nonempty)
    (hconv : ∀ i, Convex ℝ (G.strategies i)) (hcont : ∀ i, Continuous (G.loss i))
    (hloss_conv : ∀ i x, ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate x i y)))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ G.profiles) :
    ∃ γ : ℝ → ∀ i, E i,
      γ 0 = x₀ ∧
      (∀ t ≥ 0, γ t ∈ G.profiles) ∧
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        ∃ v, HasDerivAt γ v t ∧ v ∈ gameBestResponseVelocity G (γ t) := by
  have hclosed : ∀ i, IsClosed (G.strategies i) := fun i ↦ (hcomp i).isClosed
  have hprof_comp : IsCompact G.profiles := isCompact_univ_pi hcomp
  obtain ⟨R, hR⟩ := hprof_comp.isBounded.subset_closedBall (0 : ∀ i, E i)
  let C : NNReal := ⟨max R 1, le_max_of_le_right zero_le_one⟩
  have hmarchaud : ODE.IsMarchaudMap (gameBestResponseVelocity G) := by
    refine ODE.isMarchaudMap_of_isClosed_graph (C := C) ?_ ?_
      (bestResponse_closedGraph_of_continuous G hclosed hcont) ?_
    · intro x
      have hbr : ∀ i, ∃ p, p ∈ G.bestResponse i x := fun i ↦
        bestResponse_nonempty G (hcomp i) (hne i)
          ((hcont i).comp (continuous_deviate_apply i continuous_const continuous_id)).continuousOn
      choose p hp using hbr
      exact ⟨p - x, fun i ↦ by simpa using hp i⟩
    · intro x v hv w hw α β hα hβ hab i
      have hcomb : x i + (α • v + β • w) i = α • (x i + v i) + β • (x i + w i) := by
        calc x i + (α • v i + β • w i)
            = (α + β) • x i + (α • v i + β • w i) := by rw [hab, one_smul]
          _ = α • (x i + v i) + β • (x i + w i) := by
              rw [add_smul, smul_add, smul_add]; abel
      rw [hcomb]
      refine ⟨hconv i (hv i).1 (hw i).1 hα hβ hab, fun y hy ↦ ?_⟩
      have hcv := (hloss_conv i x).2 (hv i).1 (hw i).1 hα hβ hab
      have h1 : G.loss i (deviate x i (x i + v i)) ≤ G.loss i (deviate x i y) := (hv i).2 hy
      have h2 : G.loss i (deviate x i (x i + w i)) ≤ G.loss i (deviate x i y) := (hw i).2 hy
      calc G.loss i (deviate x i (α • (x i + v i) + β • (x i + w i)))
          ≤ α * G.loss i (deviate x i (x i + v i)) +
              β * G.loss i (deviate x i (x i + w i)) := hcv
        _ ≤ α * G.loss i (deviate x i y) + β * G.loss i (deviate x i y) := by
              nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]
        _ = G.loss i (deviate x i y) := by
              calc α * G.loss i (deviate x i y) + β * G.loss i (deviate x i y)
                  = (α + β) * G.loss i (deviate x i y) := by ring
                _ = G.loss i (deviate x i y) := by rw [hab, one_mul]
    · intro x v hv
      have hmem : x + v ∈ G.profiles := fun i _ ↦ (hv i).1
      have hnorm : ‖x + v‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hR hmem
      have hv_eq : v = (x + v) - x := by abel
      rw [hv_eq]
      calc ‖(x + v) - x‖ ≤ ‖x + v‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R + ‖x‖ := add_le_add_left hnorm _
        _ ≤ (C : ℝ) * (1 + ‖x‖) := by
            have hC1 : (1 : ℝ) ≤ C := le_max_right R 1
            have hCR : R ≤ C := le_max_left R 1
            nlinarith [norm_nonneg x]
  obtain ⟨γ, hγ0, hAC, _, _, hvel⟩ := hmarchaud.exists_global_solution 0 x₀
  refine ⟨γ, hγ0, fun t ht ↦ ?_, hAC, hvel⟩
  refine integrableOn_exp_smul_sub_const_ae_nonpos hprof_comp.isClosed (convex_pi fun i _ ↦ hconv i)
    ht (hAC t ht) (hγ0.symm ▸ hx₀) ?_
  have hrestrict : volume.restrict (Icc 0 t) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  filter_upwards [ae_mono hrestrict hvel] with s ⟨v, hdv, hv_mem⟩
  exact ⟨v, hdv, fun i _ ↦ (hv_mem i).1⟩

end GeneralContinuousGameInclusion

end OptimizationDynamics.Game
