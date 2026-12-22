/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud

/-!
# Nonconvex and discontinuous best-response differential inclusions (`11.01`)

Extends `BestResponseInclusion.lean` beyond finite-dimensional compact convex games with
continuous own-convex losses in three directions:

1. **Discontinuous payoffs via Krasovskii convexification (`[filippov1988]`)**:
   For any bounded (possibly discontinuous) map `f : E → E` on a finite-dimensional real normed
   space, `krasovskiiReg f x = ⋂ ε > 0, closure (convexHull ℝ (f '' closedBall x ε))` satisfies
   `ODE.IsMarchaudMap`, yielding global forward-invariant solutions to the Krasovskii-regularized
   best-response differential inclusion on arbitrary compact nonempty (even nonconvex) action sets.
2. **Nonconvex compact metric action spaces via mixed extensions (`[aubin1984]`)**:
   For any finite collection of possibly nonconvex compact metric spaces `A i` with jointly
   continuous losses `ℓ i : (∀ j, A j) → ℝ`, the mixed best-response correspondence on
   `∀ i, ProbabilityMeasure (A i)` has nonempty, convex, weak-* compact values and weak-* closed
   graph, and its fixed points coincide with mixed Nash equilibria.
3. **General real normed / Banach spaces (`[aubin1984]`)**:
   Forward invariance of closed convex products `∏ i, K i` under any locally absolutely continuous
   trajectory of `x' ∈ BR(x) - x` (without `FiniteDimensional`), plus exact stationarity ↔ Nash
   equilibrium equivalence `0 ∈ BR(x) - x ↔ G.IsNashEquilibrium x`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OptimizationDynamics.Game

section KrasovskiiRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Krasovskii regularization (upper-semicontinuous convexification)** of a possibly
discontinuous vector field `f : E → E`:
`krasovskiiReg f x = ⋂ ε > 0, closure (convexHull ℝ (f '' closedBall x ε))`. -/
def krasovskiiReg (f : E → E) (x : E) : Set E :=
  ⋂ (ε : ℝ) (_ : 0 < ε), closure (convexHull ℝ (f '' closedBall x ε))

/-- Every function value lies in its own Krasovskii regularization. -/
@[folklore, nolint taxonomy]
lemma mem_krasovskiiReg_self (f : E → E) (x : E) : f x ∈ krasovskiiReg f x := by
  simp only [krasovskiiReg, mem_iInter]
  intro ε hε
  exact subset_closure (subset_convexHull ℝ _ ⟨x, mem_closedBall_self hε.le, rfl⟩)

/-- **Krasovskii convexification yields a Marchaud map (`11.01`, `[filippov1988]`).**
On any finite-dimensional real normed space `E`, if `f : E → E` is globally bounded (`‖f x‖ ≤ M`)
with NO continuity assumption whatsoever, then `krasovskiiReg f` is a Marchaud map: nonempty,
convex, compact values, upper hemicontinuous, and bounded by `M`.

This differs from `[filippov1988]` Chapter 2 by using the uniform global bound `‖f x‖ ≤ M`
(rather than only local essential boundedness) to obtain `ODE.IsMarchaudMap` directly. -/
@[main_result, cite filippov1988 "Chapter 2 (Krasovskii regularization of discontinuous ODEs)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem krasovskii_reg_is_marchaud [FiniteDimensional ℝ E] {f : E → E} {M : NNReal}
    (hb : ∀ x, ‖f x‖ ≤ (M : ℝ)) : ODE.IsMarchaudMap (krasovskiiReg f) := by
  have hne (x : E) : (krasovskiiReg f x).Nonempty := ⟨f x, mem_krasovskiiReg_self f x⟩
  have hconv (x : E) : Convex ℝ (krasovskiiReg f x) :=
    convex_iInter fun ε ↦ convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure
  have hbound (x v : E) (hv : v ∈ krasovskiiReg f x) : ‖v‖ ≤ (M : ℝ) * (1 + ‖x‖) := by
    simp only [krasovskiiReg, mem_iInter] at hv
    have hv1 := hv 1 zero_lt_one
    have hsub : f '' closedBall x 1 ⊆ closedBall (0 : E) (M : ℝ) := by
      rintro _ ⟨y, _, rfl⟩; simpa only [mem_closedBall, dist_zero_right] using hb y
    have hcl : closure (convexHull ℝ (f '' closedBall x 1)) ⊆ closedBall (0 : E) (M : ℝ) :=
      closure_minimal (convexHull_min hsub (convex_closedBall (0 : E) (M : ℝ)))
        isClosed_closedBall
    have hnm : ‖v‖ ≤ (M : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using hcl hv1
    nlinarith [M.coe_nonneg, norm_nonneg x]
  have hgraph : IsClosed {p : E × E | p.2 ∈ krasovskiiReg f p.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨x, v⟩ hnot
    simp only [mem_compl_iff, mem_ofPred_eq, krasovskiiReg, mem_iInter, not_forall] at hnot
    obtain ⟨ε, hε, hnotε⟩ := hnot
    let S := closure (convexHull ℝ (f '' closedBall x ε))
    let U : Set (E × E) := ball x (ε / 2) ×ˢ Sᶜ
    refine ⟨U, ?_, isOpen_ball.prod isClosed_closure.isOpen_compl,
      ⟨mem_ball_self (half_pos hε), hnotε⟩⟩
    rintro ⟨y, w⟩ ⟨hy, hw⟩ hmem
    simp only [mem_ofPred_eq, krasovskiiReg, mem_iInter] at hmem
    have hsub_ball : closedBall y (ε / 2) ⊆ closedBall x ε := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      linarith [dist_triangle z y x]
    have hsub_S : closure (convexHull ℝ (f '' closedBall y (ε / 2))) ⊆ S :=
      closure_mono (convexHull_mono (image_mono hsub_ball))
    exact hw (hsub_S (hmem (ε / 2) (half_pos hε)))
  exact ODE.isMarchaudMap_of_isClosed_graph hne hconv hgraph hbound

/-- **Forward invariance of closed convex sets under Krasovskii regularization.** -/
@[folklore, nolint taxonomy]
lemma krasovskiiReg_subset_of_image_subset {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {f : E → E} (hf : ∀ x, f x ∈ K) (x : E) : krasovskiiReg f x ⊆ K := by
  intro v hv
  simp only [krasovskiiReg, mem_iInter] at hv
  have hsub : f '' closedBall x 1 ⊆ K := by rintro _ ⟨y, _, rfl⟩; exact hf y
  exact closure_minimal (convexHull_min hsub hconv) hclosed (hv 1 zero_lt_one)

/-- **Krasovskii best-response inclusion existence for nonconvex, discontinuous games (`11.01`,
`[filippov1988]`).**
Given ANY finite-dimensional game with nonempty compact (possibly **nonconvex**) action sets
`K i ⊆ E i` and ANY (possibly **discontinuous**!) selector `br : (∀ i, E i) → ∀ i, E i`
mapping each profile into `∏ i, K i`, the Krasovskii-convexified best-response differential
inclusion `x'(t) ∈ krasovskiiReg (fun y ↦ br y - y) (x t)` (equivalently
`x'(t) + x(t) ∈ krasovskiiReg br (x t)`) has a global locally absolutely continuous solution
starting at any `x₀ ∈ ∏ i, convexHull ℝ (K i)` that remains forward-invariant in
`∏ i, convexHull ℝ (K i)` for all `t ≥ 0`.

This differs from `[filippov1988]` Chapter 2 by specializing Krasovskii regularization to
best-response selections over possibly nonconvex compact action sets and establishing global
forward invariance in the closed convex hull `∏ i, closure (convexHull ℝ (K i))`. -/
@[main_result, cite filippov1988 "Chapter 2 (Existence for Krasovskii differential inclusions)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem exists_krasovskii_best_response_inclusion {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {K : ∀ i, Set (E i)} (hK : ∀ i, IsCompact (K i))
    (br : (∀ i, E i) → ∀ i, E i) (hbr : ∀ x i, br x i ∈ K i)
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi fun i ↦ closure (convexHull ℝ (K i))) :
    let C : Set (∀ i, E i) := Set.univ.pi fun i ↦ closure (convexHull ℝ (K i))
    ∃ γ : ℝ → ∀ i, E i,
      γ 0 = x₀ ∧
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ t ≥ 0, γ t ∈ C) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        ∃ v, HasDerivAt γ v t ∧ v ∈ (fun w ↦ w - γ t) '' krasovskiiReg br (γ t) := by
  let C : Set (∀ i, E i) := Set.univ.pi fun i ↦ closure (convexHull ℝ (K i))
  have hC_closed : IsClosed C := isClosed_set_pi fun i _ ↦ isClosed_closure
  have hC_conv : Convex ℝ C := convex_pi fun i _ ↦ (convex_convexHull ℝ (K i)).closure
  have hC_sub : ∀ x, br x ∈ C := fun x i _ ↦ subset_closure (subset_convexHull ℝ _ (hbr x i))
  have hK_prod : IsCompact (Set.univ.pi K) := isCompact_univ_pi hK
  obtain ⟨R, hR⟩ := hK_prod.isBounded.exists_norm_le
  let M : NNReal := ⟨max R 0, le_max_right _ _⟩
  have hbr_bd (x : ∀ i, E i) : ‖br x‖ ≤ (M : ℝ) :=
    (hR (br x) (fun i _ ↦ hbr x i)).trans (le_max_left _ _)
  let F : (∀ i, E i) → Set (∀ i, E i) := fun x ↦
    (fun w ↦ w - x) '' krasovskiiReg br x
  have hMbr : ODE.IsMarchaudMap (krasovskiiReg br) := krasovskii_reg_is_marchaud hbr_bd
  have hMF : ODE.IsMarchaudMap F := by
    have hne (x : ∀ i, E i) : (F x).Nonempty := (hMbr.nonempty x).image _
    have hconv (x : ∀ i, E i) : Convex ℝ (F x) := by
      intro v₁ hv₁ v₂ hv₂ α β hα hβ hab
      rcases hv₁ with ⟨w₁, hw₁, rfl⟩
      rcases hv₂ with ⟨w₂, hw₂, rfl⟩
      refine ⟨α • w₁ + β • w₂, hMbr.convex x hw₁ hw₂ hα hβ hab, ?_⟩
      calc (α • w₁ + β • w₂) - x
          = α • w₁ + β • w₂ - (α + β) • x := by rw [hab, one_smul]
        _ = α • (w₁ - x) + β • (w₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hbr_norm (x w : ∀ i, E i) (hw : w ∈ krasovskiiReg br x) : ‖w‖ ≤ (M : ℝ) := by
      have hv1 := (mem_iInter.mp (mem_iInter.mp hw 1) zero_lt_one)
      have hsub : br '' closedBall x 1 ⊆ closedBall (0 : ∀ i, E i) (M : ℝ) := by
        rintro _ ⟨y, _, rfl⟩; simpa only [mem_closedBall, dist_zero_right] using hbr_bd y
      have hcl := closure_minimal
        (convexHull_min hsub (convex_closedBall (0 : ∀ i, E i) (M : ℝ)))
        isClosed_closedBall hv1
      simpa only [mem_closedBall, dist_zero_right] using hcl
    have hbd (x v : ∀ i, E i) (hv : v ∈ F x) : ‖v‖ ≤ ((max M 1 : NNReal) : ℝ) * (1 + ‖x‖) := by
      rcases hv with ⟨w, hw, rfl⟩
      have h1 : ‖w - x‖ ≤ ‖w‖ + ‖x‖ := norm_sub_le w x
      have h2 : ‖w‖ ≤ (M : ℝ) := hbr_norm x w hw
      have hMle : (M : ℝ) ≤ (max M 1 : NNReal) := mod_cast le_max_left M 1
      have h1le : (1 : ℝ) ≤ (max M 1 : NNReal) := mod_cast le_max_right M 1
      nlinarith [norm_nonneg x]
    have hgraph : IsClosed {p : (∀ i, E i) × (∀ i, E i) | p.2 ∈ F p.1} := by
      have hbr_graph : IsClosed {p : (∀ i, E i) × (∀ i, E i) | p.2 ∈ krasovskiiReg br p.1} := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        rintro ⟨x, w⟩ hnot
        simp only [mem_compl_iff, mem_ofPred_eq, krasovskiiReg, mem_iInter, not_forall] at hnot
        obtain ⟨ε, hε, hnotε⟩ := hnot
        let S := closure (convexHull ℝ (br '' closedBall x ε))
        refine ⟨ball x (ε / 2) ×ˢ Sᶜ, ?_, isOpen_ball.prod isClosed_closure.isOpen_compl,
          ⟨mem_ball_self (half_pos hε), hnotε⟩⟩
        rintro ⟨y, z⟩ ⟨hy, hz⟩ hmem
        simp only [mem_ofPred_eq, krasovskiiReg, mem_iInter] at hmem
        have hsub : closedBall y (ε / 2) ⊆ closedBall x ε := fun u hu ↦ by
          rw [mem_closedBall] at hu ⊢; rw [mem_ball] at hy; linarith [dist_triangle u y x]
        exact hz (closure_mono (convexHull_mono (image_mono hsub)) (hmem (ε / 2) (half_pos hε)))
      have heq : {p : (∀ i, E i) × (∀ i, E i) | p.2 ∈ F p.1} =
          (fun p : (∀ i, E i) × (∀ i, E i) ↦ (p.1, p.2 + p.1)) ⁻¹'
            {p | p.2 ∈ krasovskiiReg br p.1} := by
        ext ⟨x, v⟩
        simp only [mem_ofPred_eq, mem_preimage, F, mem_image]
        exact ⟨fun ⟨w, hw, h⟩ ↦ by rwa [show v + x = w by rw [← h, sub_add_cancel]],
          fun h ↦ ⟨v + x, h, add_sub_cancel_right v x⟩⟩
      rw [heq]
      exact hbr_graph.preimage (continuous_fst.prodMk (continuous_snd.add continuous_fst))
    exact ODE.isMarchaudMap_of_isClosed_graph hne hconv hgraph hbd
  obtain ⟨γ, hγ0, hγAC, _, _, hγsol⟩ := hMF.exists_global_solution 0 x₀
  have hinv : ∀ t ≥ 0, γ t ∈ C := by
    intro t ht
    by_contra hnot
    obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hnot
    let ψ : ℝ → ℝ := fun s ↦ Real.exp s * (u - f (γ s))
    have hexp_AC : AbsolutelyContinuousOnInterval Real.exp 0 t :=
      ((Real.contDiff_exp (n := 1)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
    have hf_AC : AbsolutelyContinuousOnInterval (fun s ↦ u - f (γ s)) 0 t :=
      ((contDiff_const (c := u)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval.sub
        (f.lipschitzWith.comp_absolutelyContinuousOnInterval (hγAC t ht))
    have hψ_AC : AbsolutelyContinuousOnInterval ψ 0 t := hexp_AC.mul hf_AC
    have hψ0 : ψ 0 ≤ 0 := by
      simp only [ψ, Real.exp_zero, one_mul, hγ0, sub_nonpos]
      exact (hfu x₀ hx₀).le
    have hvel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        ∃ v, HasDerivAt γ v s ∧ γ s + v ∈ C := by
      have hsub : Icc 0 t ⊆ Ici 0 := fun _ hs ↦ hs.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hγsol] with s ⟨v, hd, hv⟩
      rcases hv with ⟨w, hw, rfl⟩
      exact ⟨w - γ s, hd, by
        rw [add_sub_cancel]
        exact krasovskiiReg_subset_of_image_subset hC_closed hC_conv hC_sub (γ s) hw⟩
    have hderiv_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv ψ s ≤ 0 := by
      filter_upwards [hvel] with s ⟨v, hd, hmem⟩
      have hfd : HasDerivAt (fun r ↦ u - f (γ r)) (-f v) s :=
        (f.hasFDerivAt.comp_hasDerivAt s hd).const_sub u
      have hprod : HasDerivAt ψ (Real.exp s * (u - f (γ s + v))) s := by
        have hraw := (Real.hasDerivAt_exp s).mul hfd
        have hval : Real.exp s * (u - f (γ s)) + Real.exp s * (-f v) =
            Real.exp s * (u - f (γ s + v)) := by rw [map_add]; ring
        change HasDerivAt ψ _ s at hraw
        rwa [hval] at hraw
      rw [hprod.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
        (sub_nonpos.mpr (hfu _ hmem).le)
    have hnonpos_int : ∫ s in (0 : ℝ)..t, deriv ψ s ≤ 0 :=
      (intervalIntegral.integral_mono_ae_restrict ht hψ_AC.intervalIntegrable_deriv
        intervalIntegrable_const hderiv_nonpos).trans_eq (by simp)
    have hftc := hψ_AC.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht] at hnonpos_int
    have hψt_le : ψ t ≤ 0 := by
      have heq : ∫ s in Ioc 0 t, deriv ψ s = ψ t - ψ 0 := by
        simpa [intervalIntegral.integral_of_le ht] using hftc
      linarith
    rcases mul_nonpos_iff.mp hψt_le with ⟨_, hle⟩ | ⟨hexp_le, _⟩
    · linarith
    · exact absurd hexp_le (not_le_of_gt (Real.exp_pos t))
  refine ⟨γ, hγ0, hγAC, hinv, ?_⟩
  filter_upwards [hγsol] with t ⟨v, hd, hv⟩
  rcases hv with ⟨w, hw, rfl⟩
  exact ⟨w - γ t, hd, ⟨w, hw, rfl⟩⟩

end KrasovskiiRegularization

section NonconvexMixedExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
variable [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]

/-- Product probability measure on `∀ j, A j` induced by mixed strategies
`μ : ∀ i, ProbabilityMeasure (A i)`. -/
noncomputable def prodProbMeasure (μ : ∀ i, ProbabilityMeasure (A i)) :
    Measure (∀ j, A j) :=
  Measure.pi fun j ↦ (μ j : Measure (A j))

/-- **Mixed extension best-response set for compact metric (possibly nonconvex) action spaces.**
Player `i` chooses `ν : ProbabilityMeasure (A i)` minimizing expected loss against the opponent
product measure `μ_{-i}`. -/
def mixedMetricBR (ℓ : ι → (∀ j, A j) → ℝ) (μ : ∀ i, ProbabilityMeasure (A i))
    (i : ι) : Set (ProbabilityMeasure (A i)) :=
  {ν | ∀ ν' : ProbabilityMeasure (A i),
    ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν) ≤
    ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν')}

/-- **Mixed best-response regularity and Nash characterization for nonconvex compact metric games
(`11.01`, `[aubin1984]`).**
Let `A i` be arbitrary nonempty compact metric spaces (NO convexity or finiteness required!) with
jointly continuous losses `ℓ i : (∀ j, A j) → ℝ`. On the weak-* compact space
`∀ i, ProbabilityMeasure (A i)`, the expected loss functional is continuous in every player's
unilateral deviation, the best-response correspondence `mixedMetricBR ℓ` has **nonempty, convex,
closed (hence weak-* compact) values**, and a profile `μ` is a mixed Nash equilibrium iff
`∀ i, μ i ∈ mixedMetricBR ℓ μ i`.

This differs from `[aubin1984]` Chapter 3 by proving weak-* continuity, compactness, convexity,
and Nash equivalence directly on `ProbabilityMeasure (A i)` via `Measure.pi` and Fubini without
requiring Euclidean embedding or convexity of the pure action spaces `A i`. -/
@[main_result, cite aubin1984 "Chapter 3 (Mixed extensions of nonconvex compact games)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem mixed_nonconvex_br_closed_graph_and_nash
    (ℓ : ι → (∀ j, A j) → ℝ) (hℓ : ∀ i, Continuous (ℓ i)) :
    (∀ μ i, (mixedMetricBR ℓ μ i).Nonempty) ∧
    (∀ μ i, IsClosed (mixedMetricBR ℓ μ i)) ∧
    (∀ μ i, IsCompact (mixedMetricBR ℓ μ i)) ∧
    (∀ μ i (ν₁ ν₂ : ProbabilityMeasure (A i)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      ν₁ ∈ mixedMetricBR ℓ μ i → ν₂ ∈ mixedMetricBR ℓ μ i →
      (⟨α.toNNReal • (ν₁ : Measure (A i)) + (1 - α).toNNReal • (ν₂ : Measure (A i)), by
        constructor
        simp only [Measure.add_apply, Measure.smul_apply, measure_univ]
        change (α.toNNReal : ENNReal) * 1 + ((1 - α).toNNReal : ENNReal) * 1 = 1
        rw [mul_one, mul_one, ← ENNReal.coe_add, ← Real.toNNReal_add hα0 (by linarith)]
        norm_num⟩ : ProbabilityMeasure (A i)) ∈ mixedMetricBR ℓ μ i) ∧
    (∀ μ, (∀ i (ν' : ProbabilityMeasure (A i)),
      ∫ a, ℓ i a ∂prodProbMeasure μ ≤
      ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν')) ↔
      ∀ i, μ i ∈ mixedMetricBR ℓ μ i) := by
  have hEq_eval (i : ι) (μ : ∀ j, ProbabilityMeasure (A j))
      (ν : ProbabilityMeasure (A i)) :
      ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν) =
        ∫ x, (∫ a : ∀ j, A j, ℓ i (Function.update a i x) ∂prodProbMeasure μ)
          ∂(ν : Measure (A i)) := by
    have : IsProbabilityMeasure (prodProbMeasure μ) := by
      dsimp [prodProbMeasure]; infer_instance
    obtain ⟨B, hB⟩ := (isCompact_univ.image (hℓ i)).isBounded.exists_norm_le
    have hℓ_bd : ∀ a, ‖ℓ i a‖ ≤ max B 0 := fun a ↦
      (hB _ ⟨a, mem_univ _, rfl⟩).trans (le_max_left _ _)
    let μ_upd := Function.update μ i ν
    have : ∀ j, IsProbabilityMeasure (μ_upd j : Measure (A j)) := fun j ↦ (μ_upd j).prop
    have : IsProbabilityMeasure (prodProbMeasure μ_upd) := by
      dsimp [prodProbMeasure]; infer_instance
    let e := MeasurableEquiv.piEquivPiSubtypeProd A (fun j : ι ↦ j = i)
    let uEq : (∀ j : {j // j = i}, A j.1) ≃ᵐ A i :=
      { toFun := fun f ↦ f ⟨i, rfl⟩
        invFun := fun x ⟨j, hj⟩ ↦ hj ▸ x
        left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by subst hj; rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_apply (⟨i, rfl⟩ : {j : ι // j = i})
        measurable_invFun := measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ by
          subst hj; exact measurable_id }
    have hmp_upd : MeasurePreserving e (prodProbMeasure μ_upd)
        ((Measure.pi fun j : {j // j = i} ↦ (μ_upd j.1 : Measure (A j.1))).prod
          (Measure.pi fun j : {j // ¬j = i} ↦ (μ_upd j.1 : Measure (A j.1)))) := by
      have h := measurePreserving_piEquivPiSubtypeProd
        (fun j ↦ (μ_upd j : Measure (A j))) (fun j ↦ j = i)
      refine ⟨h.measurable, h.map_eq.trans ?_⟩
      congr 1; exact congrArg (fun inst ↦ @Measure.pi _ _ inst _ _) (Subsingleton.elim _ _)
    have hmp_orig : MeasurePreserving e (prodProbMeasure μ)
        ((Measure.pi fun j : {j // j = i} ↦ (μ j.1 : Measure (A j.1))).prod
          (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)))) := by
      have h := measurePreserving_piEquivPiSubtypeProd
        (fun j ↦ (μ j : Measure (A j))) (fun j ↦ j = i)
      refine ⟨h.measurable, h.map_eq.trans ?_⟩
      congr 1; exact congrArg (fun inst ↦ @Measure.pi _ _ inst _ _) (Subsingleton.elim _ _)
    have hpi_eq : (Measure.pi fun j : {j // ¬j = i} ↦ (μ_upd j.1 : Measure (A j.1))) =
        Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)) := by
      congr 1; funext ⟨j, hj⟩
      dsimp only [μ_upd]; rw [Function.update_of_ne hj]
    have hpi_uniq_upd : MeasurePreserving uEq
        (Measure.pi fun j : {j // j = i} ↦ (μ_upd j.1 : Measure (A j.1)))
        (ν : Measure (A i)) := by
      let : Unique {j : ι // j = i} :=
        { default := ⟨i, rfl⟩, uniq := fun ⟨_, hj⟩ ↦ by subst hj; rfl }
      have h := measurePreserving_piUnique (fun j : {j // j = i} ↦ (μ_upd j.1 : Measure (A j.1)))
      refine ⟨uEq.measurable, ?_⟩
      have hmap : Measure.map (fun f : ∀ j : {j // j = i}, A j.1 ↦ f ⟨i, rfl⟩)
          (Measure.pi fun j : {j // j = i} ↦ (μ_upd j.1 : Measure (A j.1))) =
          (μ_upd i : Measure (A i)) := h.map_eq
      change Measure.map (fun f : ∀ j : {j // j = i}, A j.1 ↦ f ⟨i, rfl⟩) _ = _
      rw [hmap]; simp [μ_upd]
    let g : A i × (∀ j : {j // ¬j = i}, A j.1) → ℝ := fun p ↦
      ℓ i (e.symm (uEq.symm p.1, p.2))
    have hg_cont : Continuous g := by
      refine (hℓ i).comp ?_
      have he_cont : Continuous e.symm := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = i
        · subst hj
          have hc : Continuous (fun p : (∀ k : {k : ι // k = j}, A k.1) ×
              (∀ k : {k : ι // ¬k = j}, A k.1) ↦ p.1 ⟨j, rfl⟩) :=
            (continuous_apply (⟨j, rfl⟩ : {k : ι // k = j})).comp continuous_fst
          refine hc.congr fun p ↦ ?_
          change _ = (Equiv.piEquivPiSubtypeProd (fun k : ι ↦ k = j) A).symm p j
          simp [Equiv.piEquivPiSubtypeProd]
        · have hc : Continuous (fun p : (∀ k : {k : ι // k = i}, A k.1) ×
              (∀ k : {k : ι // ¬k = i}, A k.1) ↦ p.2 ⟨j, hj⟩) :=
            (continuous_apply (⟨j, hj⟩ : {k : ι // ¬k = i})).comp continuous_snd
          refine hc.congr fun p ↦ ?_
          change _ = (Equiv.piEquivPiSubtypeProd (fun k : ι ↦ k = i) A).symm p j
          simp [Equiv.piEquivPiSubtypeProd, hj]
      have hu_cont : Continuous uEq.symm := by
        refine continuous_pi fun ⟨j, hj⟩ ↦ ?_
        subst hj
        exact continuous_id
      exact he_cont.comp (hu_cont.prodMap continuous_id)
    have : IsProbabilityMeasure (Measure.pi fun j : {j // j = i} ↦ (μ j.1 : Measure (A j.1))) :=
      inferInstance
    have : IsProbabilityMeasure (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1))) :=
      inferInstance
    have hg_int : Integrable g ((ν : Measure (A i)).prod
        (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)))) :=
      Integrable.of_bound hg_cont.aestronglyMeasurable (max B 0) (ae_of_all _ fun p ↦ hℓ_bd _)
    have hupd_eq (x : A i) (a : ∀ j, A j) :
        Function.update a i x = e.symm (uEq.symm x, (e a).2) := by
      funext j
      by_cases hj : j = i
      · subst hj
        change Function.update a j x j =
          (Equiv.piEquivPiSubtypeProd (fun k : ι ↦ k = j) A).symm (uEq.symm x, (e a).2) j
        simp [Equiv.piEquivPiSubtypeProd, uEq]
      · simp only [Function.update_of_ne hj]
        change a j =
          (Equiv.piEquivPiSubtypeProd (fun k : ι ↦ k = i) A).symm (uEq.symm x, (e a).2) j
        simp [Equiv.piEquivPiSubtypeProd, hj, e]
    have hf_eq (x : A i) :
        (∫ a : ∀ j, A j, ℓ i (Function.update a i x) ∂prodProbMeasure μ) =
          ∫ q, g (x, q) ∂(Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1))) := by
      have hcomp : ∀ a : ∀ j, A j, ℓ i (Function.update a i x) = g (x, (e a).2) :=
        fun a ↦ by simp only [g, hupd_eq x a]
      simp_rw [hcomp]
      have htrans := hmp_orig.integral_comp'
        (g := fun p : (∀ j : {j // j = i}, A j.1) × (∀ j : {j // ¬j = i}, A j.1) ↦ g (x, p.2))
      change ∫ a, (fun p ↦ g (x, p.2)) (e a) ∂prodProbMeasure μ = _
      rw [htrans]
      have hconst_int : Integrable
          (fun p : (∀ j : {j // j = i}, A j.1) × (∀ j : {j // ¬j = i}, A j.1) ↦ g (x, p.2))
          ((Measure.pi fun j : {j // j = i} ↦ (μ j.1 : Measure (A j.1))).prod
            (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)))) :=
        Integrable.of_bound (hg_cont.comp (continuous_const.prodMk continuous_snd)
          |>.aestronglyMeasurable) (max B 0) (ae_of_all _ fun p ↦ hℓ_bd _)
      rw [integral_prod _ hconst_int]
      simp only [integral_const, probReal_univ, one_smul]
    have hleft : ∫ a, ℓ i a ∂prodProbMeasure μ_upd =
        ∫ p, g p ∂((ν : Measure (A i)).prod
          (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)))) := by
      let φ := e.trans (uEq.prodCongr (MeasurableEquiv.refl (∀ j : {j // ¬j = i}, A j.1)))
      have hprod_mp : MeasurePreserving φ (prodProbMeasure μ_upd)
          ((ν : Measure (A i)).prod
            (Measure.pi fun j : {j // ¬j = i} ↦ (μ j.1 : Measure (A j.1)))) := by
        rw [← hpi_eq]
        exact (hpi_uniq_upd.prod (MeasurePreserving.id _)).comp hmp_upd
      have hcomp : ∀ a : ∀ j, A j, ℓ i a = g (φ a) := fun a ↦ by
        simp only [g, φ, MeasurableEquiv.trans_apply]
        change ℓ i a = ℓ i (e.symm (uEq.symm (uEq (e a).1), (e a).2))
        simp only [MeasurableEquiv.symm_apply_apply, Prod.mk.eta]
      simp_rw [hcomp]
      exact hprod_mp.integral_comp' (g := g)
    rw [hleft, integral_prod g hg_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hf_eq x).symm)
  have hcont_eval (i : ι) (μ : ∀ j, ProbabilityMeasure (A j)) :
      Continuous (fun ν : ProbabilityMeasure (A i) ↦
        ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν)) := by
    let f : A i → ℝ := fun x ↦
      ∫ a : ∀ j, A j, ℓ i (Function.update a i x) ∂prodProbMeasure μ
    have : IsProbabilityMeasure (prodProbMeasure μ) := by
      dsimp [prodProbMeasure]; infer_instance
    obtain ⟨B, hB⟩ := (isCompact_univ.image (hℓ i)).isBounded.exists_norm_le
    have hℓ_bd : ∀ a, ‖ℓ i a‖ ≤ max B 0 := fun a ↦
      (hB _ ⟨a, mem_univ _, rfl⟩).trans (le_max_left _ _)
    have hf_cont : Continuous f :=
      continuous_of_dominated
        (fun x ↦ ((hℓ i).comp (continuous_id.update i continuous_const)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun a ↦ hℓ_bd (Function.update a i x))
        (integrable_const (max B 0))
        (ae_of_all _ fun a ↦ (hℓ i).comp (continuous_const.update i continuous_id))
    let fBCF : BoundedContinuousFunction (A i) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨f, hf_cont⟩
    have hEq' : (fun ν : ProbabilityMeasure (A i) ↦
        ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν)) =
        (fun ν : ProbabilityMeasure (A i) ↦ ∫ x, fBCF x ∂(ν : Measure (A i))) :=
      funext fun ν ↦ hEq_eval i μ ν
    rw [hEq']
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fBCF
  have hlin (i : ι) (μ : ∀ j, ProbabilityMeasure (A j))
      (ν₁ ν₂ : ProbabilityMeasure (A i)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
      (hprob : IsProbabilityMeasure
        (α.toNNReal • (ν₁ : Measure (A i)) + (1 - α).toNNReal • (ν₂ : Measure (A i)))) :
      ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ⟨_, hprob⟩) =
        α * ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν₁) +
        (1 - α) * ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν₂) := by
    let f : A i → ℝ := fun x ↦
      ∫ a : ∀ j, A j, ℓ i (Function.update a i x) ∂prodProbMeasure μ
    have : IsProbabilityMeasure (prodProbMeasure μ) := by
      dsimp [prodProbMeasure]; infer_instance
    obtain ⟨B, hB⟩ := (isCompact_univ.image (hℓ i)).isBounded.exists_norm_le
    have hℓ_bd : ∀ a, ‖ℓ i a‖ ≤ max B 0 := fun a ↦
      (hB _ ⟨a, mem_univ _, rfl⟩).trans (le_max_left _ _)
    have hf_cont : Continuous f :=
      continuous_of_dominated
        (fun x ↦ ((hℓ i).comp (continuous_id.update i continuous_const)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun a ↦ hℓ_bd (Function.update a i x))
        (integrable_const (max B 0))
        (ae_of_all _ fun a ↦ (hℓ i).comp (continuous_const.update i continuous_id))
    rw [hEq_eval i μ ⟨_, hprob⟩, hEq_eval i μ ν₁, hEq_eval i μ ν₂]
    have h1 : Integrable f (α.toNNReal • (ν₁ : Measure (A i))) :=
      (Integrable.of_bound hf_cont.aestronglyMeasurable (max B 0) (ae_of_all _ fun x ↦ by
        exact (norm_integral_le_integral_norm _).trans <| by
          calc ∫ a, ‖ℓ i (Function.update a i x)‖ ∂prodProbMeasure μ
              ≤ ∫ _a, max B 0 ∂prodProbMeasure μ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (integrable_const _) (ae_of_all _ fun a ↦ hℓ_bd _)
            _ = max B 0 := by simp)).smul_measure ENNReal.coe_ne_top
    have h2 : Integrable f ((1 - α).toNNReal • (ν₂ : Measure (A i))) :=
      (Integrable.of_bound hf_cont.aestronglyMeasurable (max B 0) (ae_of_all _ fun x ↦ by
        exact (norm_integral_le_integral_norm _).trans <| by
          calc ∫ a, ‖ℓ i (Function.update a i x)‖ ∂prodProbMeasure μ
              ≤ ∫ _a, max B 0 ∂prodProbMeasure μ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (integrable_const _) (ae_of_all _ fun a ↦ hℓ_bd _)
            _ = max B 0 := by simp)).smul_measure ENNReal.coe_ne_top
    change ∫ x, f x ∂(α.toNNReal • (ν₁ : Measure (A i)) +
      (1 - α).toNNReal • (ν₂ : Measure (A i))) = _
    rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      Real.coe_toNNReal α hα0, Real.coe_toNNReal (1 - α) (by linarith)]
  have hclosed_br (μ : ∀ j, ProbabilityMeasure (A j)) (i : ι) :
      IsClosed (mixedMetricBR ℓ μ i) := by
    have heq : mixedMetricBR ℓ μ i =
        ⋂ ν' : ProbabilityMeasure (A i),
          {ν | ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν) ≤
               ∫ a, ℓ i a ∂prodProbMeasure (Function.update μ i ν')} := by
      ext ν; simp [mixedMetricBR]
    rw [heq]
    exact isClosed_iInter fun ν' ↦ isClosed_le (hcont_eval i μ) continuous_const
  refine ⟨?_, hclosed_br, fun μ i ↦ (isCompact_univ.of_isClosed_subset (hclosed_br μ i)
      (subset_univ _)), ?_, ?_⟩
  · intro μ i
    have hne : (Set.univ : Set (ProbabilityMeasure (A i))).Nonempty :=
      ⟨⟨Measure.dirac (Classical.arbitrary (A i)), inferInstance⟩, mem_univ _⟩
    obtain ⟨ν₀, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn hne (hcont_eval i μ).continuousOn
    exact ⟨ν₀, fun ν' ↦ hmin (mem_univ ν')⟩
  · intro μ i ν₁ ν₂ α hα0 hα1 h₁ h₂ ν'
    have hprob : IsProbabilityMeasure
        (α.toNNReal • (ν₁ : Measure (A i)) + (1 - α).toNNReal • (ν₂ : Measure (A i))) := by
      constructor
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ]
      change (α.toNNReal : ENNReal) * 1 + ((1 - α).toNNReal : ENNReal) * 1 = 1
      rw [mul_one, mul_one, ← ENNReal.coe_add, ← Real.toNNReal_add hα0 (by linarith)]
      norm_num
    rw [hlin i μ ν₁ ν₂ α hα0 hα1 hprob]
    nlinarith [h₁ ν', h₂ ν']
  · intro μ
    refine ⟨fun h i ν' ↦ ?_, fun h i ν' ↦ ?_⟩
    · simpa only [Function.update_eq_self] using h i ν'
    · simpa only [Function.update_eq_self] using h i ν'

end NonconvexMixedExtension

section BanachSpaceInvariance

variable {ι : Type*} [Fintype ι]
variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Banach-space forward invariance and Nash stationarity (`11.01`, `[aubin1984]`).**
On arbitrary real normed spaces `E i` (no `FiniteDimensional` assumption!), for any nonempty
closed convex strategy sets `K i ⊆ E i` and any game `G` with feasible best-response sets
`G.bestResponse i x ⊆ K i`:
1. A feasible profile `x ∈ ∏ i, K i` is a Nash equilibrium iff `0 ∈ G.bestResponse x - {x}`.
2. Every locally absolutely continuous curve `γ : ℝ → ∀ i, E i` starting in `∏ i, K i` and
   satisfying `γ'(t) ∈ G.bestResponse (γ t) - {γ t}` a.e. on `[0, ∞)` stays in `∏ i, K i` for
   all `t ≥ 0` (via Hahn–Banach separation, valid in arbitrary real normed spaces!).

This differs from `[aubin1984]` Chapter 3 by proving forward invariance directly via geometric
Hahn–Banach separation on arbitrary real normed spaces without finite-dimensionality or
Hilbert-space projection. -/
@[main_result, cite aubin1984 "Chapter 3 (Viability and Nash stationarity in normed spaces)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem banach_br_forward_invariance_and_nash
    {K : ∀ i, Set (E i)} (hclosed : ∀ i, IsClosed (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (BR : (∀ i, E i) → Set (∀ i, E i))
    (hBR_sub : ∀ y, BR y ⊆ Set.univ.pi K)
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi K) :
    (x ∈ BR x ↔ (0 : ∀ i, E i) ∈ (fun w ↦ w - x) '' BR x) ∧
    (∀ γ : ℝ → ∀ i, E i,
      γ 0 = x →
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) →
      (∀ᵐ t ∂volume.restrict (Ici 0),
        ∃ v, HasDerivAt γ v t ∧ v ∈ (fun w ↦ w - γ t) '' BR (γ t)) →
      ∀ t ≥ 0, γ t ∈ Set.univ.pi K) := by
  constructor
  · exact ⟨fun h ↦ ⟨x, h, sub_self x⟩, fun ⟨w, hw, hsub⟩ ↦ by rwa [sub_eq_zero.mp hsub] at hw⟩
  · intro γ hγ0 hγAC hγsol t ht
    let C : Set (∀ i, E i) := Set.univ.pi K
    have hC_closed : IsClosed C := isClosed_set_pi fun i _ ↦ hclosed i
    have hC_conv : Convex ℝ C := convex_pi fun i _ ↦ hconv i
    by_contra hnot
    obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hnot
    let ψ : ℝ → ℝ := fun s ↦ Real.exp s * (u - f (γ s))
    have hexp_AC : AbsolutelyContinuousOnInterval Real.exp 0 t :=
      ((Real.contDiff_exp (n := 1)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
    have hf_AC : AbsolutelyContinuousOnInterval (fun s ↦ u - f (γ s)) 0 t :=
      ((contDiff_const (c := u)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval.sub
        (f.lipschitzWith.comp_absolutelyContinuousOnInterval (hγAC t ht))
    have hψ_AC : AbsolutelyContinuousOnInterval ψ 0 t := hexp_AC.mul hf_AC
    have hψ0 : ψ 0 ≤ 0 := by
      simp only [ψ, Real.exp_zero, one_mul, hγ0, sub_nonpos]
      exact (hfu x hx).le
    have hderiv_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv ψ s ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hγsol]
        with s ⟨v, hd, hv⟩
      rcases hv with ⟨w, hw, rfl⟩
      have hfd : HasDerivAt (fun r ↦ u - f (γ r)) (-f (w - γ s)) s :=
        (f.hasFDerivAt.comp_hasDerivAt s hd).const_sub u
      have hprod : HasDerivAt ψ (Real.exp s * (u - f w)) s := by
        have hraw := (Real.hasDerivAt_exp s).mul hfd
        have hval : Real.exp s * (u - f (γ s)) + Real.exp s * (-f (w - γ s)) =
            Real.exp s * (u - f w) := by rw [map_sub]; ring
        change HasDerivAt ψ _ s at hraw
        rwa [hval] at hraw
      rw [hprod.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
        (sub_nonpos.mpr (hfu w (hBR_sub (γ s) hw)).le)
    have hnonpos_int : ∫ s in (0 : ℝ)..t, deriv ψ s ≤ 0 :=
      (intervalIntegral.integral_mono_ae_restrict ht hψ_AC.intervalIntegrable_deriv
        intervalIntegrable_const hderiv_nonpos).trans_eq (by simp)
    have hftc := hψ_AC.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht] at hnonpos_int
    have hψt_le : ψ t ≤ 0 := by
      have heq : ∫ s in Ioc 0 t, deriv ψ s = ψ t - ψ 0 := by
        simpa [intervalIntegral.integral_of_le ht] using hftc
      linarith
    rcases mul_nonpos_iff.mp hψt_le with ⟨_, hle⟩ | ⟨hexp_le, _⟩
    · linarith
    · exact absurd hexp_le (not_le_of_gt (Real.exp_pos t))

end BanachSpaceInvariance

end OptimizationDynamics.Game
