/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.CyclicBlockCoordinate
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Operator.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Quantitative descent from actual exact cyclic coordinate minima

Uniform strong convexity of the actual coordinate slices derives the sufficient-decrease
constant. No decrease estimate is assumed for the algorithm.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics

private lemma sum_fin_successive_sub {k : ℕ} (V : Fin (k + 1) → ℝ) :
    (∑ i : Fin k, (V i.castSucc - V i.succ)) = V 0 - V (Fin.last k) := by
  rw [Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ V
  have hlast := Fin.sum_univ_castSucc V
  linarith

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Derived finite-cycle sufficient decrease.** Uniform strong convexity of each actual
coordinate slice gives decrease at least `μ/2` times the squared product-max-norm step.
This differs from [attouch2013] by deriving the sufficient-decrease condition from actual
constrained coordinate minima and slice curvature, rather than assuming it as trajectory data. -/
@[main_result, cite attouch2013 "Exact finite cyclic sufficient decrease" (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Uniform sufficient decrease with coefficient μ/2 from actual coordinate minima")]
theorem cyclicBlockCoordinate_sufficient_decrease
    {X : ∀ i, Set (E i)} {F : (∀ i, E i) → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hstrong : ∀ (p : ∀ i, E i) (i : Fin (m + 1)),
      StrongConvexOn (X i) μ (fun u ↦ F (Function.update p i u)))
    {x : ℕ → ∀ i, E i}
    (hx : IsCyclicBlockCoordinateSequence X (fun p ↦ (F p : EReal)) x) (n : ℕ) :
    μ / 2 * dist (x n) (x (n + 1)) ^ 2 ≤ F (x n) - F (x (n + 1)) := by
  have hblock : ∀ i : Fin (m + 1), μ / 2 * ‖x n i - x (n + 1) i‖ ^ 2 ≤
      F (cyclicBlockPrefix (x n) (x (n + 1)) i.val) -
        F (cyclicBlockPrefix (x n) (x (n + 1)) (i.val + 1)) := by
    intro i
    have hmin : IsMinOn
        (fun u ↦ F (Function.update (cyclicBlockPrefix (x n) (x (n + 1)) i.val) i u))
        (X i) (x (n + 1) i) := by
      intro v hv
      have hh := hx.isMinOn_step n i hv
      change (F (Function.update (cyclicBlockPrefix (x n) (x (n + 1)) i.val)
        i (x (n + 1) i)) : EReal) ≤
          F (Function.update (cyclicBlockPrefix (x n) (x (n + 1)) i.val) i v) at hh
      exact EReal.coe_le_coe_iff.mp hh
    have hg := StrongConvexOn.quadratic_growth_of_isMinOn
      (hstrong (cyclicBlockPrefix (x n) (x (n + 1)) i.val) i)
      (hx.mem_coord (n + 1) i) (hx.mem_coord n i) hmin
    simpa only [update_cyclicBlockPrefix, update_cyclicBlockPrefix_self] using hg
  have hsum : μ / 2 * ∑ i : Fin (m + 1), ‖x n i - x (n + 1) i‖ ^ 2 ≤
      F (x n) - F (x (n + 1)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ ↦ hblock i)).trans_eq ?_
    simpa only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last,
      cyclicBlockPrefix_zero, cyclicBlockPrefix_succ] using
      sum_fin_successive_sub
        (fun j : Fin (m + 2) ↦ F (cyclicBlockPrefix (x n) (x (n + 1)) j.val))
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (fun i ↦ ‖x n i - x (n + 1) i‖) Finset.univ_nonempty
  have hnorm : ‖x n - x (n + 1)‖ ≤ ‖x n i - x (n + 1) i‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun j ↦ hmax j (Finset.mem_univ j)
  have hsq : dist (x n) (x (n + 1)) ^ 2 ≤
      ∑ j : Fin (m + 1), ‖x n j - x (n + 1) j‖ ^ 2 := by
    rw [dist_eq_norm]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm).trans
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x n j - x (n + 1) j‖)
        (Finset.mem_univ i))
  exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2)).trans hsum


/-- **Derived new-iterate gradient relative error.** Exact unconstrained block minima make
each updated partial derivative zero at its own intermediate point. A Lipschitz bound on
the full derivative on a set containing all prefixes gives the actual new-gradient bound
`(m+1)L` times the step length.
This differs from [attouch2013] by deriving the relative-error condition from the actual
finite cycle and derivative regularity, without supplied residual or error witnesses. -/
@[main_result, cite attouch2013 "Exact finite cyclic relative error" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Actual new-gradient relative error with coefficient (m+1)L")]
theorem cyclicBlockCoordinate_gradient_relative_error
    {F : (∀ i, E i) → ℝ} (hd : Differentiable ℝ F) {L : ℝ} (hL : 0 ≤ L)
    {K : Set (∀ i, E i)}
    (hLip : ∀ p ∈ K, ∀ q ∈ K, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖)
    {x : ℕ → ∀ i, E i}
    (hx : IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (F p : EReal)) x)
    (hmem : ∀ n r, r ≤ m + 1 → cyclicBlockPrefix (x n) (x (n + 1)) r ∈ K)
    (n : ℕ) :
    ‖fderiv ℝ F (x (n + 1))‖ ≤ ((m + 1 : ℝ) * L) * dist (x n) (x (n + 1)) := by
  let p := x n
  let q := x (n + 1)
  have hq : q ∈ K := by
    simpa only [cyclicBlockPrefix_succ] using hmem n (m + 1) le_rfl
  have hpartial : ∀ i : Fin (m + 1),
      (fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) i) = 0 := by
    intro i
    let pre := cyclicBlockPrefix p q i.val
    let post := cyclicBlockPrefix p q (i.val + 1)
    have hmin : IsLocalMin (fun u ↦ F (Function.update pre i u)) (q i) :=
      Eventually.of_forall fun u ↦ by
        have hh := hx.isMinOn_step n i (mem_univ u)
        change (F (Function.update pre i (q i)) : EReal) ≤ F (Function.update pre i u) at hh
        exact EReal.coe_le_coe_iff.mp hh
    have hFpost : HasFDerivAt F (fderiv ℝ F post) (Function.update pre i (q i)) := by
      simpa only [pre, post, update_cyclicBlockPrefix] using (hd post).hasFDerivAt
    have hslice := hFpost.comp (q i) (hasFDerivAt_update (𝕜 := ℝ) pre (q i))
    have hz := hmin.hasFDerivAt_eq_zero hslice
    have hsingle : ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E i))) =
        ContinuousLinearMap.single (R := ℝ) (φ := E) i := by
      ext v j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rwa [hsingle] at hz
  have hpostdist : ∀ i : Fin (m + 1),
      ‖q - cyclicBlockPrefix p q (i.val + 1)‖ ≤ dist p q := by
    intro i
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    change ‖q j - cyclicBlockPrefix p q (i.val + 1) j‖ ≤ ‖p - q‖
    by_cases hj : j.val < i.val + 1
    · rw [cyclicBlockPrefix_apply_of_lt _ _ hj, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [cyclicBlockPrefix_apply_of_le _ _ (not_lt.mp hj), norm_sub_rev (q j) (p j)]
      exact norm_le_pi_norm (p - q) j
  have hcomponent : ∀ i : Fin (m + 1),
      ‖(fderiv ℝ F q).comp (ContinuousLinearMap.single (R := ℝ) (φ := E) i)‖ ≤
        L * dist p q := by
    intro i
    have heq : (fderiv ℝ F q).comp (ContinuousLinearMap.single (R := ℝ) (φ := E) i) =
        (fderiv ℝ F q - fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))).comp
          (ContinuousLinearMap.single (R := ℝ) (φ := E) i) := by
      rw [ContinuousLinearMap.sub_comp, hpartial i, sub_zero]
    rw [heq]
    calc
      _ ≤ ‖fderiv ℝ F q - fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))‖ *
          ‖ContinuousLinearMap.single (R := ℝ) (φ := E) i‖ :=
        (fderiv ℝ F q - fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))).opNorm_comp_le
          (ContinuousLinearMap.single (R := ℝ) (φ := E) i)
      _ ≤ ‖fderiv ℝ F q - fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))‖ * 1 :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_single_le_one ℝ E i) (norm_nonneg _)
      _ = ‖fderiv ℝ F q - fderiv ℝ F (cyclicBlockPrefix p q (i.val + 1))‖ := mul_one _
      _ ≤ L * ‖q - cyclicBlockPrefix p q (i.val + 1)‖ :=
        hLip q hq _ (hmem n (i.val + 1) i.isLt)
      _ ≤ L * dist p q := mul_le_mul_of_nonneg_left (hpostdist i) hL
  have hsum : fderiv ℝ F q =
      ∑ i : Fin (m + 1), ((fderiv ℝ F q).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
    ext v
    rw [sum_apply]
    exact (ContinuousLinearMap.sum_comp_single ℝ E (fderiv ℝ F q) v).symm
  calc
    ‖fderiv ℝ F q‖ = ‖∑ i : Fin (m + 1), ((fderiv ℝ F q).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)‖ :=
      congrArg (fun D : (∀ i, E i) →L[ℝ] ℝ ↦ ‖D‖) hsum
    _ ≤ ∑ i : Fin (m + 1), ‖((fderiv ℝ F q).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (m + 1),
        ‖(fderiv ℝ F q).comp (ContinuousLinearMap.single (R := ℝ) (φ := E) i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hproj : ‖ContinuousLinearMap.proj (R := ℝ) (φ := E) i‖ ≤ 1 := by
        apply (ContinuousLinearMap.proj (R := ℝ) (φ := E) i).opNorm_le_bound zero_le_one
        intro v
        simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i
      have hc := ((fderiv ℝ F q).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) i)).opNorm_comp_le
          (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)
      exact hc.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hproj (norm_nonneg _))
    _ ≤ ∑ _i : Fin (m + 1), L * dist p q := Finset.sum_le_sum fun i _ ↦ hcomponent i
    _ = ((m + 1 : ℝ) * L) * dist p q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end OptimizationDynamics
