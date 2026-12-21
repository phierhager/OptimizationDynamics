/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LinearSystems
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Controllability, Observability, Stabilizability, and Detectability for LTI Systems

This module formalizes roadmap items **13.26–13.28** for continuous-time linear time-invariant
systems `x'(t) = A x(t) + B u(t)`, `y(t) = C x(t)` on real Hilbert spaces `H`, `U`, `Y`:

* **Operator Exponential & Variation of Constants**: Taylor remainder bound for
  `NormedSpace.exp`, `hasDerivAt_exp_smul`, variation-of-constants trajectory `ltiTrajectory`,
  and differentiation for continuous controls.
* **13.26 Controllability** (`controllabilityGramian_pos_iff_kalman`,
  `controllability_minimum_energy_steering`): equivalence between strict positivity/coercivity of
  the finite-horizon controllability Gramian `W_T` and the Kalman rank kernel condition, plus
  explicit minimum-energy steering via `W_T⁻¹`.
* **13.27 Observability** (`observability_duality`): exact duality
  `observabilityGramian A C T = controllabilityGramian A† C† T`, zero-state distinguishability,
  and Kalman observability equivalence.
* **13.28 Stabilizability, Detectability, Kleinman & Lyapunov Criteria**
  (`lyapunov_stability_iff`, `kleinman_stabilizable_of_controllable`, `detectable_duality`,
  `hautus_necessary_of_stabilizable`): Lyapunov stability equivalence on Hilbert spaces,
  Kleinman's explicit arbitrary-decay-rate stabilizing feedback `K = -B† Z⁻¹`, detectability
  duality, and real and complex-conjugate Hautus criteria.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology ContinuousLinearMap InnerProduct InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section Controllability

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Finite-horizon controllability Gramian on `[0, T]`:
`W_T = ∫ t in 0..T, exp (t • A) ∘ B ∘ B† ∘ exp (t • A†)`. -/
def controllabilityGramian (A : H →L[ℝ] H) (B : U →L[ℝ] H) (T : ℝ) : H →L[ℝ] H :=
  ∫ t in (0 : ℝ)..T,
    (NormedSpace.exp (t • A)).comp (B.comp (B.adjoint.comp (NormedSpace.exp (t • A.adjoint))))

/-- Continuity of the controllability Gramian integrand. -/
theorem continuous_controllabilityGramian_integrand (A : H →L[ℝ] H) (B : U →L[ℝ] H) :
    Continuous fun t : ℝ ↦
      (NormedSpace.exp (t • A)).comp
        (B.comp (B.adjoint.comp (NormedSpace.exp (t • A.adjoint)))) := by
  have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := continuous_exp_smul A
  have h2 : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A.adjoint) :=
    continuous_exp_smul A.adjoint
  fun_prop

/-- Quadratic form of the controllability Gramian:
`⟪y, W_T y⟫_ℝ = ∫ t in 0..T, ‖B† (exp (t • A†) y)‖ ^ 2`. -/
theorem controllabilityGramian_inner_eq (A : H →L[ℝ] H) (B : U →L[ℝ] H) (T : ℝ) (y z : H) :
    ⟪y, controllabilityGramian A B T z⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪B.adjoint (NormedSpace.exp (t • A.adjoint) y),
          B.adjoint (NormedSpace.exp (t • A.adjoint) z)⟫_ℝ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦
      (NormedSpace.exp (t • A)).comp
        (B.comp (B.adjoint.comp (NormedSpace.exp (t • A.adjoint))))) volume 0 T :=
    (continuous_controllabilityGramian_integrand A B).intervalIntegrable 0 T
  have heval := (ContinuousLinearMap.apply ℝ H z).intervalIntegral_comp_comm hint
  have hinner : IntervalIntegrable (fun t : ℝ ↦
      ((NormedSpace.exp (t • A)).comp
        (B.comp (B.adjoint.comp (NormedSpace.exp (t • A.adjoint))))) z) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    exact ((continuous_controllabilityGramian_integrand A B).clm_apply continuous_const)
  have hL := (innerSL ℝ y).intervalIntegral_comp_comm hinner
  change ((innerSL ℝ y) ((ContinuousLinearMap.apply ℝ H z) (controllabilityGramian A B T))) = _
  rw [controllabilityGramian, ← heval]
  simp only [ContinuousLinearMap.apply_apply]
  rw [← hL]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left (NormedSpace.exp (t • A)),
    exp_smul_adjoint, ← ContinuousLinearMap.adjoint_inner_left B]

/-- Quadratic form on the diagonal:
`⟪y, W_T y⟫_ℝ = ∫ t in 0..T, ‖B.adjoint (exp (t • A.adjoint) y)‖ ^ 2`. -/
theorem controllabilityGramian_inner_self (A : H →L[ℝ] H) (B : U →L[ℝ] H) (T : ℝ) (y : H) :
    ⟪y, controllabilityGramian A B T y⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ‖B.adjoint (NormedSpace.exp (t • A.adjoint) y)‖ ^ 2 := by
  rw [controllabilityGramian_inner_eq]
  refine intervalIntegral.integral_congr fun t _ ↦ real_inner_self_eq_norm_sq _

/-- The controllability Gramian is self-adjoint (`W_T.adjoint = W_T`). -/
theorem controllabilityGramian_isSelfAdjoint (A : H →L[ℝ] H) (B : U →L[ℝ] H) (T : ℝ) :
    IsSelfAdjoint (controllabilityGramian A B T) := by
  change (controllabilityGramian A B T).adjoint = controllabilityGramian A B T
  ext y
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
    controllabilityGramian_inner_eq, controllabilityGramian_inner_eq]
  refine intervalIntegral.integral_congr fun t _ ↦ real_inner_comm _ _

/-- Positive semidefiniteness of `controllabilityGramian A B T` for `0 ≤ T`. -/
theorem controllabilityGramian_nonneg (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (y : H) : 0 ≤ ⟪y, controllabilityGramian A B T y⟫_ℝ := by
  rw [controllabilityGramian_inner_self]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

private theorem exp_adjoint_zero_step {A : H →L[ℝ] H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    {v : H} (hv : ∀ t ∈ Icc 0 T, B.adjoint (NormedSpace.exp (t • A.adjoint) v) = 0) :
    ∀ t ∈ Icc 0 T, B.adjoint (NormedSpace.exp (t • A.adjoint) (A.adjoint v)) = 0 := by
  let g : ℝ → U := fun t ↦ B.adjoint (NormedSpace.exp (t • A.adjoint) v)
  have hg_zero : ∀ t ∈ Ioo 0 T,
      B.adjoint (NormedSpace.exp (t • A.adjoint) (A.adjoint v)) = 0 := by
    intro t ht
    have hder : HasDerivAt g (B.adjoint (NormedSpace.exp (t • A.adjoint) (A.adjoint v))) t := by
      have h1 := hasDerivAt_exp_smul_apply A.adjoint v t
      have h2 := B.adjoint.hasFDerivAt.comp_hasDerivAt t h1
      have hcomm : A.adjoint (NormedSpace.exp (t • A.adjoint) v) =
          NormedSpace.exp (t • A.adjoint) (A.adjoint v) := by
        have h1' : A.adjoint (NormedSpace.exp (t • A.adjoint) v) =
            (A.adjoint * NormedSpace.exp (t • A.adjoint)) v := rfl
        have h2' : NormedSpace.exp (t • A.adjoint) (A.adjoint v) =
            (NormedSpace.exp (t • A.adjoint) * A.adjoint) v := rfl
        rw [h1', h2', (commute_exp_smul A.adjoint t).eq]
      rw [hcomm] at h2
      exact h2
    have hloc : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv s (Ioo_subset_Icc_self hs)
    have hder0 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : U)).congr_of_eventuallyEq hloc
    exact hder.unique hder0
  have hcont : Continuous fun t : ℝ ↦ B.adjoint (NormedSpace.exp (t • A.adjoint) (A.adjoint v)) :=
    B.adjoint.continuous.comp ((continuous_exp_smul A.adjoint).clm_apply continuous_const)
  intro t ht
  have hcl : Icc 0 T ⊆ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
  exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hg_zero (hcl ht)

/-- Differentiating `t ↦ B† (exp (t • A†) y)` repeatedly at `t = 0` yields the infinite Kalman
kernel conditions `B† ((A† ^ k) y) = 0` for all `k : ℕ`. -/
theorem kalman_all_of_exp_adjoint_zero {A : H →L[ℝ] H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    {y : H} (hy : ∀ t ∈ Icc 0 T, B.adjoint (NormedSpace.exp (t • A.adjoint) y) = 0) :
    ∀ k : ℕ, B.adjoint (((A.adjoint ^ k) y)) = 0 := by
  have hind : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      B.adjoint (NormedSpace.exp (t • A.adjoint) ((A.adjoint ^ k) y)) = 0 := by
    intro k
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have hstep := exp_adjoint_zero_step hT ih
      intro t ht
      have hmul : (A.adjoint ^ (k + 1)) y = A.adjoint ((A.adjoint ^ k) y) := by
        rw [pow_succ']; rfl
      rw [hmul]
      exact hstep t ht
  intro k
  have h0 := hind k 0 (left_mem_Icc.mpr hT.le)
  simpa using h0

/-- By Cayley–Hamilton, the finite Kalman rank condition `k < finrank ℝ H` implies
`B† ((A† ^ k) y) = 0` for every `k : ℕ`. -/
theorem kalman_all_of_kalman_finrank [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {y : H}
    (hy : ∀ k < Module.finrank ℝ H, B.adjoint ((A.adjoint ^ k) y) = 0) :
    ∀ k : ℕ, B.adjoint ((A.adjoint ^ k) y) = 0 := by
  by_cases hdim : Module.finrank ℝ H = 0
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hdim
    intro k; rw [Subsingleton.elim y 0, map_zero, map_zero]
  · intro k
    let f : H →ₗ[ℝ] H := A.adjoint.toLinearMap
    let r : Polynomial ℝ := (Polynomial.X ^ k) %ₘ f.charpoly
    have hr_deg : r.natDegree < Module.finrank ℝ H := by
      have hdeg := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) f.charpoly_monic
      have hne1 : f.charpoly ≠ 1 := fun h1 ↦
        hdim (by rw [← LinearMap.charpoly_natDegree (f := f), h1, Polynomial.natDegree_one])
      rw [← LinearMap.charpoly_natDegree (f := f)]
      exact hdeg hne1
    have haeval : f ^ k = Polynomial.aeval f r := by
      simpa [map_pow, Polynomial.aeval_X] using f.aeval_eq_aeval_mod_charpoly (Polynomial.X ^ k)
    have hpow : (A.adjoint ^ k) y = ∑ i ∈ Finset.range (Module.finrank ℝ H),
        r.coeff i • ((A.adjoint ^ i) y) := by
      have h1 : (A.adjoint ^ k) y = (f ^ k) y := by
        change ((A.adjoint ^ k).toLinearMap) y = (f ^ k) y
        rw [ContinuousLinearMap.toLinearMap_pow]
      rw [h1, haeval, Polynomial.aeval_eq_sum_range' hr_deg]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change r.coeff i • ((f ^ i) y) = r.coeff i • ((A.adjoint ^ i) y)
      rw [show (f ^ i) y = (A.adjoint ^ i) y by
        change (f ^ i) y = ((A.adjoint ^ i).toLinearMap) y
        rw [ContinuousLinearMap.toLinearMap_pow]]
    rw [hpow, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [map_smul, hy i hi, smul_zero]

/-- **13.26 Controllability Gramian Positivity iff Kalman Rank Condition.**
On a finite-dimensional real Hilbert space `H` over any horizon `T > 0`, the controllability
Gramian `W_T` is strictly positive definite iff the Kalman rank kernel condition holds:
`∀ y, (∀ k < dim H, B† ((A† ^ k) y) = 0) → y = 0`. -/
@[main_result, folklore]
theorem controllabilityGramian_pos_iff_kalman [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T : ℝ} (hT : 0 < T) :
    (∀ y : H, y ≠ 0 → 0 < ⟪y, controllabilityGramian A B T y⟫_ℝ) ↔
      (∀ y : H, (∀ k < Module.finrank ℝ H, B.adjoint ((A.adjoint ^ k) y) = 0) → y = 0) := by
  constructor
  · intro hpos y hy
    by_contra hne
    have hzero_gram : ⟪y, controllabilityGramian A B T y⟫_ℝ = 0 := by
      rw [controllabilityGramian_inner_self]
      have hall := kalman_all_of_kalman_finrank A B hy
      have hfun : ∀ t : ℝ, B.adjoint (NormedSpace.exp (t • A.adjoint) y) = 0 := by
        intro t
        have hx_ball : t • A.adjoint ∈ Metric.eball (0 : H →L[ℝ] H)
            (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius := by
          rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
        have hsum := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (t • A.adjoint) hx_ball
        have happly : HasSum (fun n : ℕ ↦ (((Nat.factorial n : ℝ)⁻¹) • (t • A.adjoint) ^ n) y)
            (NormedSpace.exp (t • A.adjoint) y) := by
          have := (ContinuousLinearMap.apply ℝ H y).hasSum hsum
          simpa using this
        have hB : HasSum
            (fun n : ℕ ↦ B.adjoint ((((Nat.factorial n : ℝ)⁻¹) • (t • A.adjoint) ^ n) y))
            (B.adjoint (NormedSpace.exp (t • A.adjoint) y)) := B.adjoint.hasSum happly
        have hterm0 :
            (fun n : ℕ ↦ B.adjoint ((((Nat.factorial n : ℝ)⁻¹) • (t • A.adjoint) ^ n) y)) =
            fun _ ↦ 0 := by
          funext n
          have hpow_eq : (((Nat.factorial n : ℝ)⁻¹) • (t • A.adjoint) ^ n) y =
              ((t ^ n * (Nat.factorial n : ℝ)⁻¹) • ((A.adjoint ^ n) y)) := by
            simp only [smul_apply, smul_pow, smul_smul]
            rw [mul_comm]
          rw [hpow_eq, map_smul, hall n, smul_zero]
        rw [hterm0] at hB
        exact (hasSum_zero.unique hB).symm
      simp [hfun]
    exact (hpos y hne).ne' hzero_gram
  · intro hkal y hne
    refine lt_of_le_of_ne (controllabilityGramian_nonneg A B hT.le y) (fun heq ↦ hne ?_)
    have hzero : ∫ t in (0 : ℝ)..T, ‖B.adjoint (NormedSpace.exp (t • A.adjoint) y)‖ ^ 2 = 0 := by
      rw [← controllabilityGramian_inner_self, ← heq]
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖B.adjoint (NormedSpace.exp (t • A.adjoint) y)‖ ^ 2)
        (Icc 0 T) :=
      (B.adjoint.continuous.comp
        ((continuous_exp_smul A.adjoint).clm_apply continuous_const)).norm.pow 2 |>.continuousOn
    have hy_exp : ∀ t ∈ Icc 0 T, B.adjoint (NormedSpace.exp (t • A.adjoint) y) = 0 := fun t ht ↦ by
      by_contra hnt
      have hpos_int : 0 < ∫ s in (0 : ℝ)..T,
          ‖B.adjoint (NormedSpace.exp (s • A.adjoint) y)‖ ^ 2 :=
        intervalIntegral.integral_pos hT hcont (fun _ _ ↦ sq_nonneg _)
          ⟨t, ht, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hnt)⟩
      exact hpos_int.ne' hzero
    exact hkal y fun k _ ↦ kalman_all_of_exp_adjoint_zero hT hy_exp k

/-- Any strictly positive self-adjoint continuous linear operator on a finite-dimensional real
Hilbert space is uniformly coercive (`∃ μ > 0, ∀ y, μ * ‖y‖ ^ 2 ≤ ⟪y, W y⟫_ℝ`) and admits a
strictly positive self-adjoint two-sided inverse `W_inv : H →L[ℝ] H`. -/
theorem coercive_and_inv_of_pos [FiniteDimensional ℝ H]
    {W : H →L[ℝ] H} (hsa : IsSelfAdjoint W) (hpos : ∀ y : H, y ≠ 0 → 0 < ⟪y, W y⟫_ℝ) :
    (∃ μ : ℝ, 0 < μ ∧ ∀ y : H, μ * ‖y‖ ^ 2 ≤ ⟪y, W y⟫_ℝ) ∧
      ∃ W_inv : H →L[ℝ] H, W.comp W_inv = 1 ∧ W_inv.comp W = 1 ∧
        IsSelfAdjoint W_inv ∧ (∀ y : H, y ≠ 0 → 0 < ⟪y, W_inv y⟫_ℝ) := by
  have hcoer : ∃ μ : ℝ, 0 < μ ∧ ∀ y : H, μ * ‖y‖ ^ 2 ≤ ⟪y, W y⟫_ℝ := by
    by_cases hnt : Nontrivial H
    · have hne : (Metric.sphere (0 : H) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
      have hcont : ContinuousOn (fun y : H ↦ ⟪y, W y⟫_ℝ) (Metric.sphere (0 : H) 1) :=
        ((continuous_id.inner W.continuous)).continuousOn
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hcomp.exists_isMinOn hne hcont
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy₀_mem; norm_num at hy₀_mem
      refine ⟨⟪y₀, W y₀⟫_ℝ, hpos y₀ hy₀_ne, fun y ↦ ?_⟩
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let z : H := ‖y‖⁻¹ • y
        have hz_mem : z ∈ Metric.sphere (0 : H) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
        have hmin_z : ⟪y₀, W y₀⟫_ℝ ≤ ⟪z, W z⟫_ℝ := hy₀_min hz_mem
        have hz_eq : ⟪z, W z⟫_ℝ = ‖y‖⁻¹ ^ 2 * ⟪y, W y⟫_ℝ := by
          simp only [z, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hz_eq] at hmin_z
        have hmul := mul_le_mul_of_nonneg_left hmin_z (sq_nonneg ‖y‖)
        have hnorm_sq : ‖y‖ ^ 2 * (‖y‖⁻¹ ^ 2 * ⟪y, W y⟫_ℝ) = ⟪y, W y⟫_ℝ := by
          field_simp [hnorm_pos.ne']
        calc ⟪y₀, W y₀⟫_ℝ * ‖y‖ ^ 2
          _ = ‖y‖ ^ 2 * ⟪y₀, W y₀⟫_ℝ := mul_comm _ _
          _ ≤ ‖y‖ ^ 2 * (‖y‖⁻¹ ^ 2 * ⟪y, W y⟫_ℝ) := hmul
          _ = ⟪y, W y⟫_ℝ := hnorm_sq
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
      rw [Subsingleton.elim y 0]; simp
  have hinj : Function.Injective W := by
    intro y₁ y₂ h
    by_contra hne
    have hsub_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have hp := hpos (y₁ - y₂) hsub_ne
    rw [map_sub, h, sub_self, inner_zero_right] at hp
    exact lt_irrefl 0 hp
  have hsurj : Function.Surjective W.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : H ≃L[ℝ] H :=
    (LinearEquiv.ofBijective W.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  let W_inv : H →L[ℝ] H := e.symm.toContinuousLinearMap
  have hcomp1 : W.comp W_inv = 1 := by
    ext x
    exact e.apply_symm_apply x
  have hcomp2 : W_inv.comp W = 1 := by
    ext x
    exact e.symm_apply_apply x
  have hsa_inv : IsSelfAdjoint W_inv := by
    change W_inv.adjoint = W_inv
    ext x
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hxy : x = W (W_inv x) := (e.apply_symm_apply x).symm
    have hyw : y = W (W_inv y) := (e.apply_symm_apply y).symm
    calc ⟪W_inv y, x⟫_ℝ
      _ = ⟪W_inv y, W (W_inv x)⟫_ℝ := by nth_rw 1 [hxy]
      _ = ⟪W.adjoint (W_inv y), W_inv x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left W _ _).symm
      _ = ⟪W (W_inv y), W_inv x⟫_ℝ := by rw [hsa.adjoint_eq]
      _ = ⟪y, W_inv x⟫_ℝ := by rw [← hyw]
  have hpos_inv : ∀ y : H, y ≠ 0 → 0 < ⟪y, W_inv y⟫_ℝ := by
    intro y hne
    have hwy_ne : W_inv y ≠ 0 := by
      intro h0
      have hy0 : y = W (W_inv y) := (e.apply_symm_apply y).symm
      rw [h0, map_zero] at hy0
      exact hne hy0
    have hy_eq : y = W (W_inv y) := (e.apply_symm_apply y).symm
    nth_rw 1 [hy_eq]
    rw [real_inner_comm]
    exact hpos (W_inv y) hwy_ne
  exact ⟨hcoer, W_inv, hcomp1, hcomp2, hsa_inv, hpos_inv⟩

/-- **13.26 Exact Minimum-Energy Steering under Kalman Controllability.**
If `(A, B)` satisfies the Kalman controllability criterion on `[0, T]` (`T > 0`) in a
finite-dimensional real Hilbert space `H`, then for every pair `(x₀, x₁)` there exists an
explicit smooth control `u_star` steering `x₀` to `x₁` at time `T` whose `L²([0, T], U)`
energy is minimal among all continuous controls steering `x₀` to `x₁`. -/
@[main_result, folklore]
theorem controllability_minimum_energy_steering [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    (hkal : ∀ y : H, (∀ k < Module.finrank ℝ H, B.adjoint ((A.adjoint ^ k) y) = 0) → y = 0)
    (x₀ x₁ : H) :
    ∃ u_star : ℝ → U, Continuous u_star ∧
      ltiTrajectory A B x₀ u_star T = x₁ ∧
      (∀ t : ℝ, HasDerivAt (ltiTrajectory A B x₀ u_star)
        (A (ltiTrajectory A B x₀ u_star t) + B (u_star t)) t) ∧
      ∀ {u : ℝ → U}, Continuous u → ltiTrajectory A B x₀ u T = x₁ →
        ∫ t in (0 : ℝ)..T, ‖u_star t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
  have hpos := (controllabilityGramian_pos_iff_kalman A B hT).mpr hkal
  obtain ⟨_, W_inv, hW_inv, _, _, _⟩ :=
    coercive_and_inv_of_pos (controllabilityGramian_isSelfAdjoint A B T) hpos
  let η : H := W_inv (x₁ - NormedSpace.exp (T • A) x₀)
  let u_star : ℝ → U := fun t ↦ B.adjoint (NormedSpace.exp ((T - t) • A.adjoint) η)
  have hu_cont : Continuous u_star :=
    B.adjoint.continuous.comp
      (((continuous_exp_smul A.adjoint).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
  have hsteer_star : ltiTrajectory A B x₀ u_star T = x₁ := by
    rw [ltiTrajectory]
    have hflip :
        (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (B (u_star s))) =
        controllabilityGramian A B T η := by
      have h1 : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (B (u_star s))) =
          ∫ t in (0 : ℝ)..T,
            NormedSpace.exp (t • A) (B (B.adjoint (NormedSpace.exp (t • A.adjoint) η))) := by
        have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
          (fun t ↦ NormedSpace.exp (t • A) (B (B.adjoint (NormedSpace.exp (t • A.adjoint) η)))) T
        simp only [sub_zero, sub_self] at h1
        change (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A)
            (B (B.adjoint (NormedSpace.exp ((T - s) • A.adjoint) η)))) = _
        rw [← h1]
      have hint : IntervalIntegrable (fun t : ℝ ↦
          (NormedSpace.exp (t • A)).comp
            (B.comp (B.adjoint.comp (NormedSpace.exp (t • A.adjoint))))) volume 0 T :=
        (continuous_controllabilityGramian_integrand A B).intervalIntegrable 0 T
      have heval := (ContinuousLinearMap.apply ℝ H η).intervalIntegral_comp_comm hint
      simpa [controllabilityGramian] using h1.trans heval
    have hWη : controllabilityGramian A B T η = x₁ - NormedSpace.exp (T • A) x₀ := by
      have h1 : controllabilityGramian A B T η =
          (controllabilityGramian A B T).comp W_inv (x₁ - NormedSpace.exp (T • A) x₀) := rfl
      rw [h1, hW_inv]; rfl
    rw [hflip, hWη, add_sub_cancel]
  refine ⟨u_star, hu_cont, hsteer_star,
    fun t ↦ ltiTrajectory_hasDerivAt A B x₀ hu_cont t, ?_⟩
  intro u hu hsteer
  have horth : ∫ t in (0 : ℝ)..T, ⟪u_star t, u t - u_star t⟫_ℝ = 0 := by
    have heq : (fun t : ℝ ↦ ⟪u_star t, u t - u_star t⟫_ℝ) =
        fun t ↦ ⟪η, NormedSpace.exp ((T - t) • A) (B (u t - u_star t))⟫_ℝ := by
      funext t
      simp only [u_star]
      rw [ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_right (NormedSpace.exp ((T - t) • A.adjoint)),
        ← exp_smul_adjoint, ContinuousLinearMap.adjoint_adjoint, real_inner_comm]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) (B (u t - u_star t))) volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).clm_apply
        (B.continuous.comp (hu.sub hu_cont))
    have hcomm := (innerSL ℝ η).intervalIntegral_comp_comm hint
    have hint_diff :
        (∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • A) (B (u t - u_star t))) = 0 := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) (B (u t))) volume 0 T :=
        (((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).clm_apply
          (B.continuous.comp hu)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) (B (u_star t))) volume 0 T :=
        (((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).clm_apply
          (B.continuous.comp hu_cont)).intervalIntegrable 0 T
      have hcongr : (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) (B (u t - u_star t))) =
          fun t ↦ NormedSpace.exp ((T - t) • A) (B (u t)) -
            NormedSpace.exp ((T - t) • A) (B (u_star t)) := by
        funext t; rw [map_sub, map_sub]
      rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
      have hdiff_traj :
          (∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • A) (B (u t))) -
            (∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • A) (B (u_star t))) =
          ltiTrajectory A B x₀ u T - ltiTrajectory A B x₀ u_star T := by
        simp [ltiTrajectory]
      rw [hdiff_traj, hsteer, hsteer_star, sub_self]
    rw [heq]
    simp_rw [← innerSL_apply_apply ℝ η]
    rw [hcomm, hint_diff, map_zero]
  have hi_sq_star : IntervalIntegrable (fun t : ℝ ↦ ‖u_star t‖ ^ 2) volume 0 T :=
    (hu_cont.norm.pow 2).intervalIntegrable 0 T
  have hi_sq_diff : IntervalIntegrable (fun t : ℝ ↦ ‖u t - u_star t‖ ^ 2) volume 0 T :=
    ((hu.sub hu_cont).norm.pow 2).intervalIntegrable 0 T
  have hi_cross : IntervalIntegrable (fun t : ℝ ↦ 2 * ⟪u_star t, u t - u_star t⟫_ℝ) volume 0 T :=
    ((hu_cont.inner (hu.sub hu_cont)).const_mul 2).intervalIntegrable 0 T
  have hdecomp : (fun t : ℝ ↦ ‖u t‖ ^ 2) =
      fun t ↦ (‖u_star t‖ ^ 2 + ‖u t - u_star t‖ ^ 2) + 2 * ⟪u_star t, u t - u_star t⟫_ℝ := by
    funext t
    have hsplit : u t = u_star t + (u t - u_star t) := by abel
    conv_lhs => rw [hsplit, norm_add_sq_real]
    ring
  rw [hdecomp, intervalIntegral.integral_add (hi_sq_star.add hi_sq_diff) hi_cross,
    intervalIntegral.integral_add hi_sq_star hi_sq_diff,
    intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)

end Controllability

section Observability

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Finite-horizon observability Gramian on `[0, T]`, defined via dual controllability:
`O_T = controllabilityGramian A† C† T = ∫ t in 0..T, exp (t • A†) ∘ C† ∘ C ∘ exp (t • A)`. -/
def observabilityGramian (A : H →L[ℝ] H) (C : H →L[ℝ] Y) (T : ℝ) : H →L[ℝ] H :=
  controllabilityGramian A.adjoint C.adjoint T

/-- Quadratic form of the observability Gramian:
`⟪x₀, O_T x₀⟫_ℝ = ∫ t in 0..T, ‖C (exp (t • A) x₀)‖ ^ 2`. -/
theorem observabilityGramian_inner_self (A : H →L[ℝ] H) (C : H →L[ℝ] Y) (T : ℝ) (x₀ : H) :
    ⟪x₀, observabilityGramian A C T x₀⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (t • A) x₀)‖ ^ 2 := by
  simp [observabilityGramian, controllabilityGramian_inner_self,
    ContinuousLinearMap.adjoint_adjoint]

/-- **13.27 Observability Duality and Kalman Observability Equivalence.**
On a finite-dimensional real Hilbert space `H` over `T > 0`:
1. `observabilityGramian A C T = controllabilityGramian A† C† T`;
2. zero-state distinguishability (`C (exp (t • A) x₀) = 0` on `[0, T]` implies `x₀ = 0`), strict
   positivity of `observabilityGramian A C T`, Kalman observability rank
   (`∀ k < dim H, C ((A ^ k) x₀) = 0 → x₀ = 0`), and controllability of the dual pair `(A†, C†)`
   are all mutually equivalent. -/
@[main_result, folklore]
theorem observability_duality [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (C : H →L[ℝ] Y) {T : ℝ} (hT : 0 < T) :
    observabilityGramian A C T = controllabilityGramian A.adjoint C.adjoint T ∧
      ((∀ x₀ : H, (∀ t ∈ Icc 0 T, C (NormedSpace.exp (t • A) x₀) = 0) → x₀ = 0) ↔
        (∀ x₀ : H, x₀ ≠ 0 → 0 < ⟪x₀, observabilityGramian A C T x₀⟫_ℝ)) ∧
      ((∀ x₀ : H, x₀ ≠ 0 → 0 < ⟪x₀, observabilityGramian A C T x₀⟫_ℝ) ↔
        (∀ x₀ : H, (∀ k < Module.finrank ℝ H, C ((A ^ k) x₀) = 0) → x₀ = 0)) := by
  refine ⟨rfl, ?_, ?_⟩
  · constructor
    · intro hobs x₀ hne
      have hn : 0 ≤ ⟪x₀, observabilityGramian A C T x₀⟫_ℝ := by
        rw [observabilityGramian_inner_self]
        exact intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
      refine lt_of_le_of_ne hn fun heq ↦ hne (hobs x₀ fun t ht ↦ ?_)
      have hzero : ∫ s in (0 : ℝ)..T, ‖C (NormedSpace.exp (s • A) x₀)‖ ^ 2 = 0 := by
        rw [← observabilityGramian_inner_self, ← heq]
      have hcont : ContinuousOn (fun s : ℝ ↦ ‖C (NormedSpace.exp (s • A) x₀)‖ ^ 2) (Icc 0 T) :=
        (C.continuous.comp ((continuous_exp_smul A).clm_apply continuous_const)).norm.pow 2
          |>.continuousOn
      have hpt : ∀ t ∈ Icc 0 T, C (NormedSpace.exp (t • A) x₀) = 0 := fun t ht ↦ by
        by_contra hnt
        have hpos_int : 0 < ∫ s in (0 : ℝ)..T, ‖C (NormedSpace.exp (s • A) x₀)‖ ^ 2 :=
          intervalIntegral.integral_pos hT hcont (fun _ _ ↦ sq_nonneg _)
            ⟨t, ht, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hnt)⟩
        exact hpos_int.ne' hzero
      exact hpt t ht
    · intro hpos x₀ hzero
      by_contra hne
      have h0 : ⟪x₀, observabilityGramian A C T x₀⟫_ℝ = 0 := by
        rw [observabilityGramian_inner_self]
        have heq0 : ∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (t • A) x₀)‖ ^ 2 =
            ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hT.le] at ht
          simp [hzero t ht]
        rw [heq0, intervalIntegral.integral_zero]
      exact (hpos x₀ hne).ne' h0
  · simpa [observabilityGramian, ContinuousLinearMap.adjoint_adjoint] using
      controllabilityGramian_pos_iff_kalman A.adjoint C.adjoint hT

end Observability

section StabilizabilityDetectability

variable {H U Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exponential (Hurwitz) stability of a continuous linear generator `A : H →L[ℝ] H`:
`‖exp (t • A)‖ ≤ M * exp (-α * t)` for all `t ≥ 0` with constants `M > 0`, `α > 0`. -/
def IsHurwitz (A : H →L[ℝ] H) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t ≥ 0, ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-α * t)

/-- Feedback stabilizability of `(A, B)`: there exists `K : H →L[ℝ] U` such that `A + B ∘ K` is
exponentially stable (`IsHurwitz`). -/
def IsStabilizable (A : H →L[ℝ] H) (B : U →L[ℝ] H) : Prop :=
  ∃ K : H →L[ℝ] U, IsHurwitz (A + B.comp K)

/-- Output-injection detectability of `(A, C)`: dual pair `(A†, C†)` is stabilizable (equivalently
there exists observer gain `L : Y →L[ℝ] H` such that `A + L ∘ C` is Hurwitz). -/
def IsDetectable (A : H →L[ℝ] H) (C : H →L[ℝ] Y) : Prop :=
  IsStabilizable A.adjoint C.adjoint

/-- Adjoint invariance of Hurwitz stability (`IsHurwitz A.adjoint ↔ IsHurwitz A`). -/
theorem isHurwitz_adjoint_iff (A : H →L[ℝ] H) : IsHurwitz A.adjoint ↔ IsHurwitz A := by
  have hnorm : ∀ t : ℝ, ‖NormedSpace.exp (t • A.adjoint)‖ = ‖NormedSpace.exp (t • A)‖ := fun t ↦ by
    rw [← exp_smul_adjoint, ContinuousLinearMap.adjoint.norm_map]
  simp only [IsHurwitz, hnorm]

/-- **Lyapunov Inequality Exponential Decay Estimate.**
If `P : H →L[ℝ] H` is self-adjoint, coercive (`c * ‖x‖² ≤ ⟪x, P x⟫`), and satisfies
`⟪x, (A† P + P A) x⟫ ≤ -2 α ⟪x, P x⟫` (`α > 0`), then `exp (t • A)` decays exponentially at rate
`α`. -/
theorem exp_decay_of_lyapunov_inequality {A P : H →L[ℝ] H} (_hsa : IsSelfAdjoint P)
    {c α : ℝ} (hc : 0 < c) (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) (_hα : 0 < α)
    (hlyap : ∀ x : H, ⟪x, (A.adjoint.comp P + P.comp A) x⟫_ℝ ≤ -2 * α * ⟪x, P x⟫_ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ≥ 0, ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-α * t) := by
  let M : ℝ := Real.sqrt (‖P‖ / c) + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let xt : ℝ → H := fun s ↦ NormedSpace.exp (s • A) x
  let V : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * ⟪xt s, P (xt s)⟫_ℝ
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (Real.exp (2 * α * s) *
      (2 * α * ⟪xt s, P (xt s)⟫_ℝ + ⟪xt s, (A.adjoint.comp P + P.comp A) (xt s)⟫_ℝ)) s := by
    intro s
    have hxt := hasDerivAt_exp_smul_apply A x s
    have hPxt : HasDerivAt (fun r ↦ P (xt r)) (P (A (xt s))) s :=
      P.hasFDerivAt.comp_hasDerivAt s hxt
    have hquad : HasDerivAt (fun r ↦ ⟪xt r, P (xt r)⟫_ℝ)
        (⟪A (xt s), P (xt s)⟫_ℝ + ⟪xt s, P (A (xt s))⟫_ℝ) s := by
      convert hxt.inner ℝ hPxt using 1
      exact add_comm _ _
    have hquad_eq : ⟪A (xt s), P (xt s)⟫_ℝ + ⟪xt s, P (A (xt s))⟫_ℝ =
        ⟪xt s, (A.adjoint.comp P + P.comp A) (xt s)⟫_ℝ := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
      rw [← ContinuousLinearMap.adjoint_inner_right A (xt s) (P (xt s))]
    rw [hquad_eq] at hquad
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * α * r))
        (Real.exp (2 * α * s) * (2 * α)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (2 * α)).exp
    convert hexp.mul hquad using 1
    ring
  have hV_noninc : V t ≤ V 0 := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hV_deriv s).differentiableAt) (fun s ↦ ?_) ht
    rw [(hV_deriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hlyap (xt s)])
  have hP0 : ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 := by
    calc ⟪x, P x⟫_ℝ
      _ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _)
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring
  have hVt_low : Real.exp (2 * α * t) * (c * ‖xt t‖ ^ 2) ≤ V t :=
    mul_le_mul_of_nonneg_left (hcoer (xt t)) (Real.exp_pos _).le
  have hV0_up : V 0 ≤ ‖P‖ * ‖x‖ ^ 2 := by simpa [V, xt] using hP0
  have hbound : ‖xt t‖ ^ 2 ≤ (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x‖ ^ 2 := by
    have h1 : Real.exp (2 * α * t) * (c * ‖xt t‖ ^ 2) ≤ ‖P‖ * ‖x‖ ^ 2 :=
      hVt_low.trans (hV_noninc.trans hV0_up)
    have h2 : c * ‖xt t‖ ^ 2 ≤ Real.exp (-2 * α * t) * (‖P‖ * ‖x‖ ^ 2) := by
      have hdiv := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * α * t)).le
      have hexp_cancel : Real.exp (-2 * α * t) * (Real.exp (2 * α * t) * (c * ‖xt t‖ ^ 2)) =
          c * ‖xt t‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add, show (-2 * α * t + 2 * α * t = 0) by ring, Real.exp_zero,
          one_mul]
      calc c * ‖xt t‖ ^ 2
        _ = Real.exp (-2 * α * t) * (Real.exp (2 * α * t) * (c * ‖xt t‖ ^ 2)) :=
            hexp_cancel.symm
        _ ≤ Real.exp (-2 * α * t) * (‖P‖ * ‖x‖ ^ 2) := hdiv
    calc ‖xt t‖ ^ 2
      _ = c⁻¹ * (c * ‖xt t‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * (Real.exp (-2 * α * t) * (‖P‖ * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)
      _ = (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x‖ ^ 2 := by ring
  have hsq : ‖xt t‖ ≤ Real.sqrt (‖P‖ / c) * Real.exp (-α * t) * ‖x‖ := by
    have hrhs : (Real.sqrt (‖P‖ / c) * Real.exp (-α * t) * ‖x‖) ^ 2 =
        (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le), ← Real.exp_nat_mul]
      ring_nf
    exact le_of_sq_le_sq (by rw [hrhs]; exact hbound) (by positivity)
  have hM_le : Real.sqrt (‖P‖ / c) ≤ M := by simp only [M]; linarith
  exact hsq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le) (norm_nonneg _))

/-- **13.28 Lyapunov Stability Equivalence on Hilbert Spaces.**
A bounded linear generator `A : H →L[ℝ] H` on a real Hilbert space `H` is exponentially stable
(`IsHurwitz A`) if and only if there exists a coercive self-adjoint operator `P : H →L[ℝ] H`
solving the continuous-time Lyapunov equation `A† ∘ P + P ∘ A = -1`. -/
@[main_result, folklore]
theorem lyapunov_stability_iff (A : H →L[ℝ] H) :
    IsHurwitz A ↔ ∃ P : H →L[ℝ] H, IsSelfAdjoint P ∧
      (∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) ∧
      A.adjoint.comp P + P.comp A = -1 := by
  constructor
  · rintro ⟨M, α, hM, hα, hdecay⟩
    let φ : ℝ → H →L[ℝ] H := fun t ↦ (NormedSpace.exp (t • A.adjoint)) * (NormedSpace.exp (t • A))
    have hφ_cont : Continuous φ := (continuous_exp_smul A.adjoint).mul (continuous_exp_smul A)
    have hφ_bound : ∀ t ≥ 0, ‖φ t‖ ≤ M ^ 2 * Real.exp (-2 * α * t) := by
      intro t ht
      have h1 : ‖NormedSpace.exp (t • A.adjoint)‖ = ‖NormedSpace.exp (t • A)‖ := by
        rw [← exp_smul_adjoint, ContinuousLinearMap.adjoint.norm_map]
      calc ‖φ t‖
        _ ≤ ‖NormedSpace.exp (t • A.adjoint)‖ * ‖NormedSpace.exp (t • A)‖ := norm_mul_le _ _
        _ = ‖NormedSpace.exp (t • A)‖ ^ 2 := by rw [h1, sq]
        _ ≤ (M * Real.exp (-α * t)) ^ 2 := by
            gcongr; exact hdecay t ht
        _ = M ^ 2 * Real.exp (-2 * α * t) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hφ_int : IntegrableOn φ (Ioi 0) := by
      have hexp_int : IntegrableOn (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * α * t)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (M ^ 2)
      refine hexp_int.mono' hφ_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hφ_bound t ht.le
    let P : H →L[ℝ] H := ∫ t in Ioi (0 : ℝ), φ t
    have hP_inner : ∀ x y : H,
        ⟪x, P y⟫_ℝ =
          ∫ t in Ioi (0 : ℝ), ⟪NormedSpace.exp (t • A) x, NormedSpace.exp (t • A) y⟫_ℝ := by
      intro x y
      have heval : P y = ∫ t in Ioi (0 : ℝ), (φ t) y :=
        ((ContinuousLinearMap.apply ℝ H y).integral_comp_comm hφ_int).symm
      have hφy_int : IntegrableOn (fun t : ℝ ↦ (φ t) y) (Ioi 0) :=
        (ContinuousLinearMap.apply ℝ H y).integrable_comp hφ_int
      have hL := (innerSL ℝ x).integral_comp_comm hφy_int
      rw [heval]
      simp only [innerSL_apply_apply] at hL
      rw [← hL]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hmul_eq : (φ t) y = NormedSpace.exp (t • A.adjoint) (NormedSpace.exp (t • A) y) := rfl
      rw [hmul_eq, ← exp_smul_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hsa : IsSelfAdjoint P := by
      change P.adjoint = P
      ext y
      refine ext_inner_left ℝ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hP_inner x y, hP_inner y x]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ real_inner_comm _ _
    have hcoer : ∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ := by
      by_cases hnt : Nontrivial H
      · refine ⟨Real.exp (-2 * ‖A‖), Real.exp_pos _, fun x ↦ ?_⟩
        rw [hP_inner x x]
        have hsq_eq : (fun t : ℝ ↦ ⟪NormedSpace.exp (t • A) x, NormedSpace.exp (t • A) x⟫_ℝ) =
            fun t : ℝ ↦ ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
          funext t; exact real_inner_self_eq_norm_sq _
        rw [hsq_eq]
        have h_int_sq : IntegrableOn (fun t : ℝ ↦ ‖NormedSpace.exp (t • A) x‖ ^ 2) (Ioi 0) := by
          have hexp_int : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) ^ 2 * Real.exp (-2 * α * t))
              (Ioi 0) :=
            (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ((M * ‖x‖) ^ 2)
          have hcont_x : Continuous (fun t : ℝ ↦ ‖NormedSpace.exp (t • A) x‖ ^ 2) :=
            ((continuous_exp_smul A).clm_apply continuous_const).norm.pow 2
          refine hexp_int.mono' hcont_x.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hle : ‖NormedSpace.exp (t • A) x‖ ≤ M * ‖x‖ * Real.exp (-α * t) := by
            calc ‖NormedSpace.exp (t • A) x‖
              _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (M * Real.exp (-α * t)) * ‖x‖ :=
                  mul_le_mul_of_nonneg_right (hdecay t ht.le) (norm_nonneg _)
              _ = M * ‖x‖ * Real.exp (-α * t) := by ring
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖NormedSpace.exp (t • A) x‖ ^ 2
            _ ≤ (M * ‖x‖ * Real.exp (-α * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = (M * ‖x‖) ^ 2 * Real.exp (-2 * α * t) := by
                rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        have hmono : (∫ t in Ioc (0 : ℝ) 1, ‖NormedSpace.exp (t • A) x‖ ^ 2) ≤
            ∫ t in Ioi (0 : ℝ), ‖NormedSpace.exp (t • A) x‖ ^ 2 :=
          setIntegral_mono_set h_int_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
            Ioc_subset_Ioi_self.eventuallyLE
        have hlow : (∫ t in Ioc (0 : ℝ) 1, Real.exp (-2 * ‖A‖) * ‖x‖ ^ 2) ≤
            ∫ t in Ioc (0 : ℝ) 1, ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (h_int_sq.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
          have hnorm_x : ‖x‖ ≤ Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) x‖ := by
            have hid : x = NormedSpace.exp (-t • A) (NormedSpace.exp (t • A) x) := by
              have hmul : NormedSpace.exp (-t • A) (NormedSpace.exp (t • A) x) =
                  (NormedSpace.exp (-t • A) * NormedSpace.exp (t • A)) x := rfl
              rw [hmul, exp_neg_smul_mul_exp_smul]; rfl
            have h1 := norm_exp_le ContinuousLinearMap.norm_id_le (-t • A)
            have h2 : ‖-t • A‖ ≤ ‖A‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
              exact mul_le_of_le_one_left (norm_nonneg _) ht.2
            have hexp_le : Real.exp ‖-t • A‖ ≤ Real.exp ‖A‖ := Real.exp_le_exp.mpr h2
            calc ‖x‖
              _ = ‖NormedSpace.exp (-t • A) (NormedSpace.exp (t • A) x)‖ := by rw [← hid]
              _ ≤ ‖NormedSpace.exp (-t • A)‖ * ‖NormedSpace.exp (t • A) x‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) x‖ :=
                  mul_le_mul_of_nonneg_right (h1.trans hexp_le) (norm_nonneg _)
          have hsq : ‖x‖ ^ 2 ≤ Real.exp (2 * ‖A‖) * ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
            calc ‖x‖ ^ 2
              _ ≤ (Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) x‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hnorm_x 2
              _ = Real.exp (2 * ‖A‖) * ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
          calc Real.exp (-2 * ‖A‖) * ‖x‖ ^ 2
            _ ≤ Real.exp (-2 * ‖A‖) * (Real.exp (2 * ‖A‖) * ‖NormedSpace.exp (t • A) x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
            _ = ‖NormedSpace.exp (t • A) x‖ ^ 2 := by
                rw [← mul_assoc, ← Real.exp_add, show (-2 * ‖A‖ + 2 * ‖A‖ = 0) by ring,
                  Real.exp_zero, one_mul]
        have hconst_int : (∫ t in Ioc (0 : ℝ) 1, Real.exp (-2 * ‖A‖) * ‖x‖ ^ 2) =
            Real.exp (-2 * ‖A‖) * ‖x‖ ^ 2 := by
          simp [Measure.real, volume_Ioc]
        exact hconst_int ▸ hlow.trans hmono
      · rw [not_nontrivial_iff_subsingleton] at hnt
        refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
        rw [Subsingleton.elim x 0]; simp
    have hlyap : A.adjoint.comp P + P.comp A = -1 := by
      ext x
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (φ s) x)
          (A.adjoint ((φ t) x) + (φ t) (A x)) t := by
        intro t
        have hL := hasDerivAt_exp_smul_left A.adjoint t
        have hR := hasDerivAt_exp_smul_apply A x t
        have hprod := hL.clm_apply hR
        have hcomm : A (NormedSpace.exp (t • A) x) = NormedSpace.exp (t • A) (A x) := by
          have h1 : A (NormedSpace.exp (t • A) x) = (A * NormedSpace.exp (t • A)) x := rfl
          have h2 : NormedSpace.exp (t • A) (A x) = (NormedSpace.exp (t • A) * A) x := rfl
          rw [h1, h2, (commute_exp_smul A t).eq]
        have hphi_eq : (fun s ↦ (φ s) x) =
            fun s ↦ NormedSpace.exp (s • A.adjoint) (NormedSpace.exp (s • A) x) := rfl
        have hder_eq : A.adjoint ((φ t) x) + (φ t) (A x) =
            (A.adjoint * NormedSpace.exp (t • A.adjoint)) (NormedSpace.exp (t • A) x) +
              NormedSpace.exp (t • A.adjoint) (A (NormedSpace.exp (t • A) x)) := by
          rw [hcomm]; rfl
        rw [hphi_eq, hder_eq]
        exact hprod
      have hcont_deriv : Continuous (fun t : ℝ ↦ A.adjoint ((φ t) x) + (φ t) (A x)) :=
        (A.adjoint.continuous.comp (hφ_cont.clm_apply continuous_const)).add
          (hφ_cont.clm_apply continuous_const)
      have hftc : ∀ T : ℝ, (φ T) x - x =
          A.adjoint (∫ t in (0 : ℝ)..T, (φ t) x) + ∫ t in (0 : ℝ)..T, (φ t) (A x) := by
        intro T
        have h1 : (∫ t in (0 : ℝ)..T, (A.adjoint ((φ t) x) + (φ t) (A x))) = (φ T) x - (φ 0) x :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
            (hcont_deriv.intervalIntegrable 0 T)
        have h0 : (φ 0) x = x := by simp [φ]
        have hi : IntervalIntegrable (fun t : ℝ ↦ (φ t) x) volume 0 T :=
          (hφ_cont.clm_apply continuous_const).intervalIntegrable 0 T
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ A.adjoint ((φ t) x)) volume 0 T :=
          (A.adjoint.continuous.comp (hφ_cont.clm_apply continuous_const)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ (φ t) (A x)) volume 0 T :=
          (hφ_cont.clm_apply continuous_const).intervalIntegrable 0 T
        have hL : (∫ t in (0 : ℝ)..T, A.adjoint ((φ t) x)) =
            A.adjoint (∫ t in (0 : ℝ)..T, (φ t) x) :=
          A.adjoint.intervalIntegral_comp_comm hi
        have hsum_int := intervalIntegral.integral_add hi1 hi2
        rw [h0] at h1
        rw [← h1, hsum_int, hL]
      have hlhs : Tendsto (fun T : ℝ ↦ (φ T) x - x) atTop (𝓝 (-x)) := by
        have hφ0 : Tendsto (fun T : ℝ ↦ (φ T) x) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hlim : Tendsto (fun T : ℝ ↦ (M ^ 2 * ‖x‖) * Real.exp (-2 * α * T))
              atTop (𝓝 0) := by
            have hrate : Tendsto (fun T : ℝ ↦ (-2 * α) * T) atTop atBot :=
              tendsto_id.const_mul_atTop_of_neg (by linarith)
            have h1 : Tendsto (fun T : ℝ ↦ (M ^ 2 * ‖x‖) * Real.exp ((-2 * α) * T))
                atTop (𝓝 ((M ^ 2 * ‖x‖) * 0)) :=
              tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hrate)
            simpa [mul_assoc] using h1
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
          calc ‖(φ T) x‖
            _ ≤ ‖φ T‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M ^ 2 * Real.exp (-2 * α * T)) * ‖x‖ :=
                mul_le_mul_of_nonneg_right (hφ_bound T hT) (norm_nonneg _)
            _ = (M ^ 2 * ‖x‖) * Real.exp (-2 * α * T) := by ring
        simpa [zero_sub] using hφ0.sub tendsto_const_nhds
      have hrhs : Tendsto (fun T : ℝ ↦
          A.adjoint (∫ t in (0 : ℝ)..T, (φ t) x) + ∫ t in (0 : ℝ)..T, (φ t) (A x))
          atTop (𝓝 ((A.adjoint.comp P + P.comp A) x)) := by
        have hIx : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (φ t) x) atTop (𝓝 (P x)) := by
          have heval := (ContinuousLinearMap.apply ℝ H x).integral_comp_comm hφ_int
          have hIφ := (ContinuousLinearMap.apply ℝ H x).integrable_comp hφ_int
          have ht := intervalIntegral_tendsto_integral_Ioi 0 hIφ tendsto_id
          change Tendsto (fun i : ℝ ↦ ∫ t in (0 : ℝ)..i, (φ t) x) atTop
            (𝓝 (∫ t in Ioi (0 : ℝ), (ContinuousLinearMap.apply ℝ H x) (φ t))) at ht
          rwa [heval] at ht
        have hIAx : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (φ t) (A x))
            atTop (𝓝 (P (A x))) := by
          have heval := (ContinuousLinearMap.apply ℝ H (A x)).integral_comp_comm hφ_int
          have hIφ := (ContinuousLinearMap.apply ℝ H (A x)).integrable_comp hφ_int
          have ht := intervalIntegral_tendsto_integral_Ioi 0 hIφ tendsto_id
          change Tendsto (fun i : ℝ ↦ ∫ t in (0 : ℝ)..i, (φ t) (A x)) atTop
            (𝓝 (∫ t in Ioi (0 : ℝ), (ContinuousLinearMap.apply ℝ H (A x)) (φ t))) at ht
          rwa [heval] at ht
        exact (A.adjoint.continuous.tendsto _ |>.comp hIx).add hIAx
      have heq : (fun T : ℝ ↦ (φ T) x - x) =
          fun T : ℝ ↦ A.adjoint (∫ t in (0 : ℝ)..T, (φ t) x) + ∫ t in (0 : ℝ)..T, (φ t) (A x) :=
        funext hftc
      rw [heq] at hlhs
      have hres := tendsto_nhds_unique hlhs hrhs
      change (A.adjoint.comp P + P.comp A) x = (-1 : H →L[ℝ] H) x
      exact hres.symm
    exact ⟨P, hsa, hcoer, hlyap⟩
  · rintro ⟨P, hsa, ⟨c, hc, hcoer⟩, hlyap⟩
    have hP_bd : ∀ x : H, ⟪x, P x⟫_ℝ ≤ (‖P‖ + 1) * ‖x‖ ^ 2 := fun x ↦ by
      calc ⟪x, P x⟫_ℝ
        _ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _)
        _ = ‖P‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (‖P‖ + 1) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    let β : ℝ := (2 * (‖P‖ + 1))⁻¹
    have hβ : 0 < β := by positivity
    have hdecay_ex : ∃ M : ℝ, 0 < M ∧
        ∀ t ≥ 0, ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-β * t) := by
      refine exp_decay_of_lyapunov_inequality hsa hc hcoer hβ fun x ↦ ?_
      rw [hlyap, neg_apply]
      change ⟪x, -x⟫_ℝ ≤ -2 * β * ⟪x, P x⟫_ℝ
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      have hbd : 2 * β * ⟪x, P x⟫_ℝ ≤ ‖x‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hP_bd x) (by positivity : 0 ≤ 2 * β)
        have heq : 2 * β * ((‖P‖ + 1) * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
          simp only [β]; field_simp [show (‖P‖ + 1 : ℝ) ≠ 0 by positivity]
        exact h1.trans_eq heq
      linarith
    obtain ⟨M, hM, hdecay⟩ := hdecay_ex
    exact ⟨M, β, hM, hβ, hdecay⟩

private noncomputable def kleinmanIntegrand (A : H →L[ℝ] H) (B : U →L[ℝ] H)
    (α t : ℝ) : H →L[ℝ] H :=
  Real.exp (-2 * α * t) •
    ((NormedSpace.exp (-t • A)).comp (B.comp (B.adjoint.comp (NormedSpace.exp (-t • A.adjoint)))))

private theorem continuous_kleinmanIntegrand (A : H →L[ℝ] H) (B : U →L[ℝ] H) (α : ℝ) :
    Continuous (kleinmanIntegrand A B α) := by
  have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp (-t • A) :=
    (continuous_exp_smul A).comp continuous_neg
  have h2 : Continuous fun t : ℝ ↦ NormedSpace.exp (-t • A.adjoint) :=
    (continuous_exp_smul A.adjoint).comp continuous_neg
  unfold kleinmanIntegrand
  fun_prop

private theorem kleinmanIntegrand_ftc (A : H →L[ℝ] H) (B : U →L[ℝ] H) (T α : ℝ) :
    let g := kleinmanIntegrand A B α
    let Z : H →L[ℝ] H := ∫ t in (0 : ℝ)..T, g t
    let BB : H →L[ℝ] H := B.comp B.adjoint
    A * Z + Z * A.adjoint = -(2 * α) • Z + BB - g T := by
  intro g Z BB
  have hg_cont : Continuous g := continuous_kleinmanIntegrand A B α
  ext x
  have hZx : Z x = ∫ t in (0 : ℝ)..T, (g t) x :=
    ((ContinuousLinearMap.apply ℝ H x).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable 0 T)).symm
  have hZAx : Z (A.adjoint x) = ∫ t in (0 : ℝ)..T, (g t) (A.adjoint x) :=
    ((ContinuousLinearMap.apply ℝ H (A.adjoint x)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable 0 T)).symm
  have hAZx : A (Z x) = ∫ t in (0 : ℝ)..T, A ((g t) x) := by
    rw [hZx]
    exact (A.intervalIntegral_comp_comm
      ((hg_cont.clm_apply continuous_const).intervalIntegrable 0 T)).symm
  have hgx_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (g s) x)
      (-(2 * α) • (g t) x - (A ((g t) x) + (g t) (A.adjoint x))) t := by
    intro t
    have hR_exp := hasDerivAt_exp_neg_smul_apply A.adjoint x t
    have hR : HasDerivAt (fun s : ℝ ↦ BB (NormedSpace.exp (-s • A.adjoint) x))
        (-BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x))) t := by
      have h2 := BB.hasFDerivAt.comp_hasDerivAt t hR_exp
      have hcomm : A.adjoint (NormedSpace.exp (-t • A.adjoint) x) =
          NormedSpace.exp (-t • A.adjoint) (A.adjoint x) := by
        have h1' : A.adjoint (NormedSpace.exp (-t • A.adjoint) x) =
            (A.adjoint * NormedSpace.exp (-t • A.adjoint)) x := rfl
        have h2' : NormedSpace.exp (-t • A.adjoint) (A.adjoint x) =
            (NormedSpace.exp (-t • A.adjoint) * A.adjoint) x := rfl
        rw [h1', h2', (commute_exp_smul A.adjoint (-t)).eq]
      rw [map_neg, hcomm] at h2
      exact h2
    have hL := hasDerivAt_exp_neg_smul A t
    have hphi_x : HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp (-s • A) (BB (NormedSpace.exp (-s • A.adjoint) x)))
        (-(A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x))) +
          NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x))))) t := by
      have hprod := hL.clm_apply hR
      have hcm : (NormedSpace.exp (-t • A) * A) (BB (NormedSpace.exp (-t • A.adjoint) x)) =
          A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x))) := by
        have h1 : A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x))) =
            (A * NormedSpace.exp (-t • A)) (BB (NormedSpace.exp (-t • A.adjoint) x)) := rfl
        rw [h1, (commute_exp_smul A (-t)).eq]
      have heq_der :
          (-(NormedSpace.exp (-t • A) * A)) (BB (NormedSpace.exp (-t • A.adjoint) x)) +
            NormedSpace.exp (-t • A) (-BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x))) =
          -(A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x))) +
            NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x)))) := by
        have hneg1 : (-(NormedSpace.exp (-t • A) * A))
            (BB (NormedSpace.exp (-t • A.adjoint) x)) =
            -(A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x)))) := by
          change -((NormedSpace.exp (-t • A) * A) _) = -_; rw [hcm]
        have hneg2 : NormedSpace.exp (-t • A)
            (-BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x))) =
            -(NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x)))) :=
          map_neg _ _
        rw [hneg1, hneg2]; abel
      rw [← heq_der]
      exact hprod
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * α * s))
        (Real.exp (-2 * α * t) * (-2 * α)) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (-2 * α)).exp
    have hprod := hexp.smul hphi_x
    have hg_fn : (fun s : ℝ ↦ (g s) x) = (fun s : ℝ ↦ Real.exp (-2 * α * s)) •
        fun s ↦ NormedSpace.exp (-s • A) (BB (NormedSpace.exp (-s • A.adjoint) x)) := rfl
    have hg_der_eq :
        -(2 * α) • (g t) x - (A ((g t) x) + (g t) (A.adjoint x)) =
        Real.exp (-2 * α * t) •
          -(A (NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x))) +
            NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) (A.adjoint x)))) +
        (Real.exp (-2 * α * t) * (-2 * α)) •
          NormedSpace.exp (-t • A) (BB (NormedSpace.exp (-t • A.adjoint) x)) := by
      simp only [g, kleinmanIntegrand, BB, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        smul_smul]
      have hmul_c : -(2 * α) * Real.exp (-2 * α * t) = Real.exp (-2 * α * t) * (-2 * α) := by
        ring
      rw [hmul_c, smul_neg, smul_add]
      abel
    rw [hg_fn, hg_der_eq]
    exact hprod
  have hcont_deriv : Continuous (fun t : ℝ ↦
      -(2 * α) • (g t) x - (A ((g t) x) + (g t) (A.adjoint x))) := by
    have hg1 : Continuous fun t : ℝ ↦ (g t) x := hg_cont.clm_apply continuous_const
    have hg2 : Continuous fun t : ℝ ↦ (g t) (A.adjoint x) := hg_cont.clm_apply continuous_const
    exact (hg1.const_smul (-(2 * α))).sub ((A.continuous.comp hg1).add hg2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hgx_deriv t)
    (hcont_deriv.intervalIntegrable 0 T)
  have hg0 : (g 0) x = BB x := by simp [g, kleinmanIntegrand, BB]
  have hi_g : IntervalIntegrable (fun t : ℝ ↦ (g t) x) volume 0 T :=
    (hg_cont.clm_apply continuous_const).intervalIntegrable 0 T
  have hi_Ag : IntervalIntegrable (fun t : ℝ ↦ A ((g t) x)) volume 0 T :=
    (A.continuous.comp (hg_cont.clm_apply continuous_const)).intervalIntegrable 0 T
  have hi_gA : IntervalIntegrable (fun t : ℝ ↦ (g t) (A.adjoint x)) volume 0 T :=
    (hg_cont.clm_apply continuous_const).intervalIntegrable 0 T
  have hsmul : (∫ t in (0 : ℝ)..T, -(2 * α) • (g t) x) =
      -(2 * α) • ∫ t in (0 : ℝ)..T, (g t) x :=
    intervalIntegral.integral_smul (-(2 * α)) (fun t ↦ (g t) x)
  have hi_smul : IntervalIntegrable (fun t : ℝ ↦ -(2 * α) • (g t) x) volume 0 T :=
    hi_g.smul (-(2 * α))
  have hsub := intervalIntegral.integral_sub hi_smul (hi_Ag.add hi_gA)
  rw [hsmul, intervalIntegral.integral_add hi_Ag hi_gA, ← hZx, ← hAZx, ← hZAx] at hsub
  rw [hsub, hg0] at hftc
  change A (Z x) + Z (A.adjoint x) = -(2 * α) • Z x + BB x - (g T) x
  have h1 : A (Z x) + Z (A.adjoint x) = -(2 * α) • Z x - ((g T) x - BB x) := by
    rw [← hftc]; abel
  rw [h1]; abel

/-- **13.28 Kleinman Explicit Stabilizing Feedback under Controllability.**
If `(A, B)` satisfies the Kalman controllability criterion on `[0, T]` (`T > 0`) in a
finite-dimensional real Hilbert space `H`, then for **every** exponential decay rate `α > 0`,
Kleinman's explicit weighted Gramian feedback `K = -B† Z⁻¹` (with
`Z = ∫ t in 0..T, exp (-2 α t) • exp (-t A) B B† exp (-t A†)`) stabilizes `A + B K` with decay
rate `α`, establishing `IsStabilizable A B`. -/
@[main_result, folklore]
theorem kleinman_stabilizable_of_controllable [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hkal : ∀ y : H, (∀ k < Module.finrank ℝ H, B.adjoint ((A.adjoint ^ k) y) = 0) → y = 0) :
    ∃ K : H →L[ℝ] U, ∃ M : ℝ, 0 < M ∧
      ∀ t ≥ 0, ‖NormedSpace.exp (t • (A + B.comp K))‖ ≤ M * Real.exp (-α * t) := by
  let g := kleinmanIntegrand A B α
  have hg_cont : Continuous g := continuous_kleinmanIntegrand A B α
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : H →L[ℝ] H, Z = ∫ t in (0 : ℝ)..T, g t := ⟨_, rfl⟩
  have hZ_inner : ∀ y z : H, ⟪y, Z z⟫_ℝ =
      ∫ t in (0 : ℝ)..T, Real.exp (-2 * α * t) *
        ⟪B.adjoint (NormedSpace.exp (-t • A.adjoint) y),
          B.adjoint (NormedSpace.exp (-t • A.adjoint) z)⟫_ℝ := by
    intro y z
    have hint : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable 0 T
    have heval := (ContinuousLinearMap.apply ℝ H z).intervalIntegral_comp_comm hint
    have hgz : IntervalIntegrable (fun t : ℝ ↦ (g t) z) volume 0 T :=
      (hg_cont.clm_apply continuous_const).intervalIntegrable 0 T
    have hL := (innerSL ℝ y).intervalIntegral_comp_comm hgz
    change ((innerSL ℝ y) ((ContinuousLinearMap.apply ℝ H z) Z)) = _
    rw [hZ_eq, ← heval]
    simp only [ContinuousLinearMap.apply_apply]
    rw [← hL]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g, kleinmanIntegrand, innerSL_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, real_inner_smul_right]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left (NormedSpace.exp (-t • A)),
      exp_smul_adjoint, ← ContinuousLinearMap.adjoint_inner_left B]
  have hZ_sa : IsSelfAdjoint Z := by
    change Z.adjoint = Z
    ext y
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hZ_inner, hZ_inner]
    refine intervalIntegral.integral_congr fun t _ ↦ by rw [real_inner_comm]
  have hZ_pos : ∀ y : H, y ≠ 0 → 0 < ⟪y, Z y⟫_ℝ := by
    intro y hne
    have hnn : 0 ≤ ⟪y, Z y⟫_ℝ := by
      rw [hZ_inner]
      refine intervalIntegral.integral_nonneg hT.le fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    refine lt_of_le_of_ne hnn fun heq ↦ hne ?_
    have hzero : ∫ t in (0 : ℝ)..T, Real.exp (-2 * α * t) *
        ‖B.adjoint (NormedSpace.exp (-t • A.adjoint) y)‖ ^ 2 = 0 := by
      have hsq : (∫ t in (0 : ℝ)..T, Real.exp (-2 * α * t) *
          ‖B.adjoint (NormedSpace.exp (-t • A.adjoint) y)‖ ^ 2) = ⟪y, Z y⟫_ℝ := by
        rw [hZ_inner]
        refine intervalIntegral.integral_congr fun t _ ↦ by rw [real_inner_self_eq_norm_sq]
      rw [hsq, ← heq]
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-2 * α * t) *
        ‖B.adjoint (NormedSpace.exp (-t • A.adjoint) y)‖ ^ 2) (Icc 0 T) := by
      have hc1 : Continuous fun t : ℝ ↦ Real.exp (-2 * α * t) := by fun_prop
      have hc2 : Continuous fun t : ℝ ↦
          ‖B.adjoint (NormedSpace.exp (-t • A.adjoint) y)‖ ^ 2 :=
        (B.adjoint.continuous.comp
          (((continuous_exp_smul A.adjoint).comp continuous_neg).clm_apply
            continuous_const)).norm.pow 2
      exact (hc1.mul hc2).continuousOn
    have hy_exp : ∀ t ∈ Icc 0 T,
        B.adjoint (NormedSpace.exp (t • (-A).adjoint) y) = 0 := fun t ht ↦ by
      have hnt0 : B.adjoint (NormedSpace.exp (-t • A.adjoint) y) = 0 := by
        by_contra hne_b
        have hpos_int : 0 < ∫ s in (0 : ℝ)..T, Real.exp (-2 * α * s) *
            ‖B.adjoint (NormedSpace.exp (-s • A.adjoint) y)‖ ^ 2 :=
          intervalIntegral.integral_pos hT hcont
            (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            ⟨t, ht, mul_pos (Real.exp_pos _) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne_b))⟩
        exact hpos_int.ne' hzero
      have hadj : (-A).adjoint = -A.adjoint := by
        ext v
        refine ext_inner_left ℝ fun u ↦ ?_
        simp only [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right,
          inner_neg_left]
      rw [hadj, smul_neg, ← neg_smul]
      exact hnt0
    refine hkal y fun k _ ↦ ?_
    have hk := kalman_all_of_exp_adjoint_zero (A := -A) hT hy_exp k
    have hadj : (-A).adjoint = -A.adjoint := by
      ext v
      refine ext_inner_left ℝ fun u ↦ ?_
      simp only [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right,
        inner_neg_left]
    have hpow_neg : ∀ m : ℕ, ((-A.adjoint) ^ m) y = (-1 : ℝ) ^ m • ((A.adjoint ^ m) y) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : ((-A.adjoint) ^ (m + 1)) y = (-A.adjoint) (((-A.adjoint) ^ m) y) := by
          rw [pow_succ']; rfl
        have h2 : (-1 : ℝ) ^ (m + 1) • ((A.adjoint ^ (m + 1)) y) =
            (-1 : ℝ) ^ (m + 1) • A.adjoint ((A.adjoint ^ m) y) := by
          rw [pow_succ' A.adjoint m]; rfl
        rw [h1, ihm, h2, neg_apply, map_smul, pow_succ' (-1 : ℝ) m, mul_smul, neg_one_smul]
    rw [hadj, hpow_neg k, map_smul] at hk
    exact (smul_eq_zero_iff_right (pow_ne_zero k (by norm_num))).mp hk
  obtain ⟨_, P, hZP, hPZ, hP_sa, hP_pos⟩ := coercive_and_inv_of_pos hZ_sa hZ_pos
  obtain ⟨⟨cP, hcP, hP_coer⟩, _⟩ := coercive_and_inv_of_pos hP_sa hP_pos
  let BB : H →L[ℝ] H := B.comp B.adjoint
  have hZ_ftc : A * Z + Z * A.adjoint = -(2 * α) • Z + BB - g T := by
    rw [hZ_eq]; exact kleinmanIntegrand_ftc A B T α
  let K : H →L[ℝ] U := -B.adjoint.comp P
  have hlyap : ∀ x : H, ⟪x, ((A + B.comp K).adjoint.comp P + P.comp (A + B.comp K)) x⟫_ℝ ≤
      -2 * α * ⟪x, P x⟫_ℝ := by
    intro x
    let y : H := P x
    have hZy : Z y = x := by
      have h1 : Z y = (Z.comp P) x := rfl
      rw [h1, hZP]; rfl
    have hKx : K x = -B.adjoint y := by simp [K, y]
    have hlhs : ⟪x, ((A + B.comp K).adjoint.comp P + P.comp (A + B.comp K)) x⟫_ℝ =
        2 * ⟪y, (A + B.comp K) x⟫_ℝ := by
      rw [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
      have h2 : ⟪x, P ((A + B.comp K) x)⟫_ℝ = ⟪P x, (A + B.comp K) x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left P, hP_sa.adjoint_eq]
      rw [h2, real_inner_comm ((A + B.comp K) x) (P x), ← two_mul]
    have hAZ : 2 * ⟪y, A (Z y)⟫_ℝ = ⟪y, (A * Z + Z * A.adjoint) y⟫_ℝ := by
      have h1 : ⟪y, (Z * A.adjoint) y⟫_ℝ = ⟪y, A (Z y)⟫_ℝ := by
        have hmul : (Z * A.adjoint) y = Z (A.adjoint y) := rfl
        rw [hmul]; nth_rw 1 [← hZ_sa.adjoint_eq]
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm]
      have hmul2 : (A * Z) y = A (Z y) := rfl
      rw [add_apply, inner_add_right, hmul2, h1]
      ring
    have hBB : 2 * ⟪y, (B.comp K) x⟫_ℝ = -(2 * ‖B.adjoint y‖ ^ 2) := by
      rw [ContinuousLinearMap.comp_apply, hKx, map_neg, inner_neg_right,
        ← ContinuousLinearMap.adjoint_inner_left B, real_inner_self_eq_norm_sq]
      ring
    have hgT_nn : 0 ≤ ⟪y, (g T) y⟫_ℝ := by
      simp only [g, kleinmanIntegrand, smul_apply, ContinuousLinearMap.comp_apply,
        real_inner_smul_right]
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [← ContinuousLinearMap.adjoint_inner_left (NormedSpace.exp (-T • A)), exp_smul_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left B, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hBB_nn : 0 ≤ ⟪y, BB y⟫_ℝ := by
      have h1 : BB y = B (B.adjoint y) := rfl
      rw [h1, ← ContinuousLinearMap.adjoint_inner_left B,
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hZ_eq : ⟪y, Z y⟫_ℝ = ⟪x, P x⟫_ℝ := by
      rw [hZy, real_inner_comm]
    rw [hlhs, add_apply, inner_add_right, mul_add, ← hZy, hAZ, hZy, hBB]
    have hsub : ⟪y, (A * Z + Z * A.adjoint) y⟫_ℝ =
        -(2 * α) * ⟪y, Z y⟫_ℝ + ⟪y, BB y⟫_ℝ - ⟪y, (g T) y⟫_ℝ := by
      rw [hZ_ftc]
      simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
        real_inner_smul_right]
    have hBB_sq : ⟪y, BB y⟫_ℝ = ‖B.adjoint y‖ ^ 2 := by
      have h1 : BB y = B (B.adjoint y) := rfl
      rw [h1, ← ContinuousLinearMap.adjoint_inner_left B,
        real_inner_self_eq_norm_sq]
    rw [hsub, hBB_sq, hZ_eq]
    linarith [hBB_nn, hgT_nn]
  obtain ⟨M, hM, hdecay⟩ :=
    exp_decay_of_lyapunov_inequality hP_sa hcP hP_coer hα hlyap
  exact ⟨K, M, hM, hdecay⟩

/-- **13.28 Output-Injection Detectability Duality.**
`(A, C)` is detectable (`IsStabilizable A† C†`) if and only if there exists an output-injection
observer gain `L : Y →L[ℝ] H` such that `A + L ∘ C` is exponentially stable (`IsHurwitz`). -/
@[main_result, folklore]
theorem detectable_duality (A : H →L[ℝ] H) (C : H →L[ℝ] Y) :
    IsDetectable A C ↔ ∃ L : Y →L[ℝ] H, IsHurwitz (A + L.comp C) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.adjoint, ?_⟩
    rw [← isHurwitz_adjoint_iff]
    simpa [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using hK
  · rintro ⟨L, hL⟩
    refine ⟨L.adjoint, ?_⟩
    rw [← isHurwitz_adjoint_iff] at hL
    simpa [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using hL

/-- **13.28 Hautus Necessary Condition for Stabilizability (Real and Complex-Conjugate Modes).**
If `(A, B)` is stabilizable, then:
1. every real unstable eigenvector `A† y = μ • y` (`μ ≥ 0`) with `B† y = 0` satisfies `y = 0`;
2. every complex-conjugate unstable eigenplane `(A† y₁ = α • y₁ - ω • y₂, A† y₂ = ω • y₁ + α • y₂)`
   with `α ≥ 0` and `B† y₁ = 0`, `B† y₂ = 0` satisfies `y₁ = 0 ∧ y₂ = 0`. -/
@[main_result, folklore]
theorem hautus_necessary_of_stabilizable (A : H →L[ℝ] H) (B : U →L[ℝ] H)
    (hstab : IsStabilizable A B) :
    (∀ μ : ℝ, 0 ≤ μ → ∀ y : H, A.adjoint y = μ • y → B.adjoint y = 0 → y = 0) ∧
      (∀ α ω : ℝ, 0 ≤ α → ∀ y₁ y₂ : H,
        A.adjoint y₁ = α • y₁ - ω • y₂ → A.adjoint y₂ = ω • y₁ + α • y₂ →
        B.adjoint y₁ = 0 → B.adjoint y₂ = 0 → y₁ = 0 ∧ y₂ = 0) := by
  rcases hstab with ⟨K, hK⟩
  have hK_adj : IsHurwitz (A + B.comp K).adjoint := (isHurwitz_adjoint_iff _).mpr hK
  rcases hK_adj with ⟨M, c, hM, hc, hdecay⟩
  let M_adj : H →L[ℝ] H := (A + B.comp K).adjoint
  have hM_eq : ∀ y : H, B.adjoint y = 0 → M_adj y = A.adjoint y := fun y hy ↦ by
    simp [M_adj, ContinuousLinearMap.adjoint_comp, hy]
  refine ⟨?_, ?_⟩
  · intro μ hμ y hyA hyB
    have hMy : M_adj y = μ • y := (hM_eq y hyB).trans hyA
    have hflow : ∀ t : ℝ, NormedSpace.exp (t • M_adj) y = Real.exp (μ * t) • y := by
      intro t
      let f : ℝ → H := fun s ↦ Real.exp (-s * μ) • NormedSpace.exp (s • M_adj) y
      have hder : ∀ s : ℝ, HasDerivAt f 0 s := by
        intro s
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * μ))
            (Real.exp (-s * μ) * (-μ)) s := by
          have := ((hasDerivAt_id s).neg.mul_const μ).exp
          simpa using this
        have hsol := hasDerivAt_exp_smul_apply M_adj y s
        have hcomm : M_adj (NormedSpace.exp (s • M_adj) y) =
            NormedSpace.exp (s • M_adj) (M_adj y) := by
          have h1 : M_adj (NormedSpace.exp (s • M_adj) y) =
              (M_adj * NormedSpace.exp (s • M_adj)) y := rfl
          have h2 : NormedSpace.exp (s • M_adj) (M_adj y) =
              (NormedSpace.exp (s • M_adj) * M_adj) y := rfl
          rw [h1, h2, (commute_exp_smul M_adj s).eq]
        rw [hcomm, hMy, map_smul] at hsol
        have hprod := hexp.smul hsol
        convert hprod using 1
        simp only [smul_smul]; module
      have h0 : f 0 = y := by simp [f]
      have hconst : f t = y := h0 ▸
        is_const_of_deriv_eq_zero (fun s ↦ (hder s).differentiableAt)
          (fun s ↦ (hder s).deriv) t 0
      have hmul := congrArg (fun v : H ↦ Real.exp (μ * t) • v) hconst
      have hcancel : Real.exp (μ * t) * Real.exp (-(t * μ)) = 1 := by
        rw [← Real.exp_add, show μ * t + -(t * μ) = 0 by ring, Real.exp_zero]
      simpa [f, smul_smul, hcancel] using hmul
    by_contra hne
    have hnorm_y : 0 < ‖y‖ := norm_pos_iff.mpr hne
    have hcontra : ∀ t ≥ 0, Real.exp (μ * t) * ‖y‖ ≤ M * Real.exp (-c * t) * ‖y‖ := fun t ht ↦ by
      have h1 := hflow t
      have h2 := (NormedSpace.exp (t • M_adj)).le_opNorm y
      rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (hdecay t ht) hnorm_y.le)
    have ht_bd : ∀ t ≥ 0, 1 ≤ M * Real.exp (-c * t) := fun t ht ↦ by
      have hle : 1 ≤ Real.exp (μ * t) := Real.one_le_exp (mul_nonneg hμ ht)
      have hdiv := (mul_le_mul_iff_left₀ hnorm_y).mp (hcontra t ht)
      exact hle.trans hdiv
    have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (Tendsto.comp Real.tendsto_exp_atBot
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))))
    have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ht_bd t ht)
    exact absurd hle0 (by norm_num)
  · intro α ω hα y₁ y₂ hA1 hA2 hB1 hB2
    have hM1 : M_adj y₁ = α • y₁ - ω • y₂ := (hM_eq y₁ hB1).trans hA1
    have hM2 : M_adj y₂ = ω • y₁ + α • y₂ := (hM_eq y₂ hB2).trans hA2
    let u : ℝ → H := fun t ↦ Real.exp (α * t) •
      (Real.cos (ω * t) • y₁ - Real.sin (ω * t) • y₂)
    let v : ℝ → H := fun t ↦ Real.exp (α * t) •
      (Real.sin (ω * t) • y₁ + Real.cos (ω * t) • y₂)
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (M_adj (u t)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul α).exp
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul ω).cos
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul ω).sin
      have hinner : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) • y₁ - Real.sin (ω * s) • y₂)
          ((-Real.sin (ω * t) * ω) • y₁ - (Real.cos (ω * t) * ω) • y₂) t :=
        (hcos.smul_const y₁).sub (hsin.smul_const y₂)
      have hprod := hexp.smul hinner
      convert hprod using 1
      simp only [u, map_smul, map_sub, hM1, hM2]
      module
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (M_adj (v t)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul α).exp
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul ω).cos
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul ω).sin
      have hinner : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) • y₁ + Real.cos (ω * s) • y₂)
          ((Real.cos (ω * t) * ω) • y₁ + (-Real.sin (ω * t) * ω) • y₂) t :=
        (hsin.smul_const y₁).add (hcos.smul_const y₂)
      have hprod := hexp.smul hinner
      convert hprod using 1
      simp only [v, map_smul, map_add, hM1, hM2]
      module
    have hexp_eq : ∀ (w : ℝ → H), (∀ t : ℝ, HasDerivAt w (M_adj (w t)) t) →
        ∀ t : ℝ, w t = NormedSpace.exp (t • M_adj) (w 0) := by
      intro w hw_der t
      let q : ℝ → H := fun s ↦ NormedSpace.exp (-s • M_adj) (w s)
      have hq_der : ∀ s : ℝ, HasDerivAt q 0 s := by
        intro s
        have hexp_neg : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-r • M_adj))
            (-(NormedSpace.exp (-s • M_adj) * M_adj)) s := hasDerivAt_exp_neg_smul M_adj s
        have h0 : (-(NormedSpace.exp (-s • M_adj) * M_adj)) (w s) +
            NormedSpace.exp (-s • M_adj) (M_adj (w s)) = 0 := by
          change -(NormedSpace.exp (-s • M_adj) (M_adj (w s))) +
            NormedSpace.exp (-s • M_adj) (M_adj (w s)) = 0
          exact neg_add_cancel _
        rw [← h0]
        exact hexp_neg.clm_apply (hw_der s)
      have h0 : q 0 = w 0 := by simp [q]
      have hq0 : q t = w 0 := h0 ▸
        is_const_of_deriv_eq_zero (fun s ↦ (hq_der s).differentiableAt)
          (fun s ↦ (hq_der s).deriv) t 0
      have hmul := congrArg (fun v : H ↦ NormedSpace.exp (t • M_adj) v) hq0
      have hm : NormedSpace.exp (t • M_adj) (NormedSpace.exp (-t • M_adj) (w t)) =
          (NormedSpace.exp (t • M_adj) * NormedSpace.exp (-t • M_adj)) (w t) := rfl
      change NormedSpace.exp (t • M_adj) (q t) = _ at hmul
      rw [show q t = NormedSpace.exp (-t • M_adj) (w t) from rfl, hm,
        exp_smul_mul_exp_neg_smul] at hmul
      change w t = _ at hmul
      exact hmul
    have hu_eq : ∀ t : ℝ, u t = NormedSpace.exp (t • M_adj) y₁ := fun t ↦ by
      have h := hexp_eq u hu_deriv t
      simpa [u] using h
    have hv_eq : ∀ t : ℝ, v t = NormedSpace.exp (t • M_adj) y₂ := fun t ↦ by
      have h := hexp_eq v hv_deriv t
      simpa [v] using h
    have hnorm_sq_id : ∀ t : ℝ, ‖u t‖ ^ 2 + ‖v t‖ ^ 2 =
        Real.exp (2 * α * t) * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := fun t ↦ by
      simp only [u, v, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul]
      have hsum_sq :
          ‖Real.cos (ω * t) • y₁ - Real.sin (ω * t) • y₂‖ ^ 2 +
            ‖Real.sin (ω * t) • y₁ + Real.cos (ω * t) • y₂‖ ^ 2 =
          ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, real_inner_smul_left,
          real_inner_smul_right]
        have hc2s2 := Real.cos_sq_add_sin_sq (ω * t)
        nlinarith
      calc (Real.exp (2 * (α * t)) * ‖Real.cos (ω * t) • y₁ - Real.sin (ω * t) • y₂‖ ^ 2 +
            Real.exp (2 * (α * t)) * ‖Real.sin (ω * t) • y₁ + Real.cos (ω * t) • y₂‖ ^ 2)
        _ = Real.exp (2 * α * t) *
              (‖Real.cos (ω * t) • y₁ - Real.sin (ω * t) • y₂‖ ^ 2 +
                ‖Real.sin (ω * t) • y₁ + Real.cos (ω * t) • y₂‖ ^ 2) := by ring_nf
        _ = Real.exp (2 * α * t) * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by rw [hsum_sq]
    have hupper : ∀ t ≥ 0, ‖u t‖ ^ 2 + ‖v t‖ ^ 2 ≤
        (M * Real.exp (-c * t)) ^ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := fun t ht ↦ by
      have h1 : ‖u t‖ ≤ M * Real.exp (-c * t) * ‖y₁‖ := by
        rw [hu_eq]
        exact ((NormedSpace.exp (t • M_adj)).le_opNorm y₁).trans
          (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))
      have h2 : ‖v t‖ ≤ M * Real.exp (-c * t) * ‖y₂‖ := by
        rw [hv_eq]
        exact ((NormedSpace.exp (t • M_adj)).le_opNorm y₂).trans
          (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))
      nlinarith [sq_nonneg ‖u t‖, sq_nonneg ‖v t‖,
        pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
    have hzero_sum : ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 = 0 := by
      by_contra hnz
      have hpos_sum : 0 < ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hnz)
      have hle_exp : ∀ t ≥ 0, 1 ≤ (M * Real.exp (-c * t)) ^ 2 := fun t ht ↦ by
        have h1 : Real.exp (2 * α * t) * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) ≤
            (M * Real.exp (-c * t)) ^ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
          rw [← hnorm_sq_id t]; exact hupper t ht
        have h2 := (mul_le_mul_iff_left₀ hpos_sum).mp h1
        exact (Real.one_le_exp (by positivity)).trans h2
      have hlim : Tendsto (fun t : ℝ ↦ (M * Real.exp (-c * t)) ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ M * Real.exp (-c * t)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul (Tendsto.comp Real.tendsto_exp_atBot
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))))
        simpa using h0.pow 2
      have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hle_exp t ht)
      exact absurd hle0 (by norm_num)
    have hy1 : ‖y₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖]
    have hy2 : ‖y₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hy1), norm_eq_zero.mp (sq_eq_zero_iff.mp hy2)⟩

end StabilizabilityDetectability

end OptimizationDynamics.OptimalControl
