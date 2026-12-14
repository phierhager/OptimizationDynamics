/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation.Limit
import OptimizationDynamics.Meta.Provenance

/-!
# Internal chain transitivity for perturbed solutions

The limit set of a bounded perturbed solution is compact and nonempty. Each
sufficiently late window can be approximated by a genuine solution inside
the limit set. By joining a finite partition of a late excursion, one obtains
chains of arbitrary minimum duration between any two limit points.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite chain of inclusion solution segments that stay in `K`.
The segments have duration at least `T` and jumps shorter than `ε`. -/
inductive InclusionChain (A : E → Set E) (K : Set E) (ε T : ℝ) : E → E → Prop
  | segment {q : E} (y : ℝ → E) (τ : ℝ) (hsol : IsDifferentialInclusionSolution A y)
      (hduration : T ≤ τ) (hstay : MapsTo y (Icc 0 τ) K) (hjump : dist (y τ) q < ε) :
      InclusionChain A K ε T (y 0) q
  | trans {p q r : E} :
      InclusionChain A K ε T p q → InclusionChain A K ε T q r → InclusionChain A K ε T p r

/-- A set is internally chain transitive for the inclusion if every pair of
its points can be joined by chains of arbitrarily long segments with
arbitrarily small jumps. -/
def IsInternallyChainTransitiveFor (A : E → Set E) (K : Set E) : Prop :=
  ∀ ε T : ℝ, 0 < ε → 0 < T → ∀ ⦃p q⦄, p ∈ K → q ∈ K → InclusionChain A K ε T p q

private theorem inclusionChain_of_uniform_windows {A : E → Set E} {K : Set E}
    {x : ℝ → E} {B ε T τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 ≤ τ) (hτ : T ≤ τ)
    (hshadow : ∀ t ≥ B, ∃ y : ℝ → E,
      IsDifferentialInclusionSolution A y ∧
      (∀ s, y s ∈ K) ∧ ∀ s ∈ Icc 0 τ, dist (y s) (x (t + s)) < ε / 3)
    {q : E} (n : ℕ) {t : ℝ} (ht : B ≤ t) {y : ℝ → E}
    (hy : IsDifferentialInclusionSolution A y) (hyK : ∀ s, y s ∈ K)
    (hnear : ∀ s ∈ Icc 0 τ, dist (y s) (x (t + s)) < ε / 3)
    (hend : dist (x (t + ((n : ℝ) + 1) * τ)) q < ε / 3) :
    InclusionChain A K ε T (y 0) q := by
  induction n generalizing t y with
  | zero =>
    have hp := hnear τ ⟨hτ₀, le_rfl⟩
    have hend' : dist (x (t + τ)) q < ε / 3 := by
      simpa only [Nat.cast_zero, zero_add, one_mul] using hend
    have hd := dist_triangle (y τ) (x (t + τ)) q
    exact .segment y τ hy hτ (fun s _ ↦ hyK s) (by linarith only [hp, hend', hd, hε])
  | succ n ih =>
    have ht' : B ≤ t + τ := ht.trans (le_add_of_nonneg_right hτ₀)
    obtain ⟨z, hz, hzK, hza⟩ := hshadow (t + τ) ht'
    have hjump : dist (y τ) (z 0) < ε := by
      have hp := hnear τ ⟨hτ₀, le_rfl⟩
      have hz0 := hza 0 ⟨le_rfl, hτ₀⟩
      rw [add_zero, dist_comm (z 0)] at hz0
      have hd := dist_triangle (y τ) (x (t + τ)) (z 0)
      linarith only [hp, hz0, hd, hε]
    have hend' : dist (x ((t + τ) + ((n : ℝ) + 1) * τ)) q < ε / 3 := by
      have heq : (t + τ) + ((n : ℝ) + 1) * τ = t + (((n + 1 : ℕ) : ℝ) + 1) * τ := by
        push_cast
        ring
      rwa [heq]
    exact (InclusionChain.segment y τ hy hτ (fun s _ ↦ hyK s) hjump).trans
      (ih ht' hz hzK hza hend')

variable [FiniteDimensional ℝ E] {A : E → Set E} {x w : ℝ → E}

/-- The limit set of a bounded perturbed solution of the Marchaud inclusion is
internally chain transitive. This is the limit-set theorem of [benaim2005],
Theorem 3.6, in the sign convention `x' ∈ -A(x)`. -/
@[main_result, cite benaim2005 "Theorem 3.6, internally chain transitive limit set"
  (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.limitSet_internallyChainTransitive
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) :
    IsInternallyChainTransitiveFor A (trajectoryLimitSet atTop x) := by
  intro ε T hε hT p q hp hq
  let K := trajectoryLimitSet atTop x
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h.eventually_shadow_omegaLimit hA hR (2 * T) hε₃)
  obtain ⟨U, hU, hxp⟩ := mapClusterPt_iff_ultrafilter.mp (mem_trajectoryLimitSet.mp hp)
  obtain ⟨W, y, hW, hy, hyK, hyconv⟩ := h.exists_limit_of_translates hA hR hU
  have hy₀ : y 0 = p := by
    have ht := (hyconv 0 0).tendsto_at (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
    simp only [add_zero] at ht
    exact tendsto_nhds_unique ht (hxp.mono_left hW)
  obtain ⟨t₀, ht₀, hynear⟩ := (((eventually_ge_atTop B).filter_mono (hW.trans hU)).and
    (Metric.tendstoUniformlyOn_iff.mp (hyconv 0 T) (ε / 3) hε₃)).exists
  let t := t₀ + T
  have ht : B ≤ t := ht₀.trans (le_add_of_nonneg_right hT.le)
  have hq' := (mem_trajectoryLimitSet.mp hq).frequently
    (Metric.ball_mem_nhds q hε₃)
  obtain ⟨b, hbq, hb⟩ := (hq'.and_eventually (eventually_ge_atTop (t + T))).exists
  let d := b - t
  have hd : T ≤ d := by dsimp [d]; linarith only [hb]
  let N := ⌊d / T⌋₊
  have hN : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn := Nat.lt_floor_add_one (d / T)
    change d / T < (N : ℝ) + 1 at hn
    rw [hz, Nat.cast_zero, zero_add, div_lt_one hT] at hn
    exact (not_lt_of_ge hd) hn
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  let τ := d / (N : ℝ)
  have hτ : T ≤ τ := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have hh := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (hT.le.trans hd) hT.le))
    simpa only [N, mul_comm] using hh
  have hτ' : τ ≤ 2 * T := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have hh := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (d / T))
    change d < ((N : ℝ) + 1) * T at hh
    have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith only [hh, mul_le_mul_of_nonneg_right hN' hT.le]
  have hshadow (u : ℝ) (hu : B ≤ u) : ∃ z : ℝ → E,
      IsDifferentialInclusionSolution A z ∧ (∀ s, z s ∈ K) ∧
      ∀ s ∈ Icc 0 τ, dist (z s) (x (u + s)) < ε / 3 := by
    obtain ⟨z, hz, hzK, hznear⟩ := hB u hu
    exact ⟨z, hz, hzK, fun s hs ↦ hznear s ⟨hs.1, hs.2.trans hτ'⟩⟩
  obtain ⟨z, hz, hzK, hznear⟩ := hshadow t ht
  have hstart : dist (y T) (z 0) < ε := by
    have hdz := hznear 0 ⟨le_rfl, hT.le.trans hτ⟩
    rw [add_zero, dist_comm (z 0)] at hdz
    have hd' := dist_triangle (y T) (x t) (z 0)
    linarith only [hd', hynear T ⟨hT.le, le_rfl⟩, hdz, hε]
  have hfirst : InclusionChain A K ε T p (z 0) := by
    rw [← hy₀]
    exact .segment y T hy le_rfl (fun s _ ↦ hyK s) hstart
  have heq : t + ((n : ℝ) + 1) * τ = b := by
    have hN' : (N : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hn
    have hτd : (N : ℝ) * τ = d := by
      dsimp only [τ]
      rw [← mul_div_assoc]
      field_simp [Nat.cast_ne_zero.mpr hN.ne']
    rw [← hN', hτd]
    dsimp only [d]
    ring
  exact hfirst.trans (inclusionChain_of_uniform_windows hε (hT.le.trans hτ) hτ hshadow n
    ht hz hzK hznear (by rw [heq]; exact hbq))

/-- The nonempty compact omega-limit set of a bounded perturbed solution is
internally chain transitive, as in [benaim2005], Theorem 3.6. -/
@[main_result, cite benaim2005 "Theorem 3.6, compact internally chain transitive limit set"
  (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.nonempty_compact_internallyChainTransitive_limitSet
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) :
    (trajectoryLimitSet atTop x).Nonempty ∧ IsCompact (trajectoryLimitSet atTop x) ∧
      IsInternallyChainTransitiveFor A (trajectoryLimitSet atTop x) := by
  have htail : ∀ᶠ t : ℝ in atTop, x t ∈ Metric.closedBall (0 : E) R :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR t ht
  exact ⟨trajectoryLimitSet_nonempty (isCompact_closedBall _ _) htail,
    isCompact_trajectoryLimitSet (isCompact_closedBall _ _) htail,
    h.limitSet_internallyChainTransitive hA hR⟩

@[deprecated (since := "2026-12-13")]
alias IsDifferentialInclusionPerturbedSolution.nonempty_compact_limitSet :=
  IsDifferentialInclusionPerturbedSolution.nonempty_compact_internallyChainTransitive_limitSet

end OptimizationDynamics
