/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Geodesic.Anchored
import OptimizationDynamics.Meta.Provenance

/-!
# Metric minimizing movements

An exact proximal step minimizes the energy plus half the squared distance
scaled by the inverse stepsize. The set carries the effective domain. A
compatible anchored interpolation gives the discrete evolution variational
inequality, and midpoint coercivity gives attainment on a complete domain.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {Z : Type*} [MetricSpace Z] {S : Set Z} {G : AnchoredGeodesicSpace Z}
  {φ : Z → ℝ} {τ κ : ℝ} {x y : Z}

/-- One step of minimizing movements from x at stepsize τ. -/
def IsMinimizingMovementStep (φ : Z → ℝ) (S : Set Z) (τ : ℝ) (x y : Z) : Prop :=
  y ∈ S ∧ IsMinOn (fun z ↦ τ * φ z + dist z x ^ 2 / 2) S y

/-- An exact minimizing movement dissipates energy and pays for its displacement. -/
theorem IsMinimizingMovementStep.energy_add_cost_le (h : IsMinimizingMovementStep φ S τ x y)
    (hx : x ∈ S) : τ * φ y + dist y x ^ 2 / 2 ≤ τ * φ x := by
  have hh := h.2 hx
  change τ * φ y + dist y x ^ 2 / 2 ≤ τ * φ x + dist x x ^ 2 / 2 at hh
  simpa only [dist_self, zero_pow two_ne_zero, zero_div, add_zero] using hh

/-- The discrete evolution variational inequality of a proximal step. The
squared-distance decrease has a curvature correction and an explicit
displacement term as in [ambrosio2008]. -/
@[main_result, cite ambrosio2008 "Discrete evolution variational inequality"
  (relation := specializes)]
theorem IsMinimizingMovementStep.discrete_evi (h : IsMinimizingMovementStep φ S τ x y)
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2)
    (hS : G.InterpClosed S) (hφ : G.StrongGeodesicConvexOn S κ φ) (hτ : 0 < τ)
    {z : Z} (hz : z ∈ S) :
    (dist y z ^ 2 - dist x z ^ 2) / (2 * τ) + κ / 2 * dist y z ^ 2 + φ y ≤
      φ z - dist y x ^ 2 / (2 * τ) := by
  have hm : IsMinOn (fun u ↦ τ * φ u + G.dsq u x / 2) S y := by simpa only [hd] using h.2
  have hineq := AnchoredGeodesicSpace.three_point_strong hS hφ hτ.le h.1 hm hz
  simp only [hd, dist_comm z] at hineq
  apply (le_of_mul_le_mul_right _ (show 0 < 2 * τ by positivity))
  have hdiv : ∀ a : ℝ, a / (2 * τ) * (2 * τ) = a := fun a ↦ div_mul_cancel₀ a (by positivity)
  rw [add_mul, add_mul, sub_mul, hdiv, hdiv]
  nlinarith only [hineq]

/-- At each positive step for which the penalized objective is strongly convex,
a finite energy bounded below on its closed effective domain gives a unique
proximal minimizer. This is a metric minimizing-sequence argument using the
midpoint inequality of [ambrosio2008]. -/
@[main_result, cite ambrosio2008 "Existence and uniqueness for the time-discrete variational scheme"
  (relation := specializes)]
theorem existsUnique_minimizingMovementStep [CompleteSpace Z]
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hne : S.Nonempty)
    (hclosed : IsClosed S) (hepi : IsClosed {p : Z × ℝ | p.1 ∈ S ∧ φ p.1 ≤ p.2})
    (hlower : BddBelow (φ '' S)) (hφ : G.StrongGeodesicConvexOn S κ φ)
    (hτ : 0 < τ) (hc : 0 < 1 + τ * κ) (x : Z) :
    ∃! y, IsMinimizingMovementStep φ S τ x y := by
  let F := fun z ↦ τ * φ z + dist z x ^ 2 / 2
  let b := sInf (F '' S)
  have hb : BddBelow (F '' S) := by
    obtain ⟨m, hm⟩ := hlower
    refine ⟨τ * m, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hm (mem_image_of_mem _ hz)) hτ.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hlow z (hz : z ∈ S) : b ≤ F z := csInf_le hb (mem_image_of_mem _ hz)
  have hmid a c (ha : a ∈ S) (hc' : c ∈ S) :
      b ≤ (F a + F c) / 2 - (1 + τ * κ) * dist a c ^ 2 / 8 := by
    have hmem := hS x ha hc' (1 / 2) (by norm_num) (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_left (hφ x ha hc' (1 / 2) (by norm_num) (by norm_num)) hτ.le
    have h₂ := G.dsq_interp_base_le x a c (1 / 2) (by norm_num) (by norm_num)
    simp only [hd] at h₁ h₂
    have hh := hlow _ hmem
    dsimp [F] at hh ⊢
    nlinarith only [hh, h₁, h₂]
  let r := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq (n : ℕ) : ∃ z ∈ S, F z < b + r n := by
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image F)
      (show b < b + r n by dsimp [r]; linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨z, hz, h⟩
  choose z hz hzF using hseq
  have hC : CauchySeq z := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hpos : 0 < (1 + τ * κ) * ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hpos))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    have hh := (hmid _ _ (hz i) (hz j))
    by_contra! h
    have hle := mul_le_mul_of_nonneg_left h hc.le
    linarith only [hh, hzF i, hzF j, hN i hi, hN j hj, hle]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  have hyS := hclosed.mem_of_tendsto hy (Eventually.of_forall hz)
  have hsub (r : ℝ) : IsClosed {z ∈ S | F z ≤ r} := by
    let j := fun z : Z ↦ (z, (r - dist z x ^ 2 / 2) / τ)
    have hj : Continuous j := by dsimp [j]; fun_prop
    convert hepi.preimage hj using 1
    ext z
    change (z ∈ S ∧ F z ≤ r) ↔ z ∈ S ∧ φ z ≤ (r - dist z x ^ 2 / 2) / τ
    rw [le_div_iff₀' hτ]
    dsimp [F]
    rw [le_sub_iff_add_le]
  have hyF : F y ≤ b := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hs : ∀ᶠ n in atTop, z n ∈ {a ∈ S | F a ≤ b + ε} := by
      filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
      exact ⟨hz n, (hzF n).le.trans (by linarith)⟩
    exact ((hsub (b + ε)).mem_of_tendsto hy hs).2
  have hm : IsMinimizingMovementStep φ S τ x y := ⟨hyS, fun z hz ↦ hyF.trans (hlow z hz)⟩
  refine ⟨y, hm, fun a ha ↦ ?_⟩
  have haF : F a ≤ b := (ha.2 hyS).trans hyF
  have ht := hmid a y ha.1 hyS
  have hzero : (1 + τ * κ) * dist a y ^ 2 ≤ 0 := by linarith only [haF, hyF, ht]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hzero hc) (sq_nonneg _)))

/-- A sequence of exact steps exists for any admissible positive stepsizes. -/
theorem exists_minimizingMovement [CompleteSpace Z]
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hne : S.Nonempty)
    (hclosed : IsClosed S) (hepi : IsClosed {p : Z × ℝ | p.1 ∈ S ∧ φ p.1 ≤ p.2})
    (hlower : BddBelow (φ '' S)) (hφ : G.StrongGeodesicConvexOn S κ φ) {step : ℕ → ℝ}
    (hstep : ∀ n, 0 < step n) (hc : ∀ n, 0 < 1 + step n * κ) (x : Z) :
    ∃ u : ℕ → Z, u 0 = x ∧ ∀ n, IsMinimizingMovementStep φ S (step n) (u n) (u (n + 1)) := by
  have hJ (n : ℕ) (p : Z) := (existsUnique_minimizingMovementStep hd hS hne hclosed hepi hlower hφ
    (hstep n) (hc n) p).exists
  choose J hJ using hJ
  refine ⟨Nat.rec x (fun n p ↦ J n p), rfl, fun n ↦ hJ n _⟩

end OptimizationDynamics
