/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MeanField.FiniteMirror
public import OptimizationDynamics.Game.MeanField.FinitePotential
import OptimizationDynamics.Game.MeanField.FiniteHistory
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.Convergence.MirrorDescent.RelativeSmooth
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Actual mean-field quartic mirror potential and full-history rates

The original discounted game, its scalar population potential and its frozen cost
field determine the actual constructed mirror updates. The shared derivative
descent lemma and proved quartic coercivity derive relative smoothness; the
existing mirror theorem gives the actual potential rate. Native compact attainment
constructs an original equilibrium. A feasible segment and that attained minimum
give a last-iterate VI gap and the original full-history representative-agent bound.

The conclusions concern actual discounted occupancies and their realizing policies.
They do not assert convergence of policies, physical-time population evolution,
finite-player Nash approximation, intrinsic measure geometry or PDE learning.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped BigOperators NNReal

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]

variable [∀ s, Nonempty (A s)]

omit [∀ s, Nonempty (A s)] in
/-- For a convex original mean-field potential and Lipschitz original frozen
cost derivative, the constructed quartic mirror iterates have `O(1/n)` potential
error against every feasible occupancy. Relative smoothness is derived from the
original field and the proved quartic remainder; no model or rate certificate is supplied. -/
@[folklore, main_result,
  convergence (problem := potential) (algorithm := mirrorDescent)
    (mode := lastIterate)
    (rate := "O(1/n) original mean-field potential error for constructed quartic mirror iterates")]
theorem mirrorDescent_objective_gap_le (G : FiniteMeanFieldGame S A) (μ : S → ℝ) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : ℝ≥0} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {η : ℝ} (hη : 0 < η) (hηL : η * L ≤ 1)
    {x₀ z : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀)
    (hz : G.base.IsOccupancy μ z) {n : ℕ} (hn : 0 < n) :
    G.potentialObjective Φ (mirrorDescent G μ η x₀ n) - G.potentialObjective Φ z ≤
      occupancyMirrorRegularizer.divergence z x₀ / (η * n) := by
  apply mirrorDescent_objective_gap_le_of_relative_smooth
    (mirrorDescentOracle_firstOrderOptimal G μ).toOn
    hx₀ hη hηL hz
  · intro x y hx hy
    have h := hc.fderiv_apply_sub_le hx hy (G.hasFDerivAt_potentialObjective x (hΦ x hx))
    linarith
  · intro x y hx hy
    have h := descentLemma_fderiv hc.1 hx hy
      (fun x hx ↦ G.hasFDerivAt_potentialObjective x (hΦ x hx)) hLip
    have hb := mul_le_mul_of_nonneg_left (occupancyMirror_divergence_ge y x) L.coe_nonneg
    change G.potentialObjective Φ y ≤ G.potentialObjective Φ x +
      G.objectiveFunctional (population x) (y - x) + L * occupancyMirrorRegularizer.divergence y x
    nlinarith
  · exact hn

/-- Original differentiable convex potential and Lipschitz frozen costs construct
an actual mean-field equilibrium and an `O(1/√n)` last-iterate guarantee against
every original full-history randomized representative-agent deviation. A feasible
segment and the actual potential minimum derive the VI gap; no gap or optimizer
certificate is supplied. The population is the realized policy's own discounted marginal. -/
@[folklore, main_result,
  convergence (problem := potential) (algorithm := mirrorDescent)
    (mode := lastIterate)
    (rate := "O(1/sqrt(n)) original full-history representative-agent deviation bound")]
theorem mirrorDescent_exists_equilibrium_history_rate (G : FiniteMeanFieldGame S A) (μ : S → ℝ)
    (hμ : μ ∈ simplex S) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : ℝ≥0} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {η : ℝ} (hη : 0 < η) (hηL : η * L ≤ 1)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) :
    ∃ πstar : StationaryPolicy S A, G.IsEquilibrium μ (G.base.occupancy πstar μ) ∧
      ∀ n : ℕ, 0 < n → ∀ σ : FullHistoryPolicy A,
        (G.frozenMDP
          (population (G.base.occupancy (mirrorDescentPolicy G μ η hx₀ n) μ))).historyReturn
          (fun _ _ ↦ mirrorDescentPolicy G μ η hx₀ n) μ ≤
        (G.frozenMDP
          (population (G.base.occupancy (mirrorDescentPolicy G μ η hx₀ n) μ))).historyReturn σ μ +
          (occupancyMirrorRegularizer.divergence (G.base.occupancy πstar μ) x₀ / η +
            (L : ℝ) * Metric.diam {x | G.base.IsOccupancy μ x} ^ 2 / 2) / Real.sqrt n := by
  obtain ⟨πstar, hmin, heq, _⟩ := G.exists_potential_equilibrium_policy hμ hΦ
  let z := G.base.occupancy πstar μ
  have hz : G.base.IsOccupancy μ z := G.base.occupancy_feasible πstar hμ
  refine ⟨πstar, heq, ?_⟩
  intro n hn σ
  let x := mirrorDescent G μ η x₀ n
  let t : ℝ := (Real.sqrt n)⁻¹
  let K : ℝ := (L : ℝ) * Metric.diam {x | G.base.IsOccupancy μ x} ^ 2 / 2
  have hx : G.base.IsOccupancy μ x := mirrorDescent_feasible G μ η hx₀ n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hr1 : 1 ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa using hnR)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hr.le, inv_le_one_of_one_le₀ hr1⟩
  have htpos : 0 < t := inv_pos.mpr hr
  have hobj := mirrorDescent_objective_gap_le G μ hΦ hc hLip hη hηL hx₀ hz hn
  have hgap : VI.GapLE (fun u ↦ G.objectiveFunctional (population u))
      {u | G.base.IsOccupancy μ u} x
      ((occupancyMirrorRegularizer.divergence z x₀ / η + K) / Real.sqrt n) := by
    intro y hy
    have hseg := G.base.convex_setOf_isOccupancy μ hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    have hmodel := descentLemma_fderiv_convexCombination (G.base.convex_setOf_isOccupancy μ)
      hx hy (fun u hu ↦ G.hasFDerivAt_potentialObjective u (hΦ u hu)) hLip ht
    have hlow : G.potentialObjective Φ z ≤ G.potentialObjective Φ ((1 - t) • x + t • y) :=
      hmin hseg
    have hdist : ‖x - y‖ ≤ Metric.diam {u | G.base.IsOccupancy μ u} := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (G.base.isCompact_setOf_isOccupancy μ).isBounded hx hy
    have hcost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
      (show 0 ≤ (L : ℝ) / 2 * t ^ 2 by positivity)
    have halg (r : ℝ) (hr : r ≠ 0) (hnr : (n : ℝ) = r ^ 2) :
        (occupancyMirrorRegularizer.divergence z x₀ / (η * n) + K * (r⁻¹) ^ 2) / r⁻¹ =
          (occupancyMirrorRegularizer.divergence z x₀ / η + K) / r := by
      rw [hnr]
      field_simp
    calc
      _ ≤ (G.potentialObjective Φ x - G.potentialObjective Φ z + K * t ^ 2) / t := by
        apply (le_div_iff₀ htpos).2
        dsimp only [K, z] at *
        nlinarith only [hmodel, hlow, hcost]
      _ ≤ (occupancyMirrorRegularizer.divergence z x₀ / (η * n) + K * t ^ 2) / t := by
        exact div_le_div_of_nonneg_right (_root_.add_le_add hobj le_rfl) htpos.le
      _ = _ := halg (Real.sqrt n) hr.ne' (Real.sq_sqrt (by positivity)).symm
  apply G.historyReturn_le_add_of_gapLE hμ (σ := σ)
  rwa [mirrorDescentPolicy_occupancy G μ η hμ hx₀ n]

/-- An actual equilibrium policy is constructed from the original potential, and
the actual quartic mirror objective values converge to its value. This conclusion
asserts neither convergence nor uniqueness of the reconstructed policy iterates. -/
@[folklore, main_result,
  convergence (problem := potential) (algorithm := mirrorDescent)
    (mode := lastIterate)
    (rate := "Actual quartic mirror potential values converge to a constructed equilibrium value")]
theorem mirrorDescent_exists_equilibrium_objective_limit (G : FiniteMeanFieldGame S A) (μ : S → ℝ)
    (hμ : μ ∈ simplex S) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : ℝ≥0} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {η : ℝ} (hη : 0 < η) (hηL : η * L ≤ 1)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) :
    ∃ πstar : StationaryPolicy S A, G.IsEquilibrium μ (G.base.occupancy πstar μ) ∧
      Tendsto (fun n ↦ G.potentialObjective Φ (mirrorDescent G μ η x₀ n)) atTop
        (𝓝 (G.potentialObjective Φ (G.base.occupancy πstar μ))) := by
  obtain ⟨πstar, hmin, heq, _⟩ := G.exists_potential_equilibrium_policy hμ hΦ
  let z := G.base.occupancy πstar μ
  have hz : G.base.IsOccupancy μ z := G.base.occupancy_feasible πstar hμ
  refine ⟨πstar, heq, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦ occupancyMirrorRegularizer.divergence z x₀ / (η * n))
      atTop (𝓝 0) := by
    simpa only [div_div] using
      tendsto_const_div_atTop_nhds_zero_nat (occupancyMirrorRegularizer.divergence z x₀ / η)
  have hgap : Tendsto (fun n ↦ G.potentialObjective Φ (mirrorDescent G μ η x₀ n) -
      G.potentialObjective Φ z) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (mirrorDescent_feasible G μ η hx₀ n))) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mirrorDescent_objective_gap_le G μ hΦ hc hLip hη hηL hx₀ hz (by omega)
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (G.potentialObjective Φ z)

end OptimizationDynamics.FiniteMeanFieldGame
