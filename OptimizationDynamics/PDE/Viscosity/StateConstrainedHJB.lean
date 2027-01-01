/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.MultidimHomogenization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral

/-!
# State-Constrained Hamilton–Jacobi–Bellman Equations (Soner 1986)

This module formalizes **constrained viscosity solutions** of stationary discounted
Hamilton–Jacobi–Bellman equations `λ u(x) + H(x, Du(x)) = 0` on a closed domain
`Ω ⊆ ℝ^d` with **no boundary condition prescribed** ([bardi1997], Chapter IV, §5).

## Main results

* `IsConstrainedSubsol`, `IsConstrainedSupersol`, `IsConstrainedViscSol`: Soner (1986)
  constrained viscosity solutions (subsolution on `closure Ω` relative to `Ω`, supersolution
  on `interior Ω`).
* `constrained_subsol_stability_uniform`, `constrained_supersol_stability_uniform`,
  `constrained_stability_uniform`: stability under uniform convergence on compact subsets.
* `HasInwardCone`, `HasUniformInwardCone`, `hasInwardCone_of_convex`, `hasInwardCone_closedBall`,
  `hasUniformInwardCone_of_isCompact`: Soner's inward-pointing cone condition, proved
  unconditionally for every convex set with nonempty interior.
* `soner_comparison_bounded`, `soner_uniqueness_bounded`: Soner's shifted
  doubling-of-variables comparison and uniqueness principle on compact `Ω`
  satisfying `HasInwardCone Ω` (**zero boundary data prescribed**).
* `soner_comparison_closed`, `soner_uniqueness_closed`: extension to arbitrary **closed
  (possibly unbounded)** domains `Ω` with `HasUniformInwardCone Ω`, bounded continuous
  subsolution `u`, and bounded uniformly continuous supersolution `v` (`BUC(Ω)`).
* `soner_comparison_convex`, `soner_uniqueness_convex`: global single-shift specialization
  for compact convex `Ω` with nonempty interior.
* `ViableTraj`, `ctrlValue`, `state_constrained_dpp`: admissible viable trajectories,
  discounted value function, and unconditional dynamic programming principle (no `hconcat`!).
* `exists_const_control_viableTraj`, `ctrlValue_continuousOn_of_stlc`: Picard–Lindelöf
  short-time constant-control viability and continuity under small-time local reachability.
* `ctrlValue_isConstrainedViscSol`, `state_constrained_value_is_unique_sol`: verification
  that `ctrlValue` is the unique continuous constrained viscosity solution of the
  state-constrained HJB equation (no `hconst`, no `hW_cont`!).

## References

* [bardi1997], Chapter IV, §5 (Soner's theorem, state-constrained HJB equations).
* [crandallishii1992], Section 3 (doubling of variables).
* [evans2010], §10.2–10.3 (viscosity solutions and optimal control).
-/

@[expose] public section

set_option linter.style.longFile 3100

namespace OptimizationDynamics.PDE.Viscosity.StateConstrained

open Set Filter Topology MeasureTheory
open OptimizationDynamics.PDE.HamiltonJacobi

variable {d : ℕ}

/-! ## Section 1: Constrained Viscosity Solutions (Soner 1986) -/

/-- A function `u` is a **constrained viscosity subsolution** of `F(x, u, Du) = 0` on `Ω`
if whenever `φ` is differentiable at `x₀ ∈ closure Ω` with gradient `q` and `u - φ` attains
a local maximum at `x₀` **relative to `Ω`**, we have `F x₀ (u x₀) q ≤ 0`. -/
def IsConstrainedSubsol (Ω : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x₀ ∈ closure Ω, ∀ (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ),
    HasFDerivAt φ (dotCLM q) x₀ →
    (∀ᶠ x in 𝓝[Ω] x₀, u x - φ x ≤ u x₀ - φ x₀) →
    F x₀ (u x₀) q ≤ 0

/-- A function `u` is a **constrained viscosity supersolution** of `F(x, u, Du) = 0` on `Ω`
if whenever `φ` is differentiable at `x₀ ∈ interior Ω` with gradient `q` and `u - φ` attains
an interior local minimum at `x₀`, we have `0 ≤ F x₀ (u x₀) q`. -/
def IsConstrainedSupersol (Ω : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x₀ ∈ interior Ω, ∀ (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ),
    HasFDerivAt φ (dotCLM q) x₀ →
    IsLocalMin (fun x ↦ u x - φ x) x₀ →
    0 ≤ F x₀ (u x₀) q

/-- A **constrained viscosity solution** (Soner 1986) is a continuous function on `Ω` that is
a constrained subsolution on `closure Ω` and a constrained supersolution on `interior Ω`. -/
def IsConstrainedViscSol (Ω : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ContinuousOn u Ω ∧ IsConstrainedSubsol Ω F u ∧ IsConstrainedSupersol Ω F u

/-- Every classical supersolution on `interior Ω` is a constrained viscosity supersolution. -/
theorem isConstrainedSupersol_of_hasFDerivAt {Ω : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : ∀ x ∈ interior Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hsup : ∀ x ∈ interior Ω, 0 ≤ F x (u x) (g x)) :
    IsConstrainedSupersol Ω F u := by
  intro x₀ hx₀ φ q hφ hmin
  have hzero : dotCLM (g x₀) - dotCLM q = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero hmin ((hu x₀ hx₀).sub hφ)
  have hgq : g x₀ = q := by
    funext i
    have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
    rw [sub_apply, zero_apply, dotCLM_apply, dotCLM_apply] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    linarith
  rw [← hgq]; exact hsup x₀ hx₀

/-- Duality between constrained sub- and supersolutions on `interior Ω`:
if `v` is a constrained supersolution of `F` on `Ω`, then `-v` is a subsolution on
`interior Ω` of `G'(x, r, q) := -F(x, -r, -q)`. -/
theorem isConstrainedSubsol_interior_neg {Ω : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → ℝ}
    (hv : IsConstrainedSupersol Ω F v) :
    ∀ x₀ ∈ interior Ω, ∀ (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ),
      HasFDerivAt φ (dotCLM q) x₀ →
      IsLocalMax (fun x ↦ -v x - φ x) x₀ →
      -F x₀ (v x₀) (-q) ≤ 0 := by
  intro x₀ hx₀ φ q hφ hmax
  have hmin : IsLocalMin (fun x ↦ v x - (-φ x)) x₀ := by
    filter_upwards [hmax] with x hx
    change -v x - φ x ≤ -v x₀ - φ x₀ at hx
    change v x₀ - -φ x₀ ≤ v x - -φ x; linarith
  have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
    hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
  have h0 := hv x₀ hx₀ (fun x ↦ -φ x) (-q) hφ' hmin
  linarith

/-- Helper: `x ↦ φ x₀ + dotCLM q (x - x₀) + s * √(hjNormSq (x - x₀) + η²)` is continuous
and has Fréchet derivative `dotCLM (q + (s / √(hjNormSq (x - x₀) + η²)) • (x - x₀))`. -/
private theorem hasFDerivAt_quadBump (x₀ : Fin d → ℝ) (c₀ : ℝ) (q : Fin d → ℝ)
    {s η : ℝ} (hη : 0 < η) (x : Fin d → ℝ) :
    HasFDerivAt (fun z ↦ c₀ + dotCLM q (z - x₀) + s * Real.sqrt (hjNormSq (z - x₀) + η ^ 2))
      (dotCLM (q + (s / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀))) x := by
  have h1 : HasFDerivAt (fun z ↦ c₀ + dotCLM q (z - x₀)) (dotCLM q) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) c₀ x).add
      ((dotCLM q).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) x₀ x))))
      |>.congr_fderiv (by ext w; simp [dotCLM_apply])
  have h2 := (hasFDerivAt_sqrt_hjNormSq_add x₀ hη x).const_mul s
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul,
    dotCLM_apply, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem norm_grad_quadBump_le {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (x x₀ : Fin d → ℝ) :
    ‖(s / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀)‖ ≤ s := by
  have hdenom : 0 < Real.sqrt (hjNormSq (x - x₀) + η ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [hjNormSq_nonneg (x - x₀), sq_pos_of_pos hη])
  have h1 := norm_le_hjNorm ((s / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀))
  rw [hjNorm_smul, abs_of_pos (div_pos hs hdenom)] at h1
  have h3 : hjNorm (x - x₀) ≤ Real.sqrt (hjNormSq (x - x₀) + η ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  calc ‖(s / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀)‖
      ≤ s / Real.sqrt (hjNormSq (x - x₀) + η ^ 2) * hjNorm (x - x₀) := h1
    _ = s * (hjNorm (x - x₀) / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) := by ring
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left ((div_le_one hdenom).mpr h3) hs.le
    _ = s := mul_one _

/-- **Stability of Constrained Viscosity Subsolutions** under uniform convergence on compact
subsets of a closed domain `Ω` ([bardi1997], Chapter IV, §5; [crandallishii1992], Section 6).
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, stability of constrained subsolutions"
  (relation := adapted)]
theorem constrained_subsol_stability_uniform {Ω : Set (Fin d → ℝ)}
    {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hΩ_closed : IsClosed Ω)
    (hG_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2))
    (hu_cont : ContinuousOn u Ω) (huk_cont : ∀ k, ContinuousOn (uk k) Ω)
    (hsub : ∀ k, IsConstrainedSubsol Ω (Gk k) (uk k))
    (hu_unif : ∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hG_unif : ∀ K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Gk k p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2| < ε) :
    IsConstrainedSubsol Ω G u := by
  intro x₀ hx₀ φ q hφ hmax
  rw [hΩ_closed.closure_eq] at hx₀
  by_contra hpos; push Not at hpos
  let ε := G x₀ (u x₀) q / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hG_open : IsOpen {p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) | ε < G p.1 p.2.1 p.2.2} :=
    isOpen_lt continuous_const hG_cont
  obtain ⟨δ_G, hδG, hG_ball⟩ := (Metric.mem_nhds_iff (x := (x₀, u x₀, q))).mp
    (hG_open.mem_nhds (by change ε < G x₀ (u x₀) q; dsimp [ε]; linarith))
  have hu_ca : ContinuousWithinAt u Ω x₀ := hu_cont x₀ hx₀
  obtain ⟨r_u, hr_u, hu_close⟩ := Metric.mem_nhdsWithin_iff.mp
    (hu_ca.eventually (Metric.ball_mem_nhds (u x₀) (by positivity : 0 < δ_G / 4)))
  set s_lin := min (δ_G / 2) 1
  have hs_pos : 0 < s_lin := by positivity
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hmax
      (nhdsWithin_le_nhds (hφ.isLittleO.bound (by positivity : 0 < s_lin / 2))))
  let r₀ := min (min (r₁ / 2) (r_u / 2)) (δ_G / 2)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt_ru : r₀ < r_u :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hr₀_lt_dG : r₀ < δ_G := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let η := r₀ / 8
  have hη : 0 < η := by positivity
  let ψ : (Fin d → ℝ) → ℝ := fun x ↦
    φ x₀ + dotCLM q (x - x₀) + s_lin * Real.sqrt (hjNormSq (x - x₀) + η ^ 2)
  have hψ_cont : Continuous ψ :=
    (continuous_const.add ((dotCLM q).continuous.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_hjNormSq.comp (continuous_id.sub continuous_const)).add continuous_const)))
  have hψ_fd : ∀ x, HasFDerivAt ψ
      (dotCLM (q + (s_lin / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀))) x :=
    fun x ↦ hasFDerivAt_quadBump x₀ (φ x₀) q hη x
  let K₀ : Set (Fin d → ℝ) := Ω ∩ {z | hjNorm (z - x₀) ≤ r₀}
  have hK₀ : IsCompact K₀ := (isCompact_hjClosedBall x₀ r₀).inter_left hΩ_closed
  have hx₀K₀ : x₀ ∈ K₀ := ⟨hx₀, by
    change hjNorm (x₀ - x₀) ≤ r₀; rw [sub_self, hjNorm_zero]; exact hr₀.le⟩
  have hbdy : ∀ z ∈ K₀, hjNorm (z - x₀) = r₀ →
      u z - ψ z ≤ u x₀ - ψ x₀ - s_lin * r₀ / 4 := fun z hzK hz ↦ by
    have hzb : z ∈ Metric.ball x₀ r₁ ∩ Ω := ⟨by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((norm_le_hjNorm (z - x₀)).trans_eq hz).trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)), hzK.1⟩
    obtain ⟨h1, hzo⟩ := hball₁ hzb
    have h2 : φ z - φ x₀ - ∑ i, q i * (z i - x₀ i) ≤ s_lin / 2 * r₀ := by
      have h2' := ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hzo)).trans
        (mul_le_mul_of_nonneg_left (norm_le_hjNorm (z - x₀)) (by positivity))
      rw [hz] at h2'; simpa [dotCLM_apply] using h2'
    have h3 : r₀ ≤ Real.sqrt (hjNormSq (z - x₀) + η ^ 2) := by
      rw [← hz]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have h3' := mul_le_mul_of_nonneg_left h3 hs_pos.le
    have h4 : Real.sqrt (hjNormSq (x₀ - x₀) + η ^ 2) = η := by
      simp only [sub_self, hjNormSq_zero, zero_add, Real.sqrt_sq hη.le]
    have hη_eq : s_lin * η = s_lin * r₀ / 8 := by dsimp [η]; ring
    dsimp only [ψ]; rw [h4]
    simp only [sub_self, map_zero, add_zero]
    have h2' : φ z - φ x₀ - dotCLM q (z - x₀) ≤ s_lin / 2 * r₀ := by
      simpa [dotCLM_apply] using h2
    change u z - φ z ≤ u x₀ - φ x₀ at h1
    linarith only [h1, h2', h3', hη_eq, mul_pos hs_pos hr₀]
  let ε_u := min (s_lin * r₀ / 16) (δ_G / 2)
  have hεu : 0 < ε_u := by positivity
  let K_G : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)) := Metric.closedBall (x₀, u x₀, q) δ_G
  obtain ⟨k, hku, hkG⟩ :=
    ((hu_unif K₀ hK₀ inter_subset_left ε_u hεu).and
      (hG_unif K_G (isCompact_closedBall _ _) ε hε)).exists
  obtain ⟨xk, hxkK₀, hxk_max⟩ :=
    hK₀.exists_isMaxOn ⟨x₀, hx₀K₀⟩ ((huk_cont k).mono inter_subset_left |>.sub
      hψ_cont.continuousOn)
  have hxk_int : hjNorm (xk - x₀) < r₀ := by
    refine lt_of_le_of_ne hxkK₀.2 fun heq ↦ ?_
    have h1 := (abs_lt.mp (hku xk hxkK₀)).2
    have h2 := (abs_lt.mp (hku x₀ hx₀K₀)).1
    have h3 : uk k x₀ - ψ x₀ ≤ uk k xk - ψ xk := hxk_max hx₀K₀
    have h4 := hbdy xk hxkK₀ heq
    have hεu_le : ε_u ≤ s_lin * r₀ / 16 := min_le_left _ _
    have hpos : 0 < s_lin * r₀ := mul_pos hs_pos hr₀
    linarith only [h1, h2, h3, h4, hεu_le, hpos]
  have hloc : ∀ᶠ z in 𝓝[Ω] xk, uk k z - ψ z ≤ uk k xk - ψ xk := by
    filter_upwards [nhdsWithin_le_nhds (hjNorm_sub_lt_of_norm_lt hxk_int),
      self_mem_nhdsWithin] with z hz hzΩ
    exact hxk_max ⟨hzΩ, le_of_lt hz⟩
  set qk := q + (s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀)
  have hGk_le := hsub k xk (hΩ_closed.closure_eq.symm ▸ hxkK₀.1) ψ qk (hψ_fd xk) hloc
  have hqk_dist : ‖qk - q‖ ≤ s_lin := by
    have h2 : qk - q = (s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀) := by
      dsimp [qk]; abel
    rw [h2]; exact norm_grad_quadBump_le hs_pos hη xk x₀
  have hmem_KG : (xk, uk k xk, qk) ∈ Metric.ball (x₀, u x₀, q) δ_G := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [dist_eq_norm]
      exact ((norm_le_hjNorm (xk - x₀)).trans hxkK₀.2).trans_lt hr₀_lt_dG
    · rw [Real.dist_eq]
      have h1 : |uk k xk - u xk| < δ_G / 2 := (hku xk hxkK₀).trans_le (min_le_right _ _)
      have h2 : |u xk - u x₀| < δ_G / 4 := by
        have hmem_u : xk ∈ Metric.ball x₀ r_u ∩ Ω := ⟨by
          rw [Metric.mem_ball, dist_eq_norm]
          exact ((norm_le_hjNorm (xk - x₀)).trans hxkK₀.2).trans_lt hr₀_lt_ru, hxkK₀.1⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hu_close hmem_u
      linarith [abs_sub_le (uk k xk) (u xk) (u x₀)]
    · rw [dist_eq_norm]; exact hqk_dist.trans_lt (by linarith [min_le_left (δ_G / 2) 1])
  have hG_gt : ε < G xk (uk k xk) qk := hG_ball hmem_KG
  have hGk_diff := hkG (xk, uk k xk, qk) (Metric.ball_subset_closedBall hmem_KG)
  linarith [(abs_lt.mp hGk_diff).1]

/-- **Stability of Constrained Viscosity Supersolutions** under uniform convergence on compact
subsets of `interior Ω` (proved by duality from subsolution stability on closed balls inside
`interior Ω`). Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, stability of constrained supersolutions"
  (relation := adapted)]
theorem constrained_supersol_stability_uniform {Ω : Set (Fin d → ℝ)}
    {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hG_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2))
    (hu_cont : ContinuousOn u (interior Ω))
    (huk_cont : ∀ k, ContinuousOn (uk k) (interior Ω))
    (hsup : ∀ k, IsConstrainedSupersol Ω (Gk k) (uk k))
    (hu_unif : ∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ interior Ω →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hG_unif : ∀ K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Gk k p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2| < ε) :
    IsConstrainedSupersol Ω G u := by
  intro x₀ hx₀ φ q hφ hmin
  by_contra hneg; push Not at hneg
  let ε := -G x₀ (u x₀) q / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hG_open : IsOpen {p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) | G p.1 p.2.1 p.2.2 < -ε} :=
    isOpen_lt hG_cont continuous_const
  obtain ⟨δ_G, hδG, hG_ball⟩ := (Metric.mem_nhds_iff (x := (x₀, u x₀, q))).mp
    (hG_open.mem_nhds (by change G x₀ (u x₀) q < -ε; dsimp [ε]; linarith))
  obtain ⟨r_in, hr_in, hball_in⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨r_u, hr_u, hu_close⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu_cont x₀ hx₀).eventually (Metric.ball_mem_nhds (u x₀) (by positivity : 0 < δ_G / 4)))
  set s_lin := min (δ_G / 2) 1
  have hs_pos : 0 < s_lin := by positivity
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hmin (hφ.isLittleO.bound (by positivity : 0 < s_lin / 2)))
  let r₀ := min (min (r₁ / 2) (r_u / 2)) (min (δ_G / 2) (r_in / 2))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt_rin : r₀ < r_in :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hr₀_lt_ru : r₀ < r_u :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hr₀_lt_dG : r₀ < δ_G :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  let η := r₀ / 8
  have hη : 0 < η := by positivity
  let ψ : (Fin d → ℝ) → ℝ := fun x ↦
    φ x₀ + dotCLM q (x - x₀) - s_lin * Real.sqrt (hjNormSq (x - x₀) + η ^ 2)
  have hψ_cont : Continuous ψ :=
    (continuous_const.add ((dotCLM q).continuous.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_hjNormSq.comp (continuous_id.sub continuous_const)).add continuous_const)))
  have hψ_fd : ∀ x, HasFDerivAt ψ
      (dotCLM (q - (s_lin / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀))) x := fun x ↦ by
    have h := (hasFDerivAt_quadBump x₀ (φ x₀) q (s := -s_lin) hη x)
    have hψ_eq : ψ = fun z ↦ φ x₀ + dotCLM q (z - x₀) +
        (-s_lin) * Real.sqrt (hjNormSq (z - x₀) + η ^ 2) := funext fun z ↦ by
      dsimp only [ψ]; ring
    rw [hψ_eq]; refine h.congr_fderiv ?_
    ext w
    simp only [dotCLM_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let K₀ : Set (Fin d → ℝ) := {z | hjNorm (z - x₀) ≤ r₀}
  have hK₀ : IsCompact K₀ := isCompact_hjClosedBall x₀ r₀
  have hK₀_in : K₀ ⊆ interior Ω := fun z hz ↦ hball_in (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((norm_le_hjNorm (z - x₀)).trans hz).trans_lt hr₀_lt_rin)
  have hx₀K₀ : x₀ ∈ K₀ := by change hjNorm (x₀ - x₀) ≤ r₀; rw [sub_self, hjNorm_zero]; exact hr₀.le
  have hbdy : ∀ z, hjNorm (z - x₀) = r₀ →
      u x₀ - ψ x₀ + s_lin * r₀ / 4 ≤ u z - ψ z := fun z hz ↦ by
    have hzb : z ∈ Metric.ball x₀ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((norm_le_hjNorm (z - x₀)).trans_eq hz).trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
    obtain ⟨h1, hzo⟩ := hball₁ hzb
    have h2 : -(s_lin / 2 * r₀) ≤ φ z - φ x₀ - ∑ i, q i * (z i - x₀ i) := by
      have h2' := ((abs_le.mp (by simpa [Real.norm_eq_abs] using hzo)).1)
      have h3 := mul_le_mul_of_nonneg_left (norm_le_hjNorm (z - x₀))
        (by positivity : 0 ≤ s_lin / 2)
      rw [hz] at h3; simpa [dotCLM_apply] using (by linarith only [h2', h3])
    have h3 : r₀ ≤ Real.sqrt (hjNormSq (z - x₀) + η ^ 2) := by
      rw [← hz]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have h3' := mul_le_mul_of_nonneg_left h3 hs_pos.le
    have h4 : Real.sqrt (hjNormSq (x₀ - x₀) + η ^ 2) = η := by
      simp only [sub_self, hjNormSq_zero, zero_add, Real.sqrt_sq hη.le]
    have hη_eq : s_lin * η = s_lin * r₀ / 8 := by dsimp [η]; ring
    dsimp only [ψ]; rw [h4]
    simp only [sub_self, map_zero, add_zero]
    have h2' : -(s_lin / 2 * r₀) ≤ φ z - φ x₀ - dotCLM q (z - x₀) := by
      simpa [dotCLM_apply] using h2
    change u x₀ - φ x₀ ≤ u z - φ z at h1
    linarith only [h1, h2', h3', hη_eq, mul_pos hs_pos hr₀]
  let ε_u := min (s_lin * r₀ / 16) (δ_G / 2)
  have hεu : 0 < ε_u := by positivity
  let K_G : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)) := Metric.closedBall (x₀, u x₀, q) δ_G
  obtain ⟨k, hku, hkG⟩ :=
    ((hu_unif K₀ hK₀ hK₀_in ε_u hεu).and (hG_unif K_G (isCompact_closedBall _ _) ε hε)).exists
  obtain ⟨xk, hxkK₀, hxk_min⟩ :=
    hK₀.exists_isMinOn ⟨x₀, hx₀K₀⟩ ((huk_cont k).mono hK₀_in |>.sub hψ_cont.continuousOn)
  have hxk_int : hjNorm (xk - x₀) < r₀ := by
    refine lt_of_le_of_ne hxkK₀ fun heq ↦ ?_
    have h1 := (abs_lt.mp (hku xk hxkK₀)).1
    have h2 := (abs_lt.mp (hku x₀ hx₀K₀)).2
    have h3 : uk k xk - ψ xk ≤ uk k x₀ - ψ x₀ := hxk_min hx₀K₀
    have h4 := hbdy xk heq
    have hεu_le : ε_u ≤ s_lin * r₀ / 16 := min_le_left _ _
    have hpos : 0 < s_lin * r₀ := mul_pos hs_pos hr₀
    linarith only [h1, h2, h3, h4, hεu_le, hpos]
  have hloc : IsLocalMin (fun z ↦ uk k z - ψ z) xk :=
    Filter.eventually_of_mem (hjNorm_sub_lt_of_norm_lt hxk_int) fun z hz ↦
      hxk_min (show hjNorm (z - x₀) ≤ r₀ from le_of_lt (show hjNorm (z - x₀) < r₀ from hz))
  set qk := q - (s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀)
  have hGk_ge := hsup k xk (hK₀_in hxkK₀) ψ qk (hψ_fd xk) hloc
  have hqk_dist : ‖qk - q‖ ≤ s_lin := by
    have h2 : qk - q = -((s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀)) := by
      dsimp [qk]; abel
    rw [h2, norm_neg]; exact norm_grad_quadBump_le hs_pos hη xk x₀
  have hmem_KG : (xk, uk k xk, qk) ∈ Metric.ball (x₀, u x₀, q) δ_G := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [dist_eq_norm]
      exact ((norm_le_hjNorm (xk - x₀)).trans hxkK₀).trans_lt hr₀_lt_dG
    · rw [Real.dist_eq]
      have h1 : |uk k xk - u xk| < δ_G / 2 := (hku xk hxkK₀).trans_le (min_le_right _ _)
      have h2 : |u xk - u x₀| < δ_G / 4 := by
        have hmem_u : xk ∈ Metric.ball x₀ r_u ∩ interior Ω := ⟨by
          rw [Metric.mem_ball, dist_eq_norm]
          exact ((norm_le_hjNorm (xk - x₀)).trans hxkK₀).trans_lt hr₀_lt_ru, hK₀_in hxkK₀⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hu_close hmem_u
      linarith [abs_sub_le (uk k xk) (u xk) (u x₀)]
    · rw [dist_eq_norm]; exact hqk_dist.trans_lt (by linarith [min_le_left (δ_G / 2) 1])
  have hG_lt : G xk (uk k xk) qk < -ε := hG_ball hmem_KG
  have hGk_diff := hkG (xk, uk k xk, qk) (Metric.ball_subset_closedBall hmem_KG)
  linarith [(abs_lt.mp hGk_diff).2]

/-- **Stability of Constrained Viscosity Solutions** under uniform convergence on compact
subsets of a closed domain `Ω`.
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, stability of constrained solutions"
  (relation := adapted)]
theorem constrained_stability_uniform {Ω : Set (Fin d → ℝ)}
    {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hΩ_closed : IsClosed Ω)
    (hG_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2))
    (hu_cont : ContinuousOn u Ω) (huk_cont : ∀ k, ContinuousOn (uk k) Ω)
    (hsol : ∀ k, IsConstrainedViscSol Ω (Gk k) (uk k))
    (hu_unif : ∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hG_unif : ∀ K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Gk k p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2| < ε) :
    IsConstrainedViscSol Ω G u :=
  ⟨hu_cont,
    constrained_subsol_stability_uniform hΩ_closed hG_cont hu_cont huk_cont
      (fun k ↦ (hsol k).2.1) hu_unif hG_unif,
    constrained_supersol_stability_uniform hG_cont (hu_cont.mono interior_subset)
      (fun k ↦ (huk_cont k).mono interior_subset) (fun k ↦ (hsol k).2.2)
      (fun K hK hKi ↦ hu_unif K hK (hKi.trans interior_subset)) hG_unif⟩

/-! ## Section 2: Soner's Inward-Pointing Cone Condition & Shifted Doubling Comparison -/

/-- **Soner's Inward-Pointing Cone Condition** ([bardi1997], Chapter IV, Definition 5.1):
at every boundary point `x₀ ∈ frontier Ω`, there exists a vector `η : Fin d → ℝ` and
radii `r, c > 0` such that for every `x ∈ Ω` with `hjNorm (x - x₀) < r`, every
`t ∈ (0, c]`, and every perturbation `w` with `hjNorm w < t * c`, the shifted point
`x + t • η + w` lies strictly inside `interior Ω`. -/
def HasInwardCone (Ω : Set (Fin d → ℝ)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ (η : Fin d → ℝ) (r c : ℝ), 0 < r ∧ 0 < c ∧
    ∀ x ∈ Ω, hjNorm (x - x₀) < r → ∀ t ∈ Ioc (0 : ℝ) c,
      ∀ w : Fin d → ℝ, hjNorm w < t * c → x + t • η + w ∈ interior Ω

/-- Every convex set `Ω ⊆ ℝ^d` with nonempty interior automatically satisfies
**Soner's inward-pointing cone condition** (`HasInwardCone Ω`).
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, inward cone for convex domains"
  (relation := adapted)]
theorem hasInwardCone_of_convex {Ω : Set (Fin d → ℝ)}
    (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) :
    HasInwardCone Ω := by
  obtain ⟨z₀, hz₀⟩ := hint
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hsub_Ω : ∀ v : Fin d → ℝ, hjNorm (v - z₀) < ρ₀ → v ∈ Ω := fun v hv ↦
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm]; exact (norm_le_hjNorm _).trans_lt hv))
  intro x₀ _
  refine ⟨z₀ - x₀, ρ₀ / 3, min 1 (ρ₀ / 3), by positivity, by positivity, ?_⟩
  intro x hxΩ hxr t ht w hw
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have ht_leρ : t ≤ ρ₀ / 3 := ht.2.trans (min_le_right _ _)
  have htw : hjNorm w < t * (ρ₀ / 3) := hw.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ht_pos.le)
  have hopen_mem : {v : Fin d → ℝ | hjNorm (v - (x + t • (z₀ - x₀) + w)) < t * (ρ₀ / 3)} ⊆ Ω := by
    intro v hv
    let u : Fin d → ℝ := v - (x + t • (z₀ - x₀) + w)
    let p : Fin d → ℝ := z₀ + (x - x₀) + t⁻¹ • (w + u)
    have hp_dist : hjNorm (p - z₀) < ρ₀ := by
      have hp_eq : p - z₀ = (x - x₀) + t⁻¹ • (w + u) := by dsimp [p]; abel
      rw [hp_eq]
      have h1 := hjNorm_add_le (x - x₀) (t⁻¹ • (w + u))
      have h2 : hjNorm (t⁻¹ • (w + u)) = t⁻¹ * hjNorm (w + u) := by
        rw [hjNorm_smul, abs_of_pos (inv_pos.mpr ht_pos)]
      have h3 := hjNorm_add_le w u
      have hu_lt : hjNorm u < t * (ρ₀ / 3) := hv
      have hsum : hjNorm (w + u) < t * (2 * ρ₀ / 3) := by linarith only [h3, htw, hu_lt]
      have hinv : t⁻¹ * hjNorm (w + u) < 2 * ρ₀ / 3 := by
        have := mul_lt_mul_of_pos_left hsum (inv_pos.mpr ht_pos)
        have hcan : t⁻¹ * (t * (2 * ρ₀ / 3)) = 2 * ρ₀ / 3 := by field_simp [ht_pos.ne']
        rwa [hcan] at this
      linarith only [h1, h2, hxr, hinv]
    have hpΩ : p ∈ Ω := hsub_Ω p hp_dist
    have hv_eq : v = (1 - t) • x + t • p := by
      dsimp only [p, u]
      rw [smul_add, smul_add, smul_inv_smul₀ ht_pos.ne']
      funext i; dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv_eq]
    exact hconv hxΩ hpΩ (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  exact mem_interior.mpr ⟨{v | hjNorm (v - (x + t • (z₀ - x₀) + w)) < t * (ρ₀ / 3)},
    hopen_mem, isOpen_lt (continuous_hjNorm.comp (continuous_id.sub continuous_const))
      continuous_const, by
        change hjNorm (x + t • (z₀ - x₀) + w - (x + t • (z₀ - x₀) + w)) < t * (ρ₀ / 3)
        rw [sub_self, hjNorm_zero]; positivity⟩

/-- Every closed Euclidean ball `Metric.closedBall z₀ R` (`R > 0`) satisfies `HasInwardCone`. -/
theorem hasInwardCone_closedBall (z₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    HasInwardCone (Metric.closedBall z₀ R) :=
  hasInwardCone_of_convex (convex_closedBall z₀ R)
    ⟨z₀, interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hR)⟩

/-- **Soner's (1986) Shifted Doubling-of-Variables Comparison Principle**
([bardi1997], Chapter IV, Theorem 5.8):
on any **compact** domain `Ω ⊆ ℝ^d` satisfying `HasInwardCone Ω`, for `λ > 0` and any
continuous Hamiltonian `H` satisfying
`|H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y)` and
`|H x p - H x q| ≤ L_p * hjNorm (p - q)`:
if `u` is a continuous constrained subsolution on `closure Ω` and `v` is a continuous
constrained supersolution on `interior Ω` of `λ w + H(x, Dw) = 0`, then
**`∀ x ∈ Ω, u x ≤ v x`** — with **NO boundary condition prescribed**!
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.8, Soner comparison principle"
  (relation := adapted)]
theorem soner_comparison_bounded {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hcone : HasInwardCone Ω)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : ContinuousOn u Ω) (hv_cont : ContinuousOn v Ω)
    (hsub : IsConstrainedSubsol Ω (fun x r q ↦ lam * r + H x q) u)
    (hsup : IsConstrainedSupersol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x ≤ v x := by
  obtain ⟨x₀, hx₀Ω, hx₀_max⟩ := hΩ_comp.exists_isMaxOn hΩ_ne (hu_cont.sub hv_cont)
  set M := u x₀ - v x₀
  suffices hM : M ≤ 0 by
    intro x hx; have h := hx₀_max hx; change u x - v x ≤ u x₀ - v x₀ at h; linarith
  -- Unified inward-cone data at `x₀` (trivial with `η = 0` when `x₀ ∈ interior Ω`).
  have hdata : ∃ (η : Fin d → ℝ) (r c : ℝ), 0 < r ∧ 0 < c ∧
      ∀ x ∈ Ω, hjNorm (x - x₀) < r → ∀ t ∈ Ioc (0 : ℝ) c,
        ∀ w : Fin d → ℝ, hjNorm w < t * c → x + t • η + w ∈ interior Ω := by
    by_cases hxi : x₀ ∈ interior Ω
    · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hxi
      refine ⟨0, ρ / 3, min 1 (ρ / 3), by positivity, by positivity, ?_⟩
      intro x _ hxr t ht w hw
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, smul_zero, add_zero]
      have h1 : hjNorm (x + w - x₀) ≤ hjNorm (x - x₀) + hjNorm w := by
        rw [show x + w - x₀ = (x - x₀) + w by abel]; exact hjNorm_add_le _ _
      have hw1 : hjNorm w < ρ / 3 := by
        have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
        have hmul : t * min 1 (ρ / 3) ≤ 1 * (ρ / 3) :=
          mul_le_mul ht1 (min_le_right _ _) (by positivity) zero_le_one
        linarith only [hw, hmul]
      exact ((norm_le_hjNorm _).trans h1).trans_lt (by linarith only [hxr, hw1, hρ])
    · have hxf : x₀ ∈ frontier Ω := ⟨subset_closure hx₀Ω, hxi⟩
      exact hcone x₀ hxf
  obtain ⟨η, r, c, hr, hc, hshift_in⟩ := hdata
  -- Uniform continuity of `v` on compact `Ω` and boundedness of `u, v`.
  have hv_uc : UniformContinuousOn v Ω := hΩ_comp.uniformContinuousOn_of_continuous hv_cont
  obtain ⟨B_raw, hBraw⟩ := hΩ_comp.exists_bound_of_continuousOn hv_cont
  let B_v := max B_raw 0
  have hBv_nn : 0 ≤ B_v := le_max_right _ _
  have hBv : ∀ x ∈ Ω, |v x| ≤ B_v := fun x hx ↦
    (Real.norm_eq_abs (v x) ▸ hBraw x hx).trans (le_max_left _ _)
  -- For any `δ > 0`, show `lam * M ≤ δ` by taking small `ε > 0` in the shifted doubling!
  refine nonpos_of_mul_nonpos_right ?_ hlam
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  -- Pick `γ_v > 0` so that `∀ a, b ∈ Ω, ‖a - b‖ < γ_v → |v a - v b| < τ_v` where `τ_v` is tiny!
  let s₀ := min (min (c / 2) 1) (min (δ / (4 * (L_x + 1) * (hjNorm η + 2)))
    (δ / (4 * (L_x + 1))))
  have hs₀ : 0 < s₀ := by have := hjNorm_nonneg η; positivity
  let τ_v := min (s₀ ^ 2 / 4) (δ / (4 * (lam + 1)))
  have hτ_v : 0 < τ_v := by positivity
  obtain ⟨γ_v, hγv, hv_mod⟩ := Metric.uniformContinuousOn_iff.mp hv_uc τ_v hτ_v
  -- Pick `σ_peak > 0` small enough for the peak error terms `2 * L_p * σ + L_x * σ < δ / 4`.
  let σ := min (min (r / 2) (γ_v / 4)) (δ / (8 * (L_x + L_p + 1)))
  have hσ : 0 < σ := by positivity
  let τ_p := σ ^ 2 / 4
  have hτ_p : 0 < τ_p := by positivity
  obtain ⟨γ_p, hγp, hv_mod_p⟩ := Metric.uniformContinuousOn_iff.mp hv_uc τ_p hτ_p
  let γ := min γ_v γ_p
  have hγ : 0 < γ := by positivity
  let τ₀ := min τ_v τ_p
  have hτ₀ : 0 < τ₀ := by positivity
  -- Choose `ε > 0` small enough so `ε ≤ c`, `ε * hjNorm η < γ / 2`, and `2 * √(B_v) * ε < γ / 2`.
  let ε := min (min c (γ / (4 * (hjNorm η + 1))))
    (min (γ / (4 * (Real.sqrt (8 * B_v) + 1))) (δ / (8 * (L_x + 1) * (hjNorm η + 1))))
  have hε : 0 < ε := by have := hjNorm_nonneg η; positivity
  have hε_le_c : ε ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    u p.1 - v p.2 - (1 / (2 * ε ^ 2)) * hjNormSq (p.1 - p.2 + ε • η) - hjNormSq (p.1 - x₀)
  have hΦ_cont : ContinuousOn Φ (Ω ×ˢ Ω) :=
    (((hu_cont.comp continuous_fst.continuousOn (fun _ h ↦ h.1)).sub
      (hv_cont.comp continuous_snd.continuousOn (fun _ h ↦ h.2))).sub
      (continuous_const.mul (continuous_hjNormSq.comp
        ((continuous_fst.sub continuous_snd).add continuous_const))).continuousOn).sub
      (continuous_hjNormSq.comp (continuous_fst.sub continuous_const)).continuousOn
  have hx₀_shift_in : x₀ + ε • η ∈ interior Ω := by
    have h0 := hshift_in x₀ hx₀Ω (by simp only [sub_self, hjNorm_zero]; exact hr)
      ε ⟨hε, hε_le_c⟩ 0 (by rw [hjNorm_zero]; positivity)
    simpa only [add_zero] using h0
  have hx₀_shift_Ω : x₀ + ε • η ∈ Ω := interior_subset hx₀_shift_in
  obtain ⟨⟨xε, yε⟩, ⟨hxεΩ, hyεΩ⟩, hmax_Φ⟩ :=
    (hΩ_comp.prod hΩ_comp).exists_isMaxOn ⟨(x₀, x₀ + ε • η), ⟨hx₀Ω, hx₀_shift_Ω⟩⟩ hΦ_cont
  set wε := xε - yε + ε • η
  -- Step 1: Compare `(xε, yε)` against `(x₀, x₀ + ε • η)`!
  have hcomp_clean : (1 / (2 * ε ^ 2)) * hjNormSq wε + hjNormSq (xε - x₀) ≤
      v (x₀ + ε • η) - v x₀ + (v xε - v yε) := by
    have h1 : Φ (x₀, x₀ + ε • η) ≤ Φ (xε, yε) := hmax_Φ ⟨hx₀Ω, hx₀_shift_Ω⟩
    dsimp only [Φ] at h1
    have hz1 : x₀ - (x₀ + ε • η) + ε • η = 0 := by abel
    rw [hz1, sub_self, hjNormSq_zero, mul_zero, sub_zero, sub_zero] at h1
    have h2 : u xε - v xε ≤ u x₀ - v x₀ := hx₀_max hxεΩ
    change u x₀ - v (x₀ + ε • η) ≤
      u xε - v yε - (1 / (2 * ε ^ 2)) * hjNormSq wε - hjNormSq (xε - x₀) at h1
    linarith only [h1, h2]
  -- Bound `hjNorm wε` using boundedness of `v` from `hcomp_clean`.
  have hw_init : hjNorm wε ≤ Real.sqrt (8 * B_v) * ε := by
    have hvb1 : v (x₀ + ε • η) - v x₀ ≤ 2 * B_v := by
      linarith only [(abs_le.mp (hBv _ hx₀_shift_Ω)).2, (abs_le.mp (hBv _ hx₀Ω)).1]
    have hvb2 : v xε - v yε ≤ 2 * B_v := by
      linarith only [(abs_le.mp (hBv _ hxεΩ)).2, (abs_le.mp (hBv _ hyεΩ)).1]
    have hsq : hjNormSq wε ≤ 8 * B_v * ε ^ 2 := by
      have hxnn : 0 ≤ hjNormSq (xε - x₀) := hjNormSq_nonneg _
      have hhalf : (1 / (2 * ε ^ 2)) * hjNormSq wε ≤ 4 * B_v :=
        by linarith only [hcomp_clean, hvb1, hvb2, hxnn]
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ε ^ 2)
      have hcan : 2 * ε ^ 2 * ((1 / (2 * ε ^ 2)) * hjNormSq wε) = hjNormSq wε := by
        field_simp [hε.ne']
      linarith only [hmul, hcan]
    have hsq2 : hjNorm wε ^ 2 ≤ (Real.sqrt (8 * B_v) * ε) ^ 2 := by
      rw [hjNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    have hrt := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (hjNorm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  -- Step 2: Uniform continuity gives `hjNormSq wε / (2 * ε²) + hjNormSq (xε - x₀) < 2 * τ₀`!
  have hxy_diff : ‖xε - yε‖ ≤ hjNorm wε + ε * hjNorm η := by
    have heq : xε - yε = wε - ε • η := by dsimp [wε]; abel
    rw [heq]
    have h1 := norm_le_hjNorm (wε - ε • η)
    have h2 := hjNorm_sub_le_add wε (ε • η)
    rw [hjNorm_smul, abs_of_pos hε] at h2
    linarith only [h1, h2]
  have hxy_lt_γ : dist xε yε < γ := by
    rw [dist_eq_norm]
    have hε1 : ε * hjNorm η < γ / 4 := by
      have hle : ε ≤ γ / (4 * (hjNorm η + 1)) := (min_le_left _ _).trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by have := hjNorm_nonneg η; positivity :
        0 < 4 * (hjNorm η + 1))).mp hle
      nlinarith only [hmul, hjNorm_nonneg η, hε, hγ]
    have hε2 : Real.sqrt (8 * B_v) * ε < γ / 4 := by
      have hle : ε ≤ γ / (4 * (Real.sqrt (8 * B_v) + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (Real.sqrt (8 * B_v) + 1))).mp hle
      nlinarith only [hmul, Real.sqrt_nonneg (8 * B_v), hε, hγ]
    linarith only [hxy_diff, hw_init, hε1, hε2, hγ]
  have hx0_lt_γ : dist (x₀ + ε • η) x₀ < γ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have h1 := (norm_le_hjNorm (ε • η)).trans_eq (by rw [hjNorm_smul, abs_of_pos hε])
    have hle : ε ≤ γ / (4 * (hjNorm η + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by have := hjNorm_nonneg η; positivity :
      0 < 4 * (hjNorm η + 1))).mp hle
    nlinarith only [h1, hmul, hjNorm_nonneg η, hε, hγ]
  have hsmall_both : (1 / (2 * ε ^ 2)) * hjNormSq wε + hjNormSq (xε - x₀) < 2 * τ₀ := by
    have hv1 : |v (x₀ + ε • η) - v x₀| < τ₀ := by
      have h1 : |v (x₀ + ε • η) - v x₀| < τ_v := by
        simpa only [Real.dist_eq] using
          hv_mod (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_left _ _))
      have h2 : |v (x₀ + ε • η) - v x₀| < τ_p := by
        simpa only [Real.dist_eq] using
          hv_mod_p (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_right _ _))
      exact lt_min h1 h2
    have hv2 : |v xε - v yε| < τ₀ := by
      have h1 : |v xε - v yε| < τ_v := by
        simpa only [Real.dist_eq] using
          hv_mod xε hxεΩ yε hyεΩ (hxy_lt_γ.trans_le (min_le_left _ _))
      have h2 : |v xε - v yε| < τ_p := by
        simpa only [Real.dist_eq] using
          hv_mod_p xε hxεΩ yε hyεΩ (hxy_lt_γ.trans_le (min_le_right _ _))
      exact lt_min h1 h2
    linarith only [hcomp_clean, (abs_lt.mp hv1).2, (abs_lt.mp hv2).2]
  have hw_div_ε : hjNorm wε / ε < s₀ := by
    have h1 : (1 / (2 * ε ^ 2)) * hjNormSq wε < 2 * τ_v := by
      have hτle : τ₀ ≤ τ_v := min_le_left _ _
      linarith only [hsmall_both, hjNormSq_nonneg (xε - x₀), hτle]
    have h2 : hjNormSq wε < 4 * τ_v * ε ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * ε ^ 2)
      have hcan : 2 * ε ^ 2 * ((1 / (2 * ε ^ 2)) * hjNormSq wε) = hjNormSq wε := by
        field_simp [hε.ne']
      linarith only [hmul, hcan]
    have h3 : (hjNorm wε / ε) ^ 2 < s₀ ^ 2 := by
      rw [div_pow, hjNorm_sq, div_lt_iff₀ (by positivity : 0 < ε ^ 2)]
      have hτv_le : τ_v ≤ s₀ ^ 2 / 4 := min_le_left _ _
      nlinarith only [h2, hτv_le, sq_pos_of_pos hε]
    nlinarith [sq_nonneg (hjNorm wε / ε - s₀), div_nonneg (hjNorm_nonneg wε) hε.le, hs₀]
  have hxε_dist : hjNorm (xε - x₀) < σ := by
    have h1 : hjNormSq (xε - x₀) < 2 * τ_p := by
      have hτle : τ₀ ≤ τ_p := min_le_right _ _
      have hnn : 0 ≤ (1 / (2 * ε ^ 2)) * hjNormSq wε :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      linarith only [hsmall_both, hnn, hτle]
    have h2 : hjNorm (xε - x₀) ^ 2 < σ ^ 2 := by
      rw [hjNorm_sq]; dsimp only [τ_p] at h1; linarith only [h1, sq_pos_of_pos hσ]
    nlinarith [hjNorm_nonneg (xε - x₀), hσ]
  -- Step 3: `HasInwardCone` guarantees `yε ∈ interior Ω`!
  have hyε_int : yε ∈ interior Ω := by
    have hx_lt_r : hjNorm (xε - x₀) < r :=
      hxε_dist.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
    have hw_lt_c : hjNorm (-wε) < ε * c := by
      rw [hjNorm_neg]
      have hs_c : s₀ ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h1 : hjNorm wε < s₀ * ε := (div_lt_iff₀ hε).mp hw_div_ε
      nlinarith only [h1, hs_c, hε, hc]
    have hyeq : xε + ε • η + (-wε) = yε := by dsimp [wε]; abel
    rw [← hyeq]
    exact hshift_in xε hxεΩ hx_lt_r ε ⟨hε, hε_le_c⟩ (-wε) hw_lt_c
  -- Step 4: Apply constrained subsolution at `xε ∈ Ω` and supersolution at `yε ∈ interior Ω`!
  set pε := (1 / ε ^ 2) • wε
  set px := pε + (2 : ℝ) • (xε - x₀)
  have hφ_x : HasFDerivAt
      (fun x ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - yε + ε • η) + hjNormSq (x - x₀))
      (dotCLM px) xε := by
    have hshift : HasFDerivAt (fun x ↦ hjNormSq (x - (yε - ε • η)))
        (dotCLM ((2 : ℝ) • (xε - (yε - ε • η)))) xε := hasFDerivAt_hjNormSq_sub _ xε
    have heq : (fun x : Fin d → ℝ ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - yε + ε • η) +
          hjNormSq (x - x₀)) =
        fun x ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - (yε - ε • η)) +
          hjNormSq (x - x₀) := funext fun x ↦ by
      have : x - yε + ε • η = x - (yε - ε • η) := by abel
      rw [this]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (v yε) xε).add
      (hshift.const_mul (1 / (2 * ε ^ 2)))).add (hasFDerivAt_hjNormSq_sub x₀ xε)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, px, pε, wε,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      have hε_ne : ε ≠ 0 := hε.ne'; field_simp [hε_ne]; ring
  have hφ_y : HasFDerivAt
      (fun y ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (xε - y + ε • η) - hjNormSq (xε - x₀))
      (dotCLM pε) yε := by
    have heq : (fun y : Fin d → ℝ ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (xε - y + ε • η) -
          hjNormSq (xε - x₀)) =
        fun y ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (y - (xε + ε • η)) -
          hjNormSq (xε - x₀) := funext fun y ↦ by
      rw [show xε - y + ε • η = (xε + ε • η) - y by abel, hjNormSq_sub_comm]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (u xε) yε).sub
      ((hasFDerivAt_hjNormSq_sub (xε + ε • η) yε).const_mul (1 / (2 * ε ^ 2)))).sub
      (hasFDerivAt_const (𝕜 := ℝ) (hjNormSq (xε - x₀)) yε)).congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, pε, wε,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    simp only [zero_apply, zero_sub, sub_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp [hε_ne]; ring
  have hsub_at := hsub xε (subset_closure hxεΩ) _ px hφ_x (by
    filter_upwards [self_mem_nhdsWithin] with x hxΩ
    have h1 : Φ (x, yε) ≤ Φ (xε, yε) := hmax_Φ ⟨hxΩ, hyεΩ⟩
    dsimp only [Φ] at h1; linarith only [h1])
  have hsup_at := hsup yε hyε_int _ pε hφ_y (by
    obtain ⟨ρy, hρy, hby⟩ := Metric.isOpen_iff.mp isOpen_interior yε hyε_int
    filter_upwards [Metric.ball_mem_nhds yε hρy] with y hy
    have h1 : Φ (xε, y) ≤ Φ (xε, yε) := hmax_Φ ⟨hxεΩ, interior_subset (hby hy)⟩
    dsimp only [Φ] at h1; linarith only [h1])
  -- Step 5: Combine inequalities and bound every error term by `δ / 4`!
  dsimp only at hsub_at hsup_at
  have hM_le : lam * M ≤ lam * (u xε - v yε) + lam * (v (x₀ + ε • η) - v x₀) := by
    have h2 : Φ (x₀, x₀ + ε • η) ≤ Φ (xε, yε) := hmax_Φ ⟨hx₀Ω, hx₀_shift_Ω⟩
    dsimp only [Φ] at h2
    have hz1 : x₀ - (x₀ + ε • η) + ε • η = 0 := by abel
    rw [hz1, sub_self, hjNormSq_zero, mul_zero, sub_zero, sub_zero] at h2
    have h3 : 0 ≤ (1 / (2 * ε ^ 2)) * hjNormSq wε :=
      mul_nonneg (by positivity) (hjNormSq_nonneg _)
    have h4 : 0 ≤ hjNormSq (xε - x₀) := hjNormSq_nonneg _
    have h5 : M ≤ u xε - v yε + (v (x₀ + ε • η) - v x₀) := by
      change u x₀ - v (x₀ + ε • η) ≤ u xε - v yε - (1 / (2 * ε ^ 2)) * hjNormSq wε -
        hjNormSq (xε - x₀) at h2
      change u x₀ - v x₀ ≤ _
      linarith only [h2, h3, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 hlam.le
    linarith only [h6]
  have hdiff : lam * (u xε - v yε) ≤ H yε pε - H xε px := by linarith only [hsub_at, hsup_at]
  have hH_err : H yε pε - H xε px ≤
      L_x * (1 + hjNorm pε) * hjNorm (yε - xε) + 2 * L_p * hjNorm (xε - x₀) := by
    have h1 := (le_abs_self _).trans (hH_x yε hyεΩ xε hxεΩ pε)
    have h2 := (le_abs_self _).trans (hH_p xε hxεΩ pε px)
    have hpx_d : hjNorm (pε - px) = 2 * hjNorm (xε - x₀) := by
      rw [show pε - px = -((2 : ℝ) • (xε - x₀)) by dsimp [px]; abel,
        hjNorm_neg, hjNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hpx_d] at h2
    linarith only [h1, h2]
  have hprod_err : L_x * (1 + hjNorm pε) * hjNorm (yε - xε) ≤
      L_x * (ε * (hjNorm η + s₀) + s₀ * (hjNorm η + s₀)) := by
    have hp_eq : hjNorm pε = (hjNorm wε / ε) / ε := by
      dsimp only [pε]; rw [hjNorm_smul, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)]
      field_simp [hε.ne']
    have hyx_le : hjNorm (yε - xε) ≤ ε * (hjNorm η + s₀) := by
      have heq : yε - xε = ε • η - wε := by dsimp [wε]; abel
      rw [heq]
      have h1 := hjNorm_sub_le_add (ε • η) wε
      rw [hjNorm_smul, abs_of_pos hε] at h1
      have h2 : hjNorm wε ≤ s₀ * ε := ((div_lt_iff₀ hε).mp hw_div_ε).le
      linarith only [h1, h2]
    have hmul1 : hjNorm pε * hjNorm (yε - xε) ≤ s₀ * (hjNorm η + s₀) := by
      rw [hp_eq]
      calc (hjNorm wε / ε) / ε * hjNorm (yε - xε)
          ≤ (s₀ / ε) * (ε * (hjNorm η + s₀)) :=
            mul_le_mul (div_le_div_of_nonneg_right hw_div_ε.le hε.le) hyx_le
              (hjNorm_nonneg _) (by positivity)
        _ = s₀ * (hjNorm η + s₀) := by field_simp [hε.ne']
    have hsum : (1 + hjNorm pε) * hjNorm (yε - xε) ≤
        ε * (hjNorm η + s₀) + s₀ * (hjNorm η + s₀) := by
      rw [add_mul, one_mul]; exact add_le_add hyx_le hmul1
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hLx
  have hs₀_le1 : s₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have he1 : L_x * (ε * (hjNorm η + s₀)) ≤ δ / 4 := by
    have hle : ε ≤ δ / (8 * (L_x + 1) * (hjNorm η + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by have := hjNorm_nonneg η; positivity :
      0 < 8 * (L_x + 1) * (hjNorm η + 1))).mp hle
    have h1 : ε * (hjNorm η + s₀) ≤ ε * (hjNorm η + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs₀_le1]) hε.le
    have h2 : L_x * (ε * (hjNorm η + 1)) ≤ (L_x + 1) * (ε * (hjNorm η + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by have := hjNorm_nonneg η; positivity)
    linarith only [hmul, mul_le_mul_of_nonneg_left h1 hLx, h2, hδ]
  have he2 : L_x * (s₀ * (hjNorm η + s₀)) ≤ δ / 4 := by
    have hle : s₀ ≤ δ / (4 * (L_x + 1) * (hjNorm η + 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul := (le_div_iff₀ (by have := hjNorm_nonneg η; positivity :
      0 < 4 * (L_x + 1) * (hjNorm η + 2))).mp hle
    have h1 : s₀ * (hjNorm η + s₀) ≤ s₀ * (hjNorm η + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs₀_le1]) hs₀.le
    have h2 : L_x * (s₀ * (hjNorm η + 2)) ≤ (L_x + 1) * (s₀ * (hjNorm η + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by have := hjNorm_nonneg η; positivity)
    linarith only [hmul, mul_le_mul_of_nonneg_left h1 hLx, h2]
  have he3 : 2 * L_p * hjNorm (xε - x₀) ≤ δ / 4 := by
    have hle : σ ≤ δ / (8 * (L_x + L_p + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 8 * (L_x + L_p + 1))).mp hle
    have h1 : L_p * hjNorm (xε - x₀) ≤ L_p * σ :=
      mul_le_mul_of_nonneg_left hxε_dist.le hLp
    have h2 : L_p * σ ≤ (L_x + L_p + 1) * σ :=
      mul_le_mul_of_nonneg_right (by linarith) hσ.le
    linarith only [h1, h2, hmul]
  have he4 : lam * (v (x₀ + ε • η) - v x₀) ≤ δ / 4 := by
    have hvv : v (x₀ + ε • η) - v x₀ < τ₀ := by
      have h1 : |v (x₀ + ε • η) - v x₀| < τ_v := by
        simpa only [Real.dist_eq] using
          hv_mod (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_left _ _))
      have h2 : |v (x₀ + ε • η) - v x₀| < τ_p := by
        simpa only [Real.dist_eq] using
          hv_mod_p (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_right _ _))
      exact (abs_lt.mp (lt_min h1 h2)).2
    have hτ_le : τ₀ ≤ δ / (4 * (lam + 1)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (lam + 1))).mp hτ_le
    have h1 := mul_le_mul_of_nonneg_left hvv.le hlam.le
    have h2 : lam * τ₀ ≤ (lam + 1) * τ₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ₀.le
    linarith only [h1, h2, hmul]
  have hprod_err' := hprod_err.trans_eq (by ring :
    L_x * (ε * (hjNorm η + s₀) + s₀ * (hjNorm η + s₀)) =
      L_x * (ε * (hjNorm η + s₀)) + L_x * (s₀ * (hjNorm η + s₀)))
  linarith only [hM_le, hdiff, hH_err, hprod_err', he1, he2, he3, he4]

/-- **Uniqueness of State-Constrained Viscosity Solutions** on compact `Ω` with `HasInwardCone Ω`
(**no boundary condition prescribed**).
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.8, uniqueness without boundary data"
  (relation := adapted)]
theorem soner_uniqueness_bounded {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hcone : HasInwardCone Ω)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) u)
    (hv : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x = v x := fun x hx ↦
  le_antisymm
    (soner_comparison_bounded hΩ_comp hΩ_ne hcone hlam hLx hLp hH_x hH_p hu.1 hv.1 hu.2.1 hv.2.2
      x hx)
    (soner_comparison_bounded hΩ_comp hΩ_ne hcone hlam hLx hLp hH_x hH_p hv.1 hu.1 hv.2.1 hu.2.2
      x hx)

/-- **Soner Comparison on Compact Convex Domains** (direct corollary of `hasInwardCone_of_convex`
+ `soner_comparison_bounded`).
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, comparison on convex domains"
  (relation := adapted)]
theorem soner_comparison_convex {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p : ℝ}
    (hΩ_comp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : ContinuousOn u Ω) (hv_cont : ContinuousOn v Ω)
    (hsub : IsConstrainedSubsol Ω (fun x r q ↦ lam * r + H x q) u)
    (hsup : IsConstrainedSupersol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x ≤ v x :=
  soner_comparison_bounded hΩ_comp (hint.mono interior_subset)
    (hasInwardCone_of_convex hconv hint) hlam hLx hLp hH_x hH_p hu_cont hv_cont hsub hsup

/-- **Soner Uniqueness on Compact Convex Domains** (no boundary condition prescribed). -/
theorem soner_uniqueness_convex {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p : ℝ}
    (hΩ_comp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) u)
    (hv : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x = v x :=
  soner_uniqueness_bounded hΩ_comp (hint.mono interior_subset)
    (hasInwardCone_of_convex hconv hint) hlam hLx hLp hH_x hH_p hu hv

/-- **Uniform Soner Inward-Pointing Cone Condition** for general (possibly unbounded) closed
domains `Ω ⊆ ℝ^d` (Soner 1986; [bardi1997], Chapter IV, (5.1)):
there exist uniform `r, c > 0` and `M_η ≥ 0` such that at every `x₀ ∈ frontier Ω`, some vector
`η` with `hjNorm η ≤ M_η` maps `x + t • η + w` into `interior Ω` whenever `x ∈ Ω`,
`hjNorm (x - x₀) < r`, `t ∈ (0, c]`, and `hjNorm w < t * c`. -/
def HasUniformInwardCone (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ (r c M_η : ℝ), 0 < r ∧ 0 < c ∧ 0 ≤ M_η ∧
    ∀ x₀ ∈ frontier Ω, ∃ η : Fin d → ℝ, hjNorm η ≤ M_η ∧
      ∀ x ∈ Ω, hjNorm (x - x₀) < r → ∀ t ∈ Ioc (0 : ℝ) c,
        ∀ w : Fin d → ℝ, hjNorm w < t * c → x + t • η + w ∈ interior Ω

/-- Every compact domain `Ω` satisfying `HasInwardCone Ω` automatically satisfies
`HasUniformInwardCone Ω` (by finite subcover of `frontier Ω`). -/
theorem hasUniformInwardCone_of_isCompact {Ω : Set (Fin d → ℝ)}
    (hΩ_comp : IsCompact Ω) (hcone : HasInwardCone Ω) :
    HasUniformInwardCone Ω := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_comp.of_isClosed_subset isClosed_frontier (fun _ hx ↦ by
      rw [← hΩ_comp.isClosed.closure_eq]; exact hx.1)
  by_cases hne : (frontier Ω).Nonempty
  · choose η_f r_f c_f hr_f hc_f hprop using fun (z : frontier Ω) ↦ hcone z.1 z.2
    let S_d := Real.sqrt (d : ℝ) + 1
    have hSd : 0 < S_d := by positivity
    have hcover : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball z.1 (r_f z / (2 * S_d)) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self ?_⟩
      exact div_pos (hr_f ⟨x, hx⟩) (by positivity)
    obtain ⟨t, ht⟩ := hfr_comp.elim_finite_subcover
      (fun z : frontier Ω ↦ Metric.ball z.1 (r_f z / (2 * S_d)))
      (fun _ ↦ Metric.isOpen_ball) hcover
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (ht hx)
      exact ⟨z, hz⟩
    let r := t.inf' ht_ne (fun z ↦ r_f z / 2)
    let c := t.inf' ht_ne c_f
    let M_η := t.sup' ht_ne (fun z ↦ hjNorm (η_f z))
    have hr : 0 < r := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hr_f z)
    have hc : 0 < c := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hc_f z
    have hMη : 0 ≤ M_η := by
      obtain ⟨z, hz⟩ := ht_ne
      exact (hjNorm_nonneg (η_f z)).trans (Finset.le_sup' (fun z ↦ hjNorm (η_f z)) hz)
    refine ⟨r, c, M_η, hr, hc, hMη, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hx₀)
    refine ⟨η_f z, Finset.le_sup' (fun z ↦ hjNorm (η_f z)) hz, fun x hxΩ hxr s hs w hw ↦ ?_⟩
    have hxz_hj : hjNorm (x₀ - z.1) < r_f z / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hxz
      have h1 : hjNorm (x₀ - z.1) ≤ Real.sqrt (d : ℝ) * ‖x₀ - z.1‖ := hjNorm_le_sqrt_d_mul_norm _
      have h2 : S_d * ‖x₀ - z.1‖ < r_f z / 2 := by
        have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * S_d)).mp hxz
        linarith only [hmul]
      have h3 : Real.sqrt (d : ℝ) * ‖x₀ - z.1‖ ≤ S_d * ‖x₀ - z.1‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [S_d]; linarith) (norm_nonneg _)
      linarith only [h1, h2, h3]
    have hxr_z : hjNorm (x - z.1) < r_f z := by
      have htri := hjNorm_sub_triangle x x₀ z.1
      have hrl : r ≤ r_f z / 2 := Finset.inf'_le (fun z ↦ r_f z / 2) hz
      linarith only [htri, hxr, hrl, hxz_hj]
    have hcl : c ≤ c_f z := Finset.inf'_le c_f hz
    exact hprop z x hxΩ hxr_z s ⟨hs.1, hs.2.trans hcl⟩ w
      (hw.trans_le (mul_le_mul_of_nonneg_left hcl hs.1.le))
  · refine ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl, fun x₀ hx₀ ↦ ?_⟩
    exact absurd ⟨x₀, hx₀⟩ hne

/-- Given a uniform inward cone on `Ω` with parameters `(r, c, M_η)`, every point `x₀ ∈ Ω`
(whether near `frontier Ω` or strictly in `interior Ω`) admits a vector `η` with `hjNorm η ≤ M_η`
working on the ball `{x ∈ Ω | hjNorm (x - x₀) < r / 4}` with parameter `c' = min c (min 1 (r / 8))`.
-/
private theorem inward_data_near_pt {Ω : Set (Fin d → ℝ)} {r c M_η : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hMη : 0 ≤ M_η)
    (hcone_unif : ∀ z₀ ∈ frontier Ω, ∃ η : Fin d → ℝ, hjNorm η ≤ M_η ∧
      ∀ x ∈ Ω, hjNorm (x - z₀) < r → ∀ t ∈ Ioc (0 : ℝ) c,
        ∀ w : Fin d → ℝ, hjNorm w < t * c → x + t • η + w ∈ interior Ω)
    {x₀ : Fin d → ℝ} (hx₀Ω : x₀ ∈ Ω) :
    ∃ η : Fin d → ℝ, hjNorm η ≤ M_η ∧
      ∀ x ∈ Ω, hjNorm (x - x₀) < r / 4 → ∀ t ∈ Ioc (0 : ℝ) (min c (min 1 (r / 8))),
        ∀ w : Fin d → ℝ, hjNorm w < t * min c (min 1 (r / 8)) →
          x + t • η + w ∈ interior Ω := by
  let c' := min c (min 1 (r / 8))
  have hc' : 0 < c' := by positivity
  by_cases hfr : ∃ z₀ ∈ frontier Ω, hjNorm (x₀ - z₀) < r / 2
  · obtain ⟨z₀, hz₀, hdist⟩ := hfr
    obtain ⟨η, hη_le, hη_in⟩ := hcone_unif z₀ hz₀
    refine ⟨η, hη_le, fun x hxΩ hxr t ht w hw ↦ ?_⟩
    have hxz : hjNorm (x - z₀) < r := by
      have htri := hjNorm_sub_triangle x x₀ z₀
      linarith only [htri, hxr, hdist, hr]
    have htc : c' ≤ c := min_le_left _ _
    exact hη_in x hxΩ hxz t ⟨ht.1, ht.2.trans htc⟩ w
      (hw.trans_le (mul_le_mul_of_nonneg_left htc ht.1.le))
  · push Not at hfr
    have hball_int : ∀ y : Fin d → ℝ, hjNorm (y - x₀) < r / 2 → y ∈ interior Ω := by
      intro y hy
      by_contra hnout
      let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | x₀ + s • (y - x₀) ∉ interior Ω}
      have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hnout⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      let sstar := sInf S
      have hs_mem : sstar ∈ Icc (0 : ℝ) 1 :=
        ⟨le_csInf hS_ne fun _ hs ↦ hs.1.1,
         csInf_le hS_bdd ⟨⟨zero_le_one, le_rfl⟩, by simpa using hnout⟩⟩
      let zstar := x₀ + sstar • (y - x₀)
      have hcont_seg : Continuous (fun s : ℝ ↦ x₀ + s • (y - x₀)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hcont_seg)
      have hz_not_int : zstar ∉ interior Ω := (hS_closed.csInf_mem hS_ne hS_bdd).2
      have hx₀_int : x₀ ∈ interior Ω := by
        by_contra hxni
        have hxfr : x₀ ∈ frontier Ω := ⟨subset_closure hx₀Ω, hxni⟩
        have := hfr x₀ hxfr; rw [sub_self, hjNorm_zero] at this; linarith only [this, hr]
      have hs_pos : 0 < sstar := by
        refine lt_of_le_of_ne hs_mem.1 fun heq ↦ hz_not_int ?_
        dsimp [zstar]; rw [← heq, zero_smul, add_zero]; exact hx₀_int
      have hz_cl : zstar ∈ closure Ω := by
        refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
        have hpre := hcont_seg.continuousAt.preimage_mem_nhds hU
        obtain ⟨δu, hδu, hball⟩ := Metric.mem_nhds_iff.mp hpre
        let s' := max 0 (sstar - δu / 2)
        have hs'_lt : s' < sstar := max_lt hs_pos (by linarith only [hδu])
        have hs'_mem_Icc : s' ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, hs'_lt.le.trans hs_mem.2⟩
        have hs'_int : x₀ + s' • (y - x₀) ∈ interior Ω := by
          by_contra hni
          have hle := csInf_le hS_bdd ⟨hs'_mem_Icc, hni⟩
          linarith only [hle, hs'_lt]
        have hs'_in_U : x₀ + s' • (y - x₀) ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
          dsimp [s']; linarith only [le_max_right (0 : ℝ) (sstar - δu / 2), hδu])
        exact ⟨x₀ + s' • (y - x₀), hs'_in_U, interior_subset hs'_int⟩
      have hz_dist : hjNorm (zstar - x₀) < r / 2 := by
        rw [show zstar - x₀ = sstar • (y - x₀) by dsimp [zstar]; abel,
          hjNorm_smul, abs_of_nonneg hs_mem.1]
        exact (mul_le_of_le_one_left (hjNorm_nonneg _) hs_mem.2).trans_lt hy
      have hbad := hfr zstar ⟨hz_cl, hz_not_int⟩
      rw [hjNorm_sub_comm] at hbad; linarith only [hbad, hz_dist]
    refine ⟨0, by rw [hjNorm_zero]; exact hMη, fun x _ hxr t ht w hw ↦ ?_⟩
    rw [smul_zero, add_zero]
    refine hball_int (x + w) ?_
    have htri : hjNorm (x + w - x₀) ≤ hjNorm (x - x₀) + hjNorm w := by
      rw [show x + w - x₀ = (x - x₀) + w by abel]; exact hjNorm_add_le _ _
    have ht1 : t ≤ 1 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc'r : c' ≤ r / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hw1 : hjNorm w < r / 8 := by
      have hmul := mul_le_mul ht1 hc'r hc'.le zero_le_one
      linarith only [hw, hmul]
    linarith only [htri, hxr, hw1, hr]

/-- Clean algebraic bound for the final step of `soner_comparison_closed` (kept separate so local
`let` definitions never enter `positivity`/`field_simp`/`linarith`). -/
private theorem soner_closed_step5
    {lam δ L_x L_p M_η ε s₀ σ τ₀ v_diff x_err yx_err w_norm p_norm : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMη : 0 ≤ M_η)
    (hε : 0 < ε) (hs₀ : 0 < s₀) (hσ : 0 < σ) (hτ₀ : 0 < τ₀)
    (hs₀_le1 : s₀ ≤ 1)
    (hε_bd : ε ≤ δ / (8 * (L_x + 1) * (M_η + 1)))
    (hs₀_bd : s₀ ≤ δ / (8 * (L_x + 1) * (M_η + 2)))
    (hσ_bd : σ ≤ δ / (8 * (L_x + L_p + 1)))
    (hτ₀_bd : τ₀ ≤ δ / (8 * (lam + 1)))
    (hv_diff : v_diff ≤ τ₀)
    (hx_err : x_err ≤ σ)
    (hw_lt : w_norm / ε < s₀)
    (hyx_nn : 0 ≤ yx_err) (hyx_le : yx_err ≤ ε * M_η + w_norm)
    (hp_eq : p_norm = (1 / ε ^ 2) * w_norm)
    {M uv_diff : ℝ}
    (hM_le : lam * M ≤ lam * uv_diff + lam * τ₀ + lam * v_diff)
    (hdiff : lam * uv_diff ≤ L_x * (1 + p_norm) * yx_err + 2 * L_p * x_err) :
    lam * M ≤ δ := by
  have hyx_bd : yx_err ≤ ε * (M_η + s₀) := by
    have hw_le : w_norm ≤ s₀ * ε := ((div_lt_iff₀ hε).mp hw_lt).le
    linarith only [hyx_le, hw_le]
  have hp_div : p_norm = (w_norm / ε) / ε := by
    rw [hp_eq]; field_simp [hε.ne']
  have hmul1 : p_norm * yx_err ≤ s₀ * (M_η + s₀) := by
    rw [hp_div]
    calc (w_norm / ε) / ε * yx_err
        ≤ (s₀ / ε) * (ε * (M_η + s₀)) :=
          mul_le_mul (div_le_div_of_nonneg_right hw_lt.le hε.le) hyx_bd
            hyx_nn (div_nonneg hs₀.le hε.le)
      _ = s₀ * (M_η + s₀) := by field_simp [hε.ne']
  have hsum : (1 + p_norm) * yx_err ≤ ε * (M_η + s₀) + s₀ * (M_η + s₀) := by
    rw [add_mul, one_mul]; exact add_le_add hyx_bd hmul1
  have hprod : L_x * (1 + p_norm) * yx_err ≤
      L_x * (ε * (M_η + s₀)) + L_x * (s₀ * (M_η + s₀)) := by
    have hm := mul_le_mul_of_nonneg_left hsum hLx
    linarith only [hm, show L_x * (ε * (M_η + s₀) + s₀ * (M_η + s₀)) =
      L_x * (ε * (M_η + s₀)) + L_x * (s₀ * (M_η + s₀)) by ring]
  have he1 : L_x * (ε * (M_η + s₀)) ≤ δ / 8 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (L_x + 1) * (M_η + 1))).mp hε_bd
    have h1 := mul_le_mul_of_nonneg_left (show M_η + s₀ ≤ M_η + 1 by linarith only [hs₀_le1]) hε.le
    have h2 : L_x * (ε * (M_η + 1)) ≤ (L_x + 1) * (ε * (M_η + 1)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
        (mul_nonneg hε.le (by linarith only [hMη]))
    linarith only [hm, mul_le_mul_of_nonneg_left h1 hLx, h2]
  have he2 : L_x * (s₀ * (M_η + s₀)) ≤ δ / 8 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (L_x + 1) * (M_η + 2))).mp hs₀_bd
    have h1 := mul_le_mul_of_nonneg_left
      (show M_η + s₀ ≤ M_η + 2 by linarith only [hs₀_le1]) hs₀.le
    have h2 : L_x * (s₀ * (M_η + 2)) ≤ (L_x + 1) * (s₀ * (M_η + 2)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hs₀.le (by linarith only [hMη]))
    linarith only [hm, mul_le_mul_of_nonneg_left h1 hLx, h2]
  have he3 : 2 * L_p * x_err ≤ δ / 4 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (L_x + L_p + 1))).mp hσ_bd
    have h1 := mul_le_mul_of_nonneg_left hx_err hLp
    have h2 : L_p * σ ≤ (L_x + L_p + 1) * σ :=
      mul_le_mul_of_nonneg_right (by linarith only [hLx]) hσ.le
    linarith only [h1, h2, hm]
  have he4 : lam * τ₀ + lam * v_diff ≤ δ / 4 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (lam + 1))).mp hτ₀_bd
    have h1 := mul_le_mul_of_nonneg_left hv_diff hlam.le
    have h2 : lam * τ₀ ≤ (lam + 1) * τ₀ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ₀.le
    linarith only [h1, h2, hm]
  linarith only [hM_le, hdiff, hprod, he1, he2, he3, he4, hδ]

/-- **Soner's (1986) Comparison Principle on Closed (Possibly Unbounded) Domains**
([bardi1997], Chapter IV, Theorem 5.8):
for any nonempty **closed** domain `Ω ⊆ ℝ^d` satisfying `HasUniformInwardCone Ω`, `λ > 0`,
and Hamiltonian `H` satisfying `|H x p - H y p| ≤ L_x (1 + hjNorm p) hjNorm (x - y)` and
`|H x p - H x q| ≤ L_p hjNorm (p - q)`: if `u` is a bounded continuous constrained subsolution
on `closure Ω` and `v` is a bounded **uniformly continuous** (`BUC(Ω)`) constrained
supersolution on `interior Ω` of `λ w + H(x, Dw) = 0`, then `∀ x ∈ Ω, u x ≤ v x` with
**no boundary condition** and **no compactness** assumption on `Ω`.
(Note: primary reference Soner (1986) *SIAM J. Control Optim.* 24(3):552–561 is not yet in
`docs/references.bib`; cited via `bardi1997` Ch. IV Thm. 5.8.)
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.8, comparison on closed unbounded domains"
  (relation := adapted)]
theorem soner_comparison_closed {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p M_u : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_ne : Ω.Nonempty) (hcone : HasUniformInwardCone Ω)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : ContinuousOn u Ω) (hv_uc : UniformContinuousOn v Ω)
    (hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u) (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M_u)
    (hsub : IsConstrainedSubsol Ω (fun x r q ↦ lam * r + H x q) u)
    (hsup : IsConstrainedSupersol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x ≤ v x := by
  obtain ⟨r, c, M_η, hr, hc, hMη, hcone_unif⟩ := hcone
  have hM_bdd : BddAbove ((fun x ↦ u x - v x) '' Ω) :=
    ⟨2 * M_u, by
      rintro _ ⟨x, hx, rfl⟩
      linarith [(abs_le.mp (hu_bdd x hx)).2, (abs_le.mp (hv_bdd x hx)).1]⟩
  set M := sSup ((fun x ↦ u x - v x) '' Ω)
  suffices hM : M ≤ 0 by
    intro x hx
    have hle : u x - v x ≤ M := le_csSup hM_bdd ⟨x, hx, rfl⟩
    linarith only [hle, hM]
  refine nonpos_of_mul_nonpos_right ?_ hlam
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  let r' := r / 4
  have hr' : 0 < r' := by positivity
  let c' := min c (min 1 (r / 8))
  have hc' : 0 < c' := by positivity
  let s₀ := min (min (c' / 2) 1)
    (min (δ / (8 * (L_x + 1) * (M_η + 2))) (δ / (8 * (L_x + 1))))
  have hs₀ : 0 < s₀ := by positivity
  let τ_v := min (s₀ ^ 2 / 12) (min (δ / (8 * (lam + 1))) 1)
  have hτ_v : 0 < τ_v := by positivity
  obtain ⟨γ_v, hγv, hv_mod⟩ := Metric.uniformContinuousOn_iff.mp hv_uc τ_v hτ_v
  let σ := min (min (r' / 2) (γ_v / 4)) (δ / (8 * (L_x + L_p + 1)))
  have hσ : 0 < σ := by positivity
  let τ_p := min (σ ^ 2 / 12) 1
  have hτ_p : 0 < τ_p := by positivity
  obtain ⟨γ_p, hγp, hv_mod_p⟩ := Metric.uniformContinuousOn_iff.mp hv_uc τ_p hτ_p
  let γ := min γ_v γ_p
  have hγ : 0 < γ := by positivity
  let τ₀ := min τ_v τ_p
  have hτ₀ : 0 < τ₀ := by positivity
  have hτ₀_le1 : τ₀ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Choose `x₀ ∈ Ω` within `τ₀` of the global supremum `M`.
  obtain ⟨_, ⟨x₀, hx₀Ω, rfl⟩, hx₀_near⟩ :=
    exists_lt_of_lt_csSup (hΩ_ne.image (fun x ↦ u x - v x))
      (show M - τ₀ < M by linarith only [hτ₀])
  -- Obtain an inward-cone vector `η` at `x₀` with uniform norm bound `hjNorm η ≤ M_η`.
  obtain ⟨η, hη_le, hshift_in⟩ := inward_data_near_pt hr hc hMη hcone_unif hx₀Ω
  let ε := min (min c' (γ / (4 * (M_η + 1))))
    (min (γ / (4 * (Real.sqrt (8 * M_u + 2) + 1))) (δ / (8 * (L_x + 1) * (M_η + 1))))
  have hε : 0 < ε := by positivity
  have hε_le_c' : ε ≤ c' := (min_le_left _ _).trans (min_le_left _ _)
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    u p.1 - v p.2 - (1 / (2 * ε ^ 2)) * hjNormSq (p.1 - p.2 + ε • η) - hjNormSq (p.1 - x₀)
  have hΦ_cont : ContinuousOn Φ (Ω ×ˢ Ω) :=
    (((hu_cont.comp continuous_fst.continuousOn (fun _ h ↦ h.1)).sub
      (hv_uc.continuousOn.comp continuous_snd.continuousOn (fun _ h ↦ h.2))).sub
      (continuous_const.mul (continuous_hjNormSq.comp
        ((continuous_fst.sub continuous_snd).add continuous_const))).continuousOn).sub
      (continuous_hjNormSq.comp (continuous_fst.sub continuous_const)).continuousOn
  have hx₀_shift_in : x₀ + ε • η ∈ interior Ω := by
    have h0 := hshift_in x₀ hx₀Ω (by simp only [sub_self, hjNorm_zero]; exact hr')
      ε ⟨hε, hε_le_c'⟩ 0 (by rw [hjNorm_zero]; positivity)
    simpa only [add_zero] using h0
  have hx₀_shift_Ω : x₀ + ε • η ∈ Ω := interior_subset hx₀_shift_in
  -- Localize to compact balls `K₁ ×ˢ K₂ ⊆ Ω ×ˢ Ω`.
  let R₁ := Real.sqrt (4 * M_u + 1) + 1
  let R₂ := R₁ + Real.sqrt (8 * M_u + 2) * ε + ε * M_η + 1
  let K₁ : Set (Fin d → ℝ) := Ω ∩ {x | hjNorm (x - x₀) ≤ R₁}
  let K₂ : Set (Fin d → ℝ) := Ω ∩ {y | hjNorm (y - x₀) ≤ R₂}
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_hjClosedBall x₀ R₁).of_isClosed_subset
      (hΩ_closed.inter (isClosed_le (continuous_hjNorm.comp (continuous_id.sub continuous_const))
        continuous_const)) (fun _ h ↦ h.2)
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_hjClosedBall x₀ R₂).of_isClosed_subset
      (hΩ_closed.inter (isClosed_le (continuous_hjNorm.comp (continuous_id.sub continuous_const))
        continuous_const)) (fun _ h ↦ h.2)
  have hx₀_K₁ : x₀ ∈ K₁ := ⟨hx₀Ω, by
    change hjNorm (x₀ - x₀) ≤ R₁; rw [sub_self, hjNorm_zero]; positivity⟩
  have hxs_K₂ : x₀ + ε • η ∈ K₂ := ⟨hx₀_shift_Ω, by
    change hjNorm (x₀ + ε • η - x₀) ≤ R₂
    rw [add_sub_cancel_left, hjNorm_smul, abs_of_pos hε]
    have hm := mul_le_mul_of_nonneg_left hη_le hε.le
    dsimp [R₂, R₁]; linarith only [hm, mul_nonneg (Real.sqrt_nonneg (8 * M_u + 2)) hε.le,
      Real.sqrt_nonneg (4 * M_u + 1)]⟩
  obtain ⟨⟨xε, yε⟩, ⟨⟨hxεΩ, _⟩, ⟨hyεΩ, _⟩⟩, hmax_K⟩ :=
    (hK₁_comp.prod hK₂_comp).exists_isMaxOn ⟨(x₀, x₀ + ε • η), ⟨hx₀_K₁, hxs_K₂⟩⟩
      (hΦ_cont.mono (Set.prod_mono inter_subset_left inter_subset_left))
  have hmax_Φ : ∀ x ∈ Ω, ∀ y ∈ Ω, Φ (x, y) ≤ Φ (xε, yε) := fun x hxΩ y hyΩ ↦ by
    by_cases hmem : x ∈ K₁ ∧ y ∈ K₂
    · exact hmax_K hmem
    · have hbig : 4 * M_u < (1 / (2 * ε ^ 2)) * hjNormSq (x - y + ε • η) + hjNormSq (x - x₀) := by
        by_cases hx1 : hjNorm (x - x₀) ≤ R₁
        · have hy2 : R₂ < hjNorm (y - x₀) := by
            by_contra hy_le; push Not at hy_le; exact hmem ⟨⟨hxΩ, hx1⟩, ⟨hyΩ, hy_le⟩⟩
          have htri : hjNorm (y - x₀) ≤
              hjNorm (x - y + ε • η) + hjNorm (x - x₀) + ε * hjNorm η := by
            have heq : y - x₀ = -(x - y + ε • η) + (x - x₀) + ε • η := by abel
            rw [heq]
            have h1 := hjNorm_add_le (-(x - y + ε • η) + (x - x₀)) (ε • η)
            have h2 := hjNorm_add_le (-(x - y + ε • η)) (x - x₀)
            rw [hjNorm_neg] at h2
            rw [hjNorm_smul, abs_of_pos hε] at h1
            linarith only [h1, h2]
          have hηm := mul_le_mul_of_nonneg_left hη_le hε.le
          have hw_gt : Real.sqrt (8 * M_u + 2) * ε < hjNorm (x - y + ε • η) := by
            dsimp [R₂] at hy2; linarith only [htri, hx1, hy2, hηm]
          have hsq := pow_lt_pow_left₀ hw_gt (by positivity) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, mul_pow, Real.sq_sqrt (by positivity)] at hsq
          have h1 : 4 * M_u + 1 < (1 / (2 * ε ^ 2)) * hjNormSq (x - y + ε • η) := by
            have hm := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 1 / (2 * ε ^ 2))
            have hcan : (1 / (2 * ε ^ 2)) * ((8 * M_u + 2) * ε ^ 2) = 4 * M_u + 1 := by
              field_simp [hε.ne']; ring
            linarith only [hm, hcan]
          linarith only [h1, hjNormSq_nonneg (x - x₀)]
        · push Not at hx1
          have hgt : Real.sqrt (4 * M_u + 1) < hjNorm (x - x₀) := by dsimp [R₁] at hx1; linarith
          have hsq := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
          have hnn : 0 ≤ (1 / (2 * ε ^ 2)) * hjNormSq (x - y + ε • η) :=
            mul_nonneg (by positivity) (hjNormSq_nonneg _)
          linarith only [hsq, hnn]
      have hle0 : Φ (x, y) ≤ Φ (x₀, x₀ + ε • η) := by
        dsimp only [Φ]
        have hz : x₀ - (x₀ + ε • η) + ε • η = 0 := by abel
        rw [hz, sub_self, hjNormSq_zero, mul_zero, sub_zero, sub_zero]
        linarith [(abs_le.mp (hu_bdd x hxΩ)).2, (abs_le.mp (hv_bdd y hyΩ)).1,
          (abs_le.mp (hu_bdd x₀ hx₀Ω)).1, (abs_le.mp (hv_bdd _ hx₀_shift_Ω)).2]
      exact hle0.trans (hmax_K ⟨hx₀_K₁, hxs_K₂⟩)
  set wε := xε - yε + ε • η
  have hcomp_clean : (1 / (2 * ε ^ 2)) * hjNormSq wε + hjNormSq (xε - x₀) ≤
      τ₀ + (v (x₀ + ε • η) - v x₀) + (v xε - v yε) := by
    have h1 : Φ (x₀, x₀ + ε • η) ≤ Φ (xε, yε) := hmax_Φ x₀ hx₀Ω _ hx₀_shift_Ω
    dsimp only [Φ] at h1
    have hz1 : x₀ - (x₀ + ε • η) + ε • η = 0 := by abel
    rw [hz1, sub_self, hjNormSq_zero, mul_zero, sub_zero, sub_zero] at h1
    have h2 : u xε - v xε ≤ M := le_csSup hM_bdd ⟨xε, hxεΩ, rfl⟩
    change u x₀ - v (x₀ + ε • η) ≤
      u xε - v yε - (1 / (2 * ε ^ 2)) * hjNormSq wε - hjNormSq (xε - x₀) at h1
    linarith only [h1, h2, hx₀_near]
  have hw_init : hjNorm wε ≤ Real.sqrt (8 * M_u + 2) * ε := by
    have hvb1 : v (x₀ + ε • η) - v x₀ ≤ 2 * M_u := by
      linarith [(abs_le.mp (hv_bdd _ hx₀_shift_Ω)).2, (abs_le.mp (hv_bdd _ hx₀Ω)).1]
    have hvb2 : v xε - v yε ≤ 2 * M_u := by
      linarith [(abs_le.mp (hv_bdd _ hxεΩ)).2, (abs_le.mp (hv_bdd _ hyεΩ)).1]
    have hhalf : (1 / (2 * ε ^ 2)) * hjNormSq wε ≤ 4 * M_u + 1 := by
      linarith only [hcomp_clean, hvb1, hvb2, hτ₀_le1, hjNormSq_nonneg (xε - x₀)]
    have hsq : hjNormSq wε ≤ (8 * M_u + 2) * ε ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ε ^ 2)
      have hcan : 2 * ε ^ 2 * ((1 / (2 * ε ^ 2)) * hjNormSq wε) = hjNormSq wε := by
        field_simp [hε.ne']
      linarith only [hm, hcan]
    have hsq2 : hjNorm wε ^ 2 ≤ (Real.sqrt (8 * M_u + 2) * ε) ^ 2 := by
      rw [hjNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    have hrt := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (hjNorm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  have hxy_diff : ‖xε - yε‖ ≤ hjNorm wε + ε * M_η := by
    have heq : xε - yε = wε - ε • η := by dsimp [wε]; abel
    rw [heq]
    have h1 := norm_le_hjNorm (wε - ε • η)
    have h2 := hjNorm_sub_le_add wε (ε • η)
    rw [hjNorm_smul, abs_of_pos hε] at h2
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hη_le hε.le]
  have hxy_lt_γ : dist xε yε < γ := by
    rw [dist_eq_norm]
    have hε1 : ε * M_η < γ / 4 := by
      have hle : ε ≤ γ / (4 * (M_η + 1)) := (min_le_left _ _).trans (min_le_right _ _)
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * (M_η + 1))).mp hle
      nlinarith only [hm, hMη, hε, hγ]
    have hε2 : Real.sqrt (8 * M_u + 2) * ε < γ / 4 := by
      have hle : ε ≤ γ / (4 * (Real.sqrt (8 * M_u + 2) + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * (Real.sqrt (8 * M_u + 2) + 1))).mp hle
      nlinarith only [hm, Real.sqrt_nonneg (8 * M_u + 2), hε, hγ]
    linarith only [hxy_diff, hw_init, hε1, hε2, hγ]
  have hx0_lt_γ : dist (x₀ + ε • η) x₀ < γ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have h1 := (norm_le_hjNorm (ε • η)).trans_eq (by rw [hjNorm_smul, abs_of_pos hε])
    have hle : ε ≤ γ / (4 * (M_η + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * (M_η + 1))).mp hle
    nlinarith only [h1, hm, mul_le_mul_of_nonneg_left hη_le hε.le, hMη, hε, hγ]
  have hv1_lt : |v (x₀ + ε • η) - v x₀| < τ₀ := by
    have h1 : |v (x₀ + ε • η) - v x₀| < τ_v := by
      simpa only [Real.dist_eq] using
        hv_mod (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_left _ _))
    have h2 : |v (x₀ + ε • η) - v x₀| < τ_p := by
      simpa only [Real.dist_eq] using
        hv_mod_p (x₀ + ε • η) hx₀_shift_Ω x₀ hx₀Ω (hx0_lt_γ.trans_le (min_le_right _ _))
    exact lt_min h1 h2
  have hv2_lt : |v xε - v yε| < τ₀ := by
    have h1 : |v xε - v yε| < τ_v := by
      simpa only [Real.dist_eq] using
        hv_mod xε hxεΩ yε hyεΩ (hxy_lt_γ.trans_le (min_le_left _ _))
    have h2 : |v xε - v yε| < τ_p := by
      simpa only [Real.dist_eq] using
        hv_mod_p xε hxεΩ yε hyεΩ (hxy_lt_γ.trans_le (min_le_right _ _))
    exact lt_min h1 h2
  have hsmall_both : (1 / (2 * ε ^ 2)) * hjNormSq wε + hjNormSq (xε - x₀) < 3 * τ₀ := by
    linarith only [hcomp_clean, (abs_lt.mp hv1_lt).2, (abs_lt.mp hv2_lt).2]
  have hw_div_ε : hjNorm wε / ε < s₀ := by
    have h1 : (1 / (2 * ε ^ 2)) * hjNormSq wε < 3 * τ_v := by
      linarith only [hsmall_both, hjNormSq_nonneg (xε - x₀), min_le_left τ_v τ_p]
    have h2 : hjNormSq wε < 6 * τ_v * ε ^ 2 := by
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * ε ^ 2)
      have hcan : 2 * ε ^ 2 * ((1 / (2 * ε ^ 2)) * hjNormSq wε) = hjNormSq wε := by
        field_simp [hε.ne']
      linarith only [hm, hcan]
    have h3 : (hjNorm wε / ε) ^ 2 < s₀ ^ 2 := by
      rw [div_pow, hjNorm_sq, div_lt_iff₀ (by positivity : 0 < ε ^ 2)]
      have hτv_le : τ_v ≤ s₀ ^ 2 / 12 := min_le_left _ _
      nlinarith only [h2, hτv_le, sq_pos_of_pos hε]
    nlinarith [sq_nonneg (hjNorm wε / ε - s₀), div_nonneg (hjNorm_nonneg wε) hε.le, hs₀]
  have hxε_dist : hjNorm (xε - x₀) < σ := by
    have h1 : hjNormSq (xε - x₀) < 3 * τ_p := by
      have hnn : 0 ≤ (1 / (2 * ε ^ 2)) * hjNormSq wε :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      linarith only [hsmall_both, hnn, min_le_right τ_v τ_p]
    have h2 : hjNorm (xε - x₀) ^ 2 < σ ^ 2 := by
      rw [hjNorm_sq]; have hτp_le : τ_p ≤ σ ^ 2 / 12 := min_le_left _ _
      linarith only [h1, hτp_le, sq_pos_of_pos hσ]
    nlinarith [hjNorm_nonneg (xε - x₀), hσ]
  have hyε_int : yε ∈ interior Ω := by
    have hx_lt_r : hjNorm (xε - x₀) < r' :=
      hxε_dist.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
    have hw_lt_c : hjNorm (-wε) < ε * c' := by
      rw [hjNorm_neg]
      have hs_c : s₀ ≤ c' / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h1 : hjNorm wε < s₀ * ε := (div_lt_iff₀ hε).mp hw_div_ε
      nlinarith only [h1, hs_c, hε, hc']
    have hyeq : xε + ε • η + (-wε) = yε := by dsimp [wε]; abel
    rw [← hyeq]
    exact hshift_in xε hxεΩ hx_lt_r ε ⟨hε, hε_le_c'⟩ (-wε) hw_lt_c
  set pε := (1 / ε ^ 2) • wε
  set px := pε + (2 : ℝ) • (xε - x₀)
  have hφ_x : HasFDerivAt
      (fun x ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - yε + ε • η) + hjNormSq (x - x₀))
      (dotCLM px) xε := by
    have hshift : HasFDerivAt (fun x ↦ hjNormSq (x - (yε - ε • η)))
        (dotCLM ((2 : ℝ) • (xε - (yε - ε • η)))) xε := hasFDerivAt_hjNormSq_sub _ xε
    have heq : (fun x : Fin d → ℝ ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - yε + ε • η) +
          hjNormSq (x - x₀)) =
        fun x ↦ v yε + (1 / (2 * ε ^ 2)) * hjNormSq (x - (yε - ε • η)) +
          hjNormSq (x - x₀) := funext fun x ↦ by
      rw [show x - yε + ε • η = x - (yε - ε • η) by abel]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (v yε) xε).add
      (hshift.const_mul (1 / (2 * ε ^ 2)))).add (hasFDerivAt_hjNormSq_sub x₀ xε)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, px, pε, wε,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε.ne']; ring
  have hφ_y : HasFDerivAt
      (fun y ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (xε - y + ε • η) - hjNormSq (xε - x₀))
      (dotCLM pε) yε := by
    have heq : (fun y : Fin d → ℝ ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (xε - y + ε • η) -
          hjNormSq (xε - x₀)) =
        fun y ↦ u xε - (1 / (2 * ε ^ 2)) * hjNormSq (y - (xε + ε • η)) -
          hjNormSq (xε - x₀) := funext fun y ↦ by
      rw [show xε - y + ε • η = (xε + ε • η) - y by abel, hjNormSq_sub_comm]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (u xε) yε).sub
      ((hasFDerivAt_hjNormSq_sub (xε + ε • η) yε).const_mul (1 / (2 * ε ^ 2)))).sub
      (hasFDerivAt_const (𝕜 := ℝ) (hjNormSq (xε - x₀)) yε)).congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, pε, wε,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    simp only [zero_apply, zero_sub, sub_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε.ne']; ring
  have hsub_at := hsub xε (subset_closure hxεΩ) _ px hφ_x (by
    filter_upwards [self_mem_nhdsWithin] with x hxΩ
    have h1 := hmax_Φ x hxΩ yε hyεΩ; dsimp only [Φ] at h1; linarith only [h1])
  have hsup_at := hsup yε hyε_int _ pε hφ_y (by
    obtain ⟨ρy, hρy, hby⟩ := Metric.isOpen_iff.mp isOpen_interior yε hyε_int
    filter_upwards [Metric.ball_mem_nhds yε hρy] with y hy
    have h1 := hmax_Φ xε hxεΩ y (interior_subset (hby hy))
    dsimp only [Φ] at h1; linarith only [h1])
  dsimp only at hsub_at hsup_at
  have hM_le : lam * M ≤ lam * (u xε - v yε) + lam * τ₀ + lam * (v (x₀ + ε • η) - v x₀) := by
    have h2 := hmax_Φ x₀ hx₀Ω _ hx₀_shift_Ω; dsimp only [Φ] at h2
    have hz1 : x₀ - (x₀ + ε • η) + ε • η = 0 := by abel
    rw [hz1, sub_self, hjNormSq_zero, mul_zero, sub_zero, sub_zero] at h2
    have h3 : 0 ≤ (1 / (2 * ε ^ 2)) * hjNormSq wε :=
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg ε)))
        (hjNormSq_nonneg _)
    have h5 : M ≤ u xε - v yε + τ₀ + (v (x₀ + ε • η) - v x₀) := by
      change u x₀ - v (x₀ + ε • η) ≤ u xε - v yε - (1 / (2 * ε ^ 2)) * hjNormSq wε -
        hjNormSq (xε - x₀) at h2
      linarith only [h2, h3, hjNormSq_nonneg (xε - x₀), hx₀_near]
    have h6 := mul_le_mul_of_nonneg_left h5 hlam.le
    linarith only [h6]
  have hdiff : lam * (u xε - v yε) ≤ H yε pε - H xε px := by linarith only [hsub_at, hsup_at]
  have hH_err : H yε pε - H xε px ≤
      L_x * (1 + hjNorm pε) * hjNorm (yε - xε) + 2 * L_p * hjNorm (xε - x₀) := by
    have h1 := (le_abs_self _).trans (hH_x yε hyεΩ xε hxεΩ pε)
    have h2 := (le_abs_self _).trans (hH_p xε hxεΩ pε px)
    have hpx_d : hjNorm (pε - px) = 2 * hjNorm (xε - x₀) := by
      rw [show pε - px = -((2 : ℝ) • (xε - x₀)) by dsimp [px]; abel,
        hjNorm_neg, hjNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hpx_d] at h2; linarith only [h1, h2]
  exact soner_closed_step5 hlam hδ hLx hLp hMη hε hs₀ hσ hτ₀
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    (min_le_right _ _)
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (abs_lt.mp hv1_lt).2.le
    hxε_dist.le
    hw_div_ε
    (hjNorm_nonneg _)
    (by
      rw [show yε - xε = ε • η - wε by dsimp [wε]; abel]
      have h1 := hjNorm_sub_le_add (ε • η) wε
      rw [hjNorm_smul, abs_of_pos hε] at h1
      linarith only [h1, mul_le_mul_of_nonneg_left hη_le hε.le])
    (by
      dsimp only [pε]
      rw [hjNorm_smul, abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hε))])
    hM_le (hdiff.trans hH_err)

/-- **Uniqueness of State-Constrained Viscosity Solutions on Closed Unbounded Domains**
with `HasUniformInwardCone Ω` and `BUC(Ω)` solutions (no boundary condition prescribed).
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.8, uniqueness on closed unbounded domains"
  (relation := adapted)]
theorem soner_uniqueness_closed {Ω : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {lam L_x L_p M_u : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_ne : Ω.Nonempty) (hcone : HasUniformInwardCone Ω)
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hH_x : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_uc : UniformContinuousOn u Ω) (hv_uc : UniformContinuousOn v Ω)
    (hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u) (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M_u)
    (hu : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) u)
    (hv : IsConstrainedViscSol Ω (fun x r q ↦ lam * r + H x q) v) :
    ∀ x ∈ Ω, u x = v x := fun x hx ↦
  le_antisymm
    (soner_comparison_closed hΩ_closed hΩ_ne hcone hlam hLx hLp hMu hH_x hH_p
      hu.1 hv_uc hu_bdd hv_bdd hu.2.1 hv.2.2 x hx)
    (soner_comparison_closed hΩ_closed hΩ_ne hcone hlam hLx hLp hMu hH_x hH_p
      hv.1 hu_uc hv_bdd hu_bdd hv.2.1 hu.2.2 x hx)

/-! ## Section 3: State-Constrained Optimal Control, DPP & Unique Value Function Verification -/

section OptimalControl

variable {A : Type*} [MetricSpace A]

/-- An **admissible viable trajectory** on `Ω` starting at `x₀ ∈ Ω` for controlled dynamics
`ẋ = f(x, α)`: `x` is continuous on `[0, ∞)`, satisfies the integral ODE, and remains inside
`Ω` for all `t ≥ 0`. -/
structure ViableTraj (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → A → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) where
  /-- State trajectory. -/
  x : ℝ → (Fin d → ℝ)
  /-- Control trajectory. -/
  α : ℝ → A
  cont_x : ContinuousOn x (Ici 0)
  meas_f : AEStronglyMeasurable (fun t ↦ f (x t) (α t)) (volume.restrict (Ici 0))
  meas_α : ∀ (l : (Fin d → ℝ) → A → ℝ), Continuous (Function.uncurry l) →
    AEStronglyMeasurable (fun t ↦ l (x t) (α t)) (volume.restrict (Ici 0))
  init : x 0 = x₀
  ode : ∀ t : ℝ, 0 ≤ t → x t = x₀ + ∫ s in Ioc 0 t, f (x s) (α s) ∂volume
  viable : ∀ t : ℝ, 0 ≤ t → x t ∈ Ω

/-- Infinite-horizon discounted reward of a viable trajectory. -/
noncomputable def trajReward {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} (r : (Fin d → ℝ) → A → ℝ) (lam : ℝ) (τ : ViableTraj Ω f x₀) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (-lam * t) * r (τ.x t) (τ.α t) ∂volume

/-- Discounted **supremum value function** for the state-constrained optimal control problem
`W(x) = sup_{τ viable} ∫₀^∞ e^{-λ t} r(x(t), α(t)) dt`. -/
noncomputable def ctrlValue (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → A → (Fin d → ℝ))
    (r : (Fin d → ℝ) → A → ℝ) (lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  sSup (trajReward r lam '' (univ : Set (ViableTraj Ω f x)))

/-- The HJB Hamiltonian for **maximizing** discounted reward:
`H_max(x, p) := inf_{a ∈ A} (-⟨f(x, a), p⟩ - r(x, a))`.
Then `W` solves `λ W(x) + H_max(x, DW(x)) = 0` (i.e. `λ W(x) - sup_a (⟨f, DW⟩ + r) = 0`)
as a **constrained viscosity solution** (subsolution on `closure Ω`, supersolution on
`interior Ω`)! -/
noncomputable def ctrlHamMax (f : (Fin d → ℝ) → A → (Fin d → ℝ))
    (r : (Fin d → ℝ) → A → ℝ) (x p : Fin d → ℝ) : ℝ :=
  sInf ((fun a ↦ -dotProduct (f x a) p - r x a) '' univ)

/-- Exact regularity of `ctrlHamMax` on any compact control set `A`:
uniformly Lipschitz in `x` with linear growth in `p`, and uniformly Lipschitz in `p`. -/
theorem ctrlHamMax_lipschitz [CompactSpace A] [Nonempty A]
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {M_f L_f L_r : ℝ}
    (_hMf : 0 ≤ M_f) (_hLf : 0 ≤ L_f) (_hLr : 0 ≤ L_r)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, hjNorm (f x a - f y a) ≤ L_f * hjNorm (x - y))
    (hr_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, |r x a - r y a| ≤ L_r * hjNorm (x - y)) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ p : Fin d → ℝ,
      |ctrlHamMax f r x p - ctrlHamMax f r y p| ≤
        max L_f L_r * (1 + hjNorm p) * hjNorm (x - y)) ∧
    (∀ x ∈ Ω, ∀ p q : Fin d → ℝ,
      |ctrlHamMax f r x p - ctrlHamMax f r x q| ≤ M_f * hjNorm (p - q)) := by
  have hbdd_below : ∀ x p, BddBelow ((fun a : A ↦ -dotProduct (f x a) p - r x a) '' univ) :=
    fun x p ↦ (isCompact_univ.image (Continuous.sub
      (Continuous.neg (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (hf_cont.comp (continuous_const.prodMk continuous_id)))
          |>.mul continuous_const))
      (hr_cont.comp (continuous_const.prodMk continuous_id)))).bddBelow
  have hsub_inf : ∀ {g₁ g₂ : A → ℝ} {C : ℝ},
      BddBelow (g₁ '' univ) → BddBelow (g₂ '' univ) →
      (∀ a : A, g₁ a - g₂ a ≤ C) → sInf (g₁ '' univ) - sInf (g₂ '' univ) ≤ C := by
    intro g₁ g₂ C hb₁ hb₂ hle
    have h1 : sInf (g₁ '' univ) - C ≤ sInf (g₂ '' univ) := by
      refine le_csInf (univ_nonempty.image g₂) ?_
      rintro _ ⟨a, _, rfl⟩
      have h := csInf_le hb₁ ⟨a, mem_univ a, rfl⟩
      have ha := hle a
      linarith only [h, ha]
    linarith only [h1]
  refine ⟨fun x hx y hy p ↦ ?_, fun x hx p q ↦ ?_⟩
  · have hhalf : ∀ u ∈ Ω, ∀ v ∈ Ω,
        ctrlHamMax f r u p - ctrlHamMax f r v p ≤
          max L_f L_r * (1 + hjNorm p) * hjNorm (u - v) := fun u hu v hv ↦
      hsub_inf (hbdd_below u p) (hbdd_below v p) fun a ↦ by
        have h1 : -dotProduct (f u a) p - r u a - (-dotProduct (f v a) p - r v a) =
            dotProduct (f v a - f u a) p + (r v a - r u a) := by
          simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
        rw [h1]
        have hd := (le_abs_self _).trans (abs_dotProduct_le_hjNorm (f v a - f u a) p)
        have hfv := hf_lip v hv u hu a
        have hrv := (le_abs_self _).trans (hr_lip v hv u hu a)
        rw [hjNorm_sub_comm v u] at hfv hrv
        have hL1 : L_f ≤ max L_f L_r := le_max_left _ _
        have hL2 : L_r ≤ max L_f L_r := le_max_right _ _
        have hprod := mul_le_mul_of_nonneg_right hfv (hjNorm_nonneg p)
        have hm1 : L_f * hjNorm (u - v) * hjNorm p ≤
            max L_f L_r * hjNorm (u - v) * hjNorm p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hL1 (hjNorm_nonneg _)) (hjNorm_nonneg _)
        have hm2 : L_r * hjNorm (u - v) ≤ max L_f L_r * hjNorm (u - v) :=
          mul_le_mul_of_nonneg_right hL2 (hjNorm_nonneg _)
        have hsum_eq : max L_f L_r * hjNorm (u - v) * hjNorm p +
            max L_f L_r * hjNorm (u - v) =
            max L_f L_r * (1 + hjNorm p) * hjNorm (u - v) := by ring
        have hd' : dotProduct (f v a - f u a) p ≤ L_f * hjNorm (u - v) * hjNorm p :=
          hd.trans hprod
        linarith only [hd', hrv, hm1, hm2, hsum_eq]
    rw [abs_le]; refine ⟨?_, hhalf x hx y hy⟩
    have := hhalf y hy x hx; rw [hjNorm_sub_comm y x] at this; linarith only [this]
  · have hhalf : ∀ p₁ p₂ : Fin d → ℝ,
        ctrlHamMax f r x p₁ - ctrlHamMax f r x p₂ ≤ M_f * hjNorm (p₁ - p₂) := fun p₁ p₂ ↦
      hsub_inf (hbdd_below x p₁) (hbdd_below x p₂) fun a ↦ by
        have h1 : -dotProduct (f x a) p₁ - r x a - (-dotProduct (f x a) p₂ - r x a) =
            dotProduct (f x a) (p₂ - p₁) := by
          simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
        rw [h1]
        have hd := (le_abs_self _).trans (abs_dotProduct_le_hjNorm (f x a) (p₂ - p₁))
        rw [hjNorm_sub_comm p₂ p₁] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right (hf_bdd x hx a) (hjNorm_nonneg _))
    rw [abs_le]; refine ⟨?_, hhalf p q⟩
    have := hhalf q p; rw [hjNorm_sub_comm q p] at this; linarith only [this]

/-- Integrability of discounted running cost along any viable trajectory. -/
theorem integrable_discounted_reward {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {r : (Fin d → ℝ) → A → ℝ}
    {lam M_r : ℝ} (hlam : 0 < lam) (_hMr : 0 ≤ M_r)
    (hr_cont : Continuous (Function.uncurry r))
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    {x₀ : Fin d → ℝ} (τ : ViableTraj Ω f x₀) :
    Integrable (fun t ↦ Real.exp (-lam * t) * r (τ.x t) (τ.α t)) (volume.restrict (Ici 0)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * M_r) (Ici 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_set_ae Ioi_ae_eq_Ici.symm)
      |>.mul_const M_r
  refine hdom.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (τ.meas_α r hr_cont)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hr_bdd (τ.x t) (τ.viable t ht) (τ.α t)) (Real.exp_pos _).le

/-- Uniform bound on `trajReward` and `ctrlValue`. -/
theorem abs_trajReward_le {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {r : (Fin d → ℝ) → A → ℝ}
    {lam M_r : ℝ} (hlam : 0 < lam) (hMr : 0 ≤ M_r)
    (hr_cont : Continuous (Function.uncurry r))
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    {x₀ : Fin d → ℝ} (τ : ViableTraj Ω f x₀) :
    |trajReward r lam τ| ≤ M_r / lam := by
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) = lam⁻¹ := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) (0 : ℝ)
    simpa [mul_zero, Real.exp_zero, neg_neg] using h
  calc |trajReward r lam τ|
      ≤ ∫ t in Ici (0 : ℝ), |Real.exp (-lam * t) * r (τ.x t) (τ.α t)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Ici (0 : ℝ), Real.exp (-lam * t) * M_r ∂volume :=
        integral_mono_ae (integrable_discounted_reward hlam hMr hr_cont hr_bdd τ).abs
          (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_set_ae Ioi_ae_eq_Ici.symm)
            |>.mul_const M_r)
          (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hr_bdd _ (τ.viable t ht) _) (Real.exp_pos _).le)
    _ = M_r / lam := by
        rw [integral_mul_const, MeasureTheory.integral_Ici_eq_integral_Ioi, hint]
        ring

/-- Time-shift of a viable trajectory by `h ≥ 0`. -/
noncomputable def ViableTraj.shift {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (τ : ViableTraj Ω f x₀) {h : ℝ} (hh : 0 ≤ h)
    (_hf_cont : Continuous (Function.uncurry f)) {M_f : ℝ}
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f) :
    ViableTraj Ω f (τ.x h) where
  x := fun t ↦ τ.x (t + h)
  α := fun t ↦ τ.α (t + h)
  cont_x := τ.cont_x.comp (continuous_id.add continuous_const).continuousOn
    fun t ht ↦ add_nonneg ht hh
  meas_f := by
    have hmp := measurePreserving_add_right volume h
    have hm : AEStronglyMeasurable (fun t ↦ f (τ.x t) (τ.α t))
        (volume.restrict (Ici h)) :=
      τ.meas_f.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hh) le_rfl)
    have hqmp : Measure.QuasiMeasurePreserving (fun t : ℝ ↦ t + h)
        (volume.restrict (Ici 0)) (volume.restrict (Ici h)) := by
      refine ⟨measurable_add_const h, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
      rw [Measure.map_apply (measurable_add_const h) hs,
        Measure.restrict_apply (hs.preimage (measurable_add_const h))]
      rw [Measure.restrict_apply hs] at hzero
      have heq : (fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ici 0 = (fun t : ℝ ↦ t + h) ⁻¹' (s ∩ Ici h) := by
        ext t; simp only [mem_inter_iff, mem_preimage, mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
      rw [heq]
      rw [hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet]
      exact hzero
    exact hm.comp_quasiMeasurePreserving hqmp
  meas_α := fun l hl ↦ by
    have hmp := measurePreserving_add_right volume h
    have hm : AEStronglyMeasurable (fun t ↦ l (τ.x t) (τ.α t))
        (volume.restrict (Ici h)) :=
      (τ.meas_α l hl).mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hh) le_rfl)
    have hqmp : Measure.QuasiMeasurePreserving (fun t : ℝ ↦ t + h)
        (volume.restrict (Ici 0)) (volume.restrict (Ici h)) := by
      refine ⟨measurable_add_const h, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
      rw [Measure.map_apply (measurable_add_const h) hs,
        Measure.restrict_apply (hs.preimage (measurable_add_const h))]
      rw [Measure.restrict_apply hs] at hzero
      have heq : (fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ici 0 = (fun t : ℝ ↦ t + h) ⁻¹' (s ∩ Ici h) := by
        ext t; simp only [mem_inter_iff, mem_preimage, mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
      rw [heq, hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet]
      exact hzero
    exact hm.comp_quasiMeasurePreserving hqmp
  init := by simp
  ode := fun t ht ↦ by
    have h1 := τ.ode (t + h) (add_nonneg ht hh)
    have h2 := τ.ode h hh
    have hunion : Ioc (0 : ℝ) (t + h) = Ioc 0 h ∪ Ioc h (t + h) :=
      (Ioc_union_Ioc_eq_Ioc hh (by linarith)).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioc h (t + h)) := Ioc_disjoint_Ioc_of_le le_rfl
    have hint : ∀ b : ℝ, 0 ≤ b →
        IntegrableOn (fun s ↦ f (τ.x s) (τ.α s)) (Ioc 0 b) volume := fun b _ ↦
      (integrableOn_const (C := M_f)
        (by exact measure_Ioc_lt_top.ne : volume (Ioc (0 : ℝ) b) ≠ ⊤)).mono'
        (τ.meas_f.mono_measure (Measure.restrict_mono (fun s hs ↦ hs.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (norm_le_hjNorm _).trans (hf_bdd _ (τ.viable s hs.1.le) _))
    have hsplit : ∫ s in Ioc 0 (t + h), f (τ.x s) (τ.α s) ∂volume =
        (∫ s in Ioc 0 h, f (τ.x s) (τ.α s) ∂volume) +
        (∫ s in Ioc h (t + h), f (τ.x s) (τ.α s) ∂volume) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hint h hh)
        ((hint (t + h) (add_nonneg ht hh)).mono_set (Ioc_subset_Ioc_left hh))]
    have hchg : ∫ s in Ioc h (t + h), f (τ.x s) (τ.α s) ∂volume =
        ∫ s in Ioc 0 t, f (τ.x (s + h)) (τ.α (s + h)) ∂volume := by
      have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun s ↦ (Ioc h (t + h)).indicator (fun u ↦ f (τ.x u) (τ.α u)) s) h
      have hind : (fun s : ℝ ↦ (Ioc h (t + h)).indicator (fun u ↦ f (τ.x u) (τ.α u)) (s + h)) =
          (Ioc 0 t).indicator (fun s ↦ f (τ.x (s + h)) (τ.α (s + h))) := by
        ext s; by_cases hs : s ∈ Ioc 0 t
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
            (show s + h ∈ Ioc h (t + h) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
            (show s + h ∉ Ioc h (t + h) from fun ⟨a, b⟩ ↦ hs ⟨by linarith, by linarith⟩)]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        ← this, hind]
    rw [h1, h2, hsplit, hchg, add_assoc]
  viable := fun t ht ↦ τ.viable (t + h) (add_nonneg ht hh)

/-- **Reward splitting identity** along a time shift `h ≥ 0`. -/
theorem trajReward_eq_split {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {r : (Fin d → ℝ) → A → ℝ}
    {lam M_r M_f : ℝ} (hlam : 0 < lam) (hMr : 0 ≤ M_r)
    (hf_cont : Continuous (Function.uncurry f)) (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    {x₀ : Fin d → ℝ} (τ : ViableTraj Ω f x₀) {h : ℝ} (hh : 0 ≤ h) :
    trajReward r lam τ =
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
      Real.exp (-lam * h) * trajReward r lam (τ.shift hh hf_cont hf_bdd) := by
  have hint := integrable_discounted_reward hlam hMr hr_cont hr_bdd τ
  have hunion : Ioi (0 : ℝ) = Ioc 0 h ∪ Ioi h := (Ioc_union_Ioi_eq_Ioi hh).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Ioc_disjoint_Ioi_same
  have hsplit : trajReward r lam τ =
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
      (∫ s in Ioi h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) := by
    dsimp only [trajReward]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hunion,
      setIntegral_union hdisj measurableSet_Ioi
        (IntegrableOn.mono_set hint (fun s hs ↦ hs.1.le))
        (IntegrableOn.mono_set hint (fun s hs ↦ hh.trans hs.le))]
  have htail : ∫ s in Ioi h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume =
      Real.exp (-lam * h) * trajReward r lam (τ.shift hh hf_cont hf_bdd) := by
    dsimp only [trajReward, ViableTraj.shift]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s ↦ (Ioi h).indicator (fun u ↦ Real.exp (-lam * u) * r (τ.x u) (τ.α u)) s) h
    have hind : (fun s : ℝ ↦ (Ioi h).indicator
          (fun u ↦ Real.exp (-lam * u) * r (τ.x u) (τ.α u)) (s + h)) =
        (Ioi 0).indicator (fun s ↦ Real.exp (-lam * h) *
          (Real.exp (-lam * s) * r (τ.x (s + h)) (τ.α (s + h)))) := by
      ext s; by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
          (show s + h ∈ Ioi h by change h < s + h; change 0 < s at hs; linarith)]
        rw [show -lam * (s + h) = -lam * h + -lam * s by ring, Real.exp_add, mul_assoc]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
          (show s + h ∉ Ioi h by
            intro h'; change h < s + h at h'; exact hs (by change 0 < s; linarith))]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← hshift, hind]
  rw [hsplit, htail]

/-- **Verification Theorem (Soner 1986 / Capuzzo-Dolcetta–Lions 1990):**
on any compact domain `Ω` satisfying `HasInwardCone Ω`, any continuous constrained viscosity
solution `W` of `λ W(x) + ctrlHamMax f r x (DW(x)) = 0` is **unique** — no boundary data
required — and agrees identically with the state-constrained optimal control value function
`ctrlValue Ω f r lam`!
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.2 & 5.8, value function uniqueness"
  (relation := adapted)]
theorem state_constrained_value_is_unique_sol [CompactSpace A] [Nonempty A]
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {lam M_f L_f L_r : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hcone : HasInwardCone Ω)
    (hlam : 0 < lam) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hLr : 0 ≤ L_r)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, hjNorm (f x a - f y a) ≤ L_f * hjNorm (x - y))
    (hr_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, |r x a - r y a| ≤ L_r * hjNorm (x - y))
    {W₁ W₂ : (Fin d → ℝ) → ℝ}
    (hW₁ : IsConstrainedViscSol Ω (fun x s q ↦ lam * s + ctrlHamMax f r x q) W₁)
    (hW₂ : IsConstrainedViscSol Ω (fun x s q ↦ lam * s + ctrlHamMax f r x q) W₂) :
    ∀ x ∈ Ω, W₁ x = W₂ x := by
  obtain ⟨hH_x, hH_p⟩ := ctrlHamMax_lipschitz hMf hLf hLr hf_cont hr_cont hf_bdd hf_lip hr_lip
  exact soner_uniqueness_bounded hΩ_comp hΩ_ne hcone hlam (by positivity) hMf hH_x hH_p hW₁ hW₂

/-- Concatenation of a viable trajectory `τ₁` on `[0, h]` with a viable trajectory `τ₂`
starting at `τ₁.x h`. -/
noncomputable def ViableTraj.concat {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (τ₁ : ViableTraj Ω f x₀) {h : ℝ} (hh : 0 ≤ h)
    (τ₂ : ViableTraj Ω f (τ₁.x h))
    {M_f : ℝ} (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f) :
    ViableTraj Ω f x₀ where
  x := fun t ↦ if t ≤ h then τ₁.x t else τ₂.x (t - h)
  α := fun t ↦ if t ≤ h then τ₁.α t else τ₂.α (t - h)
  cont_x := by
    refine ContinuousOn.if ?_ (τ₁.cont_x.mono fun t ht ↦ ht.1)
      (τ₂.cont_x.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by
          have hcl : t ∈ closure {s : ℝ | ¬ s ≤ h} := ht.2
          have : h ≤ t := by
            have hsub : {s : ℝ | ¬ s ≤ h} ⊆ Ici h := fun s hs ↦ le_of_lt (not_le.mp hs)
            exact isClosed_Ici.closure_subset_iff.mpr hsub hcl
          exact sub_nonneg.mpr this)
    intro t ht
    have h1 : t ∈ frontier (Iic h) := by
      have : {s : ℝ | s ≤ h} = Iic h := rfl
      simpa only [this] using ht.2
    have hteq : t = h := by
      have hle : t ≤ h := isClosed_Iic.closure_subset_iff.mpr Subset.rfl h1.1
      have hge : h ≤ t := by
        have hsub : (Iic h)ᶜ ⊆ Ici h := fun s hs ↦ le_of_lt (not_le.mp hs)
        exact isClosed_Ici.closure_subset_iff.mpr hsub
          (by have h1' : t ∈ frontier (Iic h)ᶜ := by rwa [frontier_compl]
              exact h1'.1)
      exact le_antisymm hle hge
    subst hteq; simp only [sub_self, τ₂.init]
  meas_f := by
    have hsplit : (volume.restrict (Ici (0 : ℝ))) =
        volume.restrict (Icc 0 h) + volume.restrict (Ioi h) := by
      rw [← Measure.restrict_union (Iic_disjoint_Ioi le_rfl |>.mono_left Icc_subset_Iic_self)
        measurableSet_Ioi,
        Icc_union_Ioi_eq_Ici hh]
    rw [hsplit]
    refine AEStronglyMeasurable.add_measure ?_ ?_
    · refine (τ₁.meas_f.mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hle : t ≤ h := ht.2
      change f (τ₁.x t) (τ₁.α t) = f (if t ≤ h then τ₁.x t else τ₂.x (t - h))
        (if t ≤ h then τ₁.α t else τ₂.α (t - h))
      simp only [hle, ↓reduceIte]
    · have hqmp : Measure.QuasiMeasurePreserving (fun t : ℝ ↦ t - h)
          (volume.restrict (Ioi h)) (volume.restrict (Ici 0)) := by
        have hmp := measurePreserving_sub_right volume h
        refine ⟨measurable_sub_const h, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
        rw [Measure.map_apply (measurable_sub_const h) hs,
          Measure.restrict_apply (hs.preimage (measurable_sub_const h))]
        rw [Measure.restrict_apply hs] at hzero
        have hsub : (fun t : ℝ ↦ t - h) ⁻¹' s ∩ Ioi h ⊆ (fun t : ℝ ↦ t - h) ⁻¹' (s ∩ Ici 0) :=
          fun t ⟨h1, h2⟩ ↦ ⟨h1, by change h < t at h2; change 0 ≤ t - h; linarith⟩
        exact measure_mono_null hsub
          ((hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet).symm ▸ hzero)
      refine (τ₂.meas_f.comp_quasiMeasurePreserving hqmp).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnt : ¬ t ≤ h := not_le.mpr ht
      simp only [hnt, ↓reduceIte]; rfl
  meas_α := fun l hl ↦ by
    have hsplit : (volume.restrict (Ici (0 : ℝ))) =
        volume.restrict (Icc 0 h) + volume.restrict (Ioi h) := by
      rw [← Measure.restrict_union (Iic_disjoint_Ioi le_rfl |>.mono_left Icc_subset_Iic_self)
        measurableSet_Ioi,
        Icc_union_Ioi_eq_Ici hh]
    rw [hsplit]
    refine AEStronglyMeasurable.add_measure ?_ ?_
    · refine ((τ₁.meas_α l hl).mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hle : t ≤ h := ht.2
      change l (τ₁.x t) (τ₁.α t) = l (if t ≤ h then τ₁.x t else τ₂.x (t - h))
        (if t ≤ h then τ₁.α t else τ₂.α (t - h))
      simp only [hle, ↓reduceIte]
    · have hqmp : Measure.QuasiMeasurePreserving (fun t : ℝ ↦ t - h)
          (volume.restrict (Ioi h)) (volume.restrict (Ici 0)) := by
        have hmp := measurePreserving_sub_right volume h
        refine ⟨measurable_sub_const h, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
        rw [Measure.map_apply (measurable_sub_const h) hs,
          Measure.restrict_apply (hs.preimage (measurable_sub_const h))]
        rw [Measure.restrict_apply hs] at hzero
        have hsub : (fun t : ℝ ↦ t - h) ⁻¹' s ∩ Ioi h ⊆ (fun t : ℝ ↦ t - h) ⁻¹' (s ∩ Ici 0) :=
          fun t ⟨h1, h2⟩ ↦ ⟨h1, by change h < t at h2; change 0 ≤ t - h; linarith⟩
        exact measure_mono_null hsub
          ((hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet).symm ▸ hzero)
      refine ((τ₂.meas_α l hl).comp_quasiMeasurePreserving hqmp).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnt : ¬ t ≤ h := not_le.mpr ht
      simp only [hnt, ↓reduceIte]; rfl
  init := by simp [hh, τ₁.init]
  ode := fun t ht ↦ by
    by_cases hth : t ≤ h
    · simp only [hth, ↓reduceIte]
      rw [τ₁.ode t ht]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have : s ≤ h := hs.2.trans hth
      simp only [this, ↓reduceIte]
    · push Not at hth
      simp only [not_le.mpr hth, ↓reduceIte]
      have hunion : Ioc (0 : ℝ) t = Ioc 0 h ∪ Ioc h t :=
        (Ioc_union_Ioc_eq_Ioc hh hth.le).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioc h t) := Ioc_disjoint_Ioc_of_le le_rfl
      have h1_int : IntegrableOn (fun s ↦ f (τ₁.x s) (τ₁.α s)) (Ioc 0 h) volume :=
        (integrableOn_const (C := M_f) (by exact measure_Ioc_lt_top.ne)).mono'
          (τ₁.meas_f.mono_measure (Measure.restrict_mono (fun s hs ↦ hs.1.le) le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact (norm_le_hjNorm _).trans (hf_bdd _ (τ₁.viable s hs.1.le) _))
      have h2_int : IntegrableOn (fun s ↦ f (τ₂.x (s - h)) (τ₂.α (s - h))) (Ioc h t) volume := by
        have hqmp : Measure.QuasiMeasurePreserving (fun s : ℝ ↦ s - h)
            (volume.restrict (Ioc h t)) (volume.restrict (Ici 0)) := by
          have hmp := measurePreserving_sub_right volume h
          refine ⟨measurable_sub_const h, Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_⟩
          rw [Measure.map_apply (measurable_sub_const h) hs,
            Measure.restrict_apply (hs.preimage (measurable_sub_const h))]
          rw [Measure.restrict_apply hs] at hz
          have hsub : (fun u : ℝ ↦ u - h) ⁻¹' s ∩ Ioc h t ⊆
              (fun u : ℝ ↦ u - h) ⁻¹' (s ∩ Ici 0) :=
            fun u ⟨a, b⟩ ↦ ⟨a, by change 0 ≤ u - h; linarith [b.1]⟩
          exact measure_mono_null hsub
            ((hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet).symm ▸ hz)
        refine (integrableOn_const (C := M_f) (by exact measure_Ioc_lt_top.ne)).mono'
          (τ₂.meas_f.comp_quasiMeasurePreserving hqmp) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (norm_le_hjNorm _).trans (hf_bdd _ (τ₂.viable (s - h) (by linarith [hs.1])) _)
      have hleft : ∫ s in Ioc 0 h,
            f (if s ≤ h then τ₁.x s else τ₂.x (s - h))
              (if s ≤ h then τ₁.α s else τ₂.α (s - h)) ∂volume =
          ∫ s in Ioc 0 h, f (τ₁.x s) (τ₁.α s) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [hs.2, ↓reduceIte]
      have hright : ∫ s in Ioc h t,
            f (if s ≤ h then τ₁.x s else τ₂.x (s - h))
              (if s ≤ h then τ₁.α s else τ₂.α (s - h)) ∂volume =
          ∫ s in Ioc 0 (t - h), f (τ₂.x s) (τ₂.α s) ∂volume := by
        have hcongr : ∫ s in Ioc h t,
              f (if s ≤ h then τ₁.x s else τ₂.x (s - h))
                (if s ≤ h then τ₁.α s else τ₂.α (s - h)) ∂volume =
            ∫ s in Ioc h t, f (τ₂.x (s - h)) (τ₂.α (s - h)) ∂volume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            simp only [not_le.mpr hs.1, ↓reduceIte]
        rw [hcongr]
        have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun s ↦ (Ioc h t).indicator (fun u ↦ f (τ₂.x (u - h)) (τ₂.α (u - h))) s) h
        have hind : (fun s : ℝ ↦ (Ioc h t).indicator
              (fun u ↦ f (τ₂.x (u - h)) (τ₂.α (u - h))) (s + h)) =
            (Ioc 0 (t - h)).indicator (fun s ↦ f (τ₂.x s) (τ₂.α s)) := by
          ext s; by_cases hs : s ∈ Ioc 0 (t - h)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
              (show s + h ∈ Ioc h t from ⟨by linarith [hs.1], by linarith [hs.2]⟩),
              add_sub_cancel_right]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
              (show s + h ∉ Ioc h t from fun ⟨a, b⟩ ↦ hs ⟨by linarith, by linarith⟩)]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
          ← this, hind]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (h1_int.congr_fun (fun s hs ↦ by simp only [hs.2, ↓reduceIte]) measurableSet_Ioc)
        (h2_int.congr_fun (fun s hs ↦ by simp only [not_le.mpr hs.1, ↓reduceIte])
          measurableSet_Ioc),
        hleft, hright, ← add_assoc, ← τ₁.ode h hh, τ₂.ode (t - h) (by linarith)]
  viable := fun t ht ↦ by
    by_cases hth : t ≤ h
    · simp only [hth, ↓reduceIte]; exact τ₁.viable t ht
    · simp only [hth, ↓reduceIte]; exact τ₂.viable (t - h) (by linarith)

/-- **Subsolution Property of `ctrlValue` on ALL of `Ω` (including `∂Ω`):**
from the reward-splitting identity and uniform continuity of `f` and `r`,
`ctrlValue Ω f r lam` satisfies `IsConstrainedSubsol` on `closure Ω`
of `λ W + ctrlHamMax f r x (DW) = 0`!
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.2, constrained subsolution via DPP"
  (relation := adapted), nolint unusedArguments]
theorem ctrlValue_isConstrainedSubsol [CompactSpace A] [Nonempty A]
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {lam M_f M_r : ℝ}
    (hΩ_closed : IsClosed Ω) (hlam : 0 < lam) (hMf : 0 ≤ M_f) (hMr : 0 ≤ M_r)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x)) :
    IsConstrainedSubsol Ω (fun x s q ↦ lam * s + ctrlHamMax f r x q)
      (ctrlValue Ω f r lam) := by
  intro x₀ hx₀ φ q hφ hmax
  rw [hΩ_closed.closure_eq] at hx₀
  set W := ctrlValue Ω f r lam
  have hbdd_W : ∀ x ∈ Ω, BddAbove (trajReward r lam '' (univ : Set (ViableTraj Ω f x))) :=
    fun x _ ↦ ⟨M_r / lam, by
      rintro _ ⟨τ, _, rfl⟩
      exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ)⟩
  have hW_abs : |W x₀| ≤ M_r / lam := by
    obtain ⟨τ₀⟩ := hviable x₀ hx₀
    have hlo : -(M_r / lam) ≤ W x₀ :=
      ((abs_le.mp (abs_trajReward_le hlam hMr hr_cont hr_bdd τ₀)).1).trans
        (le_csSup (hbdd_W x₀ hx₀) ⟨τ₀, mem_univ _, rfl⟩)
    have hhi : W x₀ ≤ M_r / lam := csSup_le ⟨_, τ₀, mem_univ _, rfl⟩ (by
      rintro _ ⟨τ, _, rfl⟩
      exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ))
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- For any `ε > 0`, show `lam * W x₀ + ctrlHamMax f r x₀ q ≤ 2 * ε`.
  suffices hε_all : ∀ ε > 0, lam * W x₀ + ctrlHamMax f r x₀ q ≤ 2 * ε by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]; linarith [hε_all (δ / 2) (by positivity)]
  intro ε hε
  obtain ⟨ρ₁, hρ₁, hmax_ball⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  obtain ⟨ρ₂, hρ₂, hφ_o⟩ := Metric.mem_nhds_iff.mp
    (hφ.isLittleO.bound (by positivity : 0 < ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1))))
  let K_x : Set (Fin d → ℝ) := Metric.closedBall x₀ 1
  have hK_prod : IsCompact (K_x ×ˢ (univ : Set A)) := (isCompact_closedBall _ _).prod isCompact_univ
  have hf_uc := hK_prod.uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hr_uc := hK_prod.uniformContinuousOn_of_continuous hr_cont.continuousOn
  obtain ⟨δ_f, hδf, hf_mod⟩ := Metric.uniformContinuousOn_iff.mp hf_uc
    (ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1))) (by have := hjNorm_nonneg q; positivity)
  obtain ⟨δ_r, hδr, hr_mod⟩ := Metric.uniformContinuousOn_iff.mp hr_uc
    (ε / 4) (by positivity)
  let ρ := min (min (min ρ₁ ρ₂) 1) (min δ_f δ_r)
  have hρ : 0 < ρ := by positivity
  let M_tot := M_r + M_f * hjNorm q + lam * (M_r / lam) + 1
  have hMtot : 0 < M_tot := by have := hjNorm_nonneg q; positivity
  let h := min (ρ / (2 * (Real.sqrt (d : ℝ) * M_f + 1)))
    (min (1 / (lam + 1)) (ε / (4 * (lam * M_tot + 1))))
  have hh : 0 < h := by positivity
  have hlh_le1 : lam * h ≤ 1 := by
    have h1 : h ≤ 1 / (lam + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < lam + 1)).mp h1
    nlinarith only [hmul, hh]
  have hne_im : (trajReward r lam '' (univ : Set (ViableTraj Ω f x₀))).Nonempty := by
    obtain ⟨τ⟩ := hviable x₀ hx₀; exact ⟨_, τ, mem_univ _, rfl⟩
  obtain ⟨_, ⟨τ, _, rfl⟩, hτ_opt⟩ := exists_lt_of_lt_csSup hne_im
    (show W x₀ - ε * h / 4 < W x₀ by linarith [mul_pos hε hh])
  have hf_int_s : ∀ s ∈ Icc (0 : ℝ) h,
      IntegrableOn (fun u ↦ f (τ.x u) (τ.α u)) (Ioc 0 s) volume := fun s _ ↦
    (integrableOn_const (C := M_f) (by exact measure_Ioc_lt_top.ne)).mono'
      (τ.meas_f.mono_measure (Measure.restrict_mono (fun s hs ↦ hs.1.le) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact (norm_le_hjNorm _).trans (hf_bdd _ (τ.viable u hu.1.le) _))
  have hdist_s : ∀ s ∈ Icc (0 : ℝ) h, hjNorm (τ.x s - x₀) ≤ Real.sqrt (d : ℝ) * M_f * s :=
    fun s hs ↦ by
      rw [τ.ode s hs.1, add_sub_cancel_left]
      have h1 : ‖∫ u in Ioc 0 s, f (τ.x u) (τ.α u) ∂volume‖ ≤ M_f * s :=
        calc ‖∫ u in Ioc 0 s, f (τ.x u) (τ.α u) ∂volume‖
            ≤ ∫ u in Ioc 0 s, ‖f (τ.x u) (τ.α u)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ _u in Ioc 0 s, M_f ∂volume :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrableOn_const (by exact measure_Ioc_lt_top.ne))
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                    exact (norm_le_hjNorm _).trans (hf_bdd _ (τ.viable u hu.1.le) _))
          _ = M_f * s := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hs.1, smul_eq_mul, mul_comm]
      exact (hjNorm_le_sqrt_d_mul_norm _).trans
        ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hdist_lt_ρ : ∀ s ∈ Icc (0 : ℝ) h, hjNorm (τ.x s - x₀) < ρ := fun s hs ↦ by
    have h1 := hdist_s s hs
    have h2 : Real.sqrt (d : ℝ) * M_f * s ≤ Real.sqrt (d : ℝ) * M_f * h :=
      mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have hh_le : h ≤ ρ / (2 * (Real.sqrt (d : ℝ) * M_f + 1)) := min_le_left _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (Real.sqrt (d : ℝ) * M_f + 1))).mp hh_le
    have h3 : Real.sqrt (d : ℝ) * M_f * h ≤ (Real.sqrt (d : ℝ) * M_f + 1) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh.le
    linarith only [h1, h2, h3, hmul, hρ]
  have hW_split := trajReward_eq_split hlam hMr hf_cont hr_cont hf_bdd hr_bdd τ hh.le
  have hshift_le : trajReward r lam (τ.shift hh.le hf_cont hf_bdd) ≤ W (τ.x h) :=
    le_csSup (hbdd_W _ (τ.viable h hh.le)) ⟨τ.shift hh.le hf_cont hf_bdd, mem_univ _, rfl⟩
  have hxh_lt := hdist_lt_ρ h ⟨hh.le, le_rfl⟩
  have hW_diff : W (τ.x h) - W x₀ ≤ φ (τ.x h) - φ x₀ := by
    have hmem : τ.x h ∈ Metric.ball x₀ ρ₁ ∩ Ω :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm]
          exact ((norm_le_hjNorm _).trans_lt hxh_lt).trans_le
            (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)),
       τ.viable h hh.le⟩
    have := hmax_ball hmem; change W (τ.x h) - φ (τ.x h) ≤ W x₀ - φ x₀ at this
    linarith only [this]
  have hφ_err : φ (τ.x h) - φ x₀ ≤ dotCLM q (τ.x h - x₀) + ε * h / 4 := by
    have hmem2 : τ.x h ∈ Metric.ball x₀ ρ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((norm_le_hjNorm _).trans_lt hxh_lt).trans_le
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have h1 := ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hφ_o hmem2)).trans
      (mul_le_mul_of_nonneg_left (norm_le_hjNorm _)
        (by positivity : 0 ≤ ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1))))
    have h2 : hjNorm (τ.x h - x₀) ≤ Real.sqrt (d : ℝ) * M_f * h := hdist_s h ⟨hh.le, le_rfl⟩
    have h3 : ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * (Real.sqrt (d : ℝ) * M_f * h) ≤
        ε * h / 4 := by
      have hfr : Real.sqrt (d : ℝ) * M_f / (Real.sqrt (d : ℝ) * M_f + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * (Real.sqrt (d : ℝ) * M_f * h)
          = (ε * h / 4) * (Real.sqrt (d : ℝ) * M_f / (Real.sqrt (d : ℝ) * M_f + 1)) := by
              have hd_pos : Real.sqrt (d : ℝ) * M_f + 1 ≠ 0 := by positivity
              field_simp [hd_pos]
        _ ≤ (ε * h / 4) * 1 := mul_le_mul_of_nonneg_left hfr (by positivity)
        _ = ε * h / 4 := mul_one _
    have h1' : φ (τ.x h) - φ x₀ - dotCLM q (τ.x h - x₀) ≤
        ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * hjNorm (τ.x h - x₀) := h1
    have h2' := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)))
    linarith only [h1', h2', h3]
  have hdot_int : dotCLM q (τ.x h - x₀) =
      ∫ s in Ioc 0 h, dotProduct (f (τ.x s) (τ.α s)) q ∂volume := by
    rw [τ.ode h hh.le, add_sub_cancel_left]
    have hcomm := (dotCLM q).integral_comp_comm (hf_int_s h ⟨hh.le, le_rfl⟩)
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [dotCLM_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- Bound integrand pointwise using uniform continuity of `f, r` and `e^{-lam s} ≈ 1`!
  have hpt : ∀ s ∈ Ioc (0 : ℝ) h,
      Real.exp (-lam * s) * r (τ.x s) (τ.α s) +
        Real.exp (-lam * h) * dotProduct (f (τ.x s) (τ.α s)) q ≤
      -ctrlHamMax f r x₀ q + ε / 2 + lam * h * (M_r + M_f * hjNorm q) := fun s hs ↦ by
    have hsd : hjNorm (τ.x s - x₀) < ρ := hdist_lt_ρ s ⟨hs.1.le, hs.2⟩
    have hxs_K : τ.x s ∈ K_x := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((norm_le_hjNorm _).trans_lt hsd).le.trans
        ((min_le_left _ _).trans (min_le_right _ _))
    have hx₀_K : x₀ ∈ K_x := Metric.mem_closedBall_self zero_le_one
    have hdist_p : ∀ {δ_t : ℝ}, ρ ≤ δ_t → dist (τ.x s, τ.α s) (x₀, τ.α s) < δ_t :=
      fun hρδ ↦ by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact ((norm_le_hjNorm _).trans_lt hsd).trans_le hρδ
    have hr_close : r (τ.x s) (τ.α s) - r x₀ (τ.α s) ≤ ε / 4 := by
      have := hr_mod (τ.x s, τ.α s) ⟨hxs_K, mem_univ _⟩ (x₀, τ.α s) ⟨hx₀_K, mem_univ _⟩
        (hdist_p ((min_le_right _ _).trans (min_le_right _ _)))
      exact (le_abs_self _).trans (by simpa [Real.dist_eq] using this.le)
    have hf_close : dotProduct (f (τ.x s) (τ.α s)) q - dotProduct (f x₀ (τ.α s)) q ≤ ε / 4 := by
      have hd : hjNorm (f (τ.x s) (τ.α s) - f x₀ (τ.α s)) ≤
          ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) := by
        have := hf_mod (τ.x s, τ.α s) ⟨hxs_K, mem_univ _⟩ (x₀, τ.α s) ⟨hx₀_K, mem_univ _⟩
          (hdist_p ((min_le_right _ _).trans (min_le_left _ _)))
        rw [dist_eq_norm] at this
        exact (hjNorm_le_sqrt_d_mul_norm _).trans
          ((mul_le_mul_of_nonneg_left this.le (Real.sqrt_nonneg (d : ℝ))).trans_eq
            (mul_comm _ _))
      have h1 : dotProduct (f (τ.x s) (τ.α s)) q - dotProduct (f x₀ (τ.α s)) q =
          dotProduct (f (τ.x s) (τ.α s) - f x₀ (τ.α s)) q := by
        simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [h1]
      have h2 := (le_abs_self _).trans
        (abs_dotProduct_le_hjNorm (f (τ.x s) (τ.α s) - f x₀ (τ.α s)) q)
      have h3 := mul_le_mul_of_nonneg_right hd (hjNorm_nonneg q)
      have h4 : ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) * hjNorm q ≤
          ε / 4 := by
        have hfr : Real.sqrt (d : ℝ) * hjNorm q / (Real.sqrt (d : ℝ) * hjNorm q + 1) ≤ 1 :=
          (div_le_one (by have := hjNorm_nonneg q; positivity)).mpr (by linarith)
        calc ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) * hjNorm q
            = (ε / 4) * (Real.sqrt (d : ℝ) * hjNorm q / (Real.sqrt (d : ℝ) * hjNorm q + 1)) := by
                have hd_pos : Real.sqrt (d : ℝ) * hjNorm q + 1 ≠ 0 := by
                  have := hjNorm_nonneg q; positivity
                field_simp [hd_pos]
          _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hfr (by positivity)
          _ = ε / 4 := mul_one _
      exact h2.trans (h3.trans h4)
    have hbdd_H : BddBelow ((fun a : A ↦ -dotProduct (f x₀ a) q - r x₀ a) '' univ) :=
      (isCompact_univ.image (Continuous.sub
        (Continuous.neg (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp (hf_cont.comp (continuous_const.prodMk continuous_id)))
            |>.mul continuous_const))
        (hr_cont.comp (continuous_const.prodMk continuous_id)))).bddBelow
    have hH_le : r x₀ (τ.α s) + dotProduct (f x₀ (τ.α s)) q ≤ -ctrlHamMax f r x₀ q := by
      have := csInf_le hbdd_H ⟨τ.α s, mem_univ _, rfl⟩
      dsimp only [ctrlHamMax]; linarith only [this]
    have he_s : 1 - Real.exp (-lam * s) ≤ lam * h := by
      have h1 := Real.add_one_le_exp (-lam * s)
      nlinarith only [h1, hlam, hs.2]
    have he_h : 1 - Real.exp (-lam * h) ≤ lam * h := by
      have h1 := Real.add_one_le_exp (-lam * h)
      linarith only [h1]
    have hr_e : Real.exp (-lam * s) * r (τ.x s) (τ.α s) ≤
        r (τ.x s) (τ.α s) + lam * h * M_r := by
      have h1 : (Real.exp (-lam * s) - 1) * r (τ.x s) (τ.α s) ≤
          (1 - Real.exp (-lam * s)) * M_r := by
        have hneg : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hs.1])
        have ha := (abs_le.mp (hr_bdd (τ.x s) (τ.viable s hs.1.le) (τ.α s))).1
        nlinarith only [hneg, ha]
      have h2 := mul_le_mul_of_nonneg_right he_s hMr
      linarith only [h1, h2]
    have hf_e : Real.exp (-lam * h) * dotProduct (f (τ.x s) (τ.α s)) q ≤
        dotProduct (f (τ.x s) (τ.α s)) q + lam * h * (M_f * hjNorm q) := by
      have hneg : Real.exp (-lam * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hh])
      have hfn : |dotProduct (f (τ.x s) (τ.α s)) q| ≤ M_f * hjNorm q :=
        (abs_dotProduct_le_hjNorm _ q).trans
          (mul_le_mul_of_nonneg_right (hf_bdd _ (τ.viable s hs.1.le) _) (hjNorm_nonneg q))
      have h1 : (Real.exp (-lam * h) - 1) * dotProduct (f (τ.x s) (τ.α s)) q ≤
          (1 - Real.exp (-lam * h)) * (M_f * hjNorm q) := by
        nlinarith only [hneg, (abs_le.mp hfn).1]
      have h2 := mul_le_mul_of_nonneg_right he_h
        (by have := hjNorm_nonneg q; positivity : 0 ≤ M_f * hjNorm q)
      linarith only [h1, h2]
    linarith only [hr_e, hf_e, hr_close, hf_close, hH_le]
  -- Integrate `hpt` over `Ioc 0 h`!
  have hint_LHS1 : IntegrableOn (fun s ↦ Real.exp (-lam * s) * r (τ.x s) (τ.α s))
      (Ioc 0 h) volume :=
    IntegrableOn.mono_set (integrable_discounted_reward hlam hMr hr_cont hr_bdd τ)
      (fun s hs ↦ hs.1.le)
  have hint_LHS2 : IntegrableOn (fun s ↦ Real.exp (-lam * h) *
      dotProduct (f (τ.x s) (τ.α s)) q) (Ioc 0 h) volume :=
    (((dotCLM q).integrable_comp (hf_int_s h ⟨hh.le, le_rfl⟩)).const_mul _).congr
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [dotCLM_apply, dotProduct]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hint_bound : (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
      Real.exp (-lam * h) * dotCLM q (τ.x h - x₀) ≤
      h * (-ctrlHamMax f r x₀ q + ε / 2 + lam * h * (M_r + M_f * hjNorm q)) := by
    rw [hdot_int, ← integral_const_mul, ← integral_add hint_LHS1 hint_LHS2]
    refine (integral_mono_ae (hint_LHS1.add hint_LHS2)
      (integrableOn_const (C := -ctrlHamMax f r x₀ q + ε / 2 +
        lam * h * (M_r + M_f * hjNorm q)) (by exact measure_Ioc_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hpt s hs)).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  -- Lower bound `(1 - e^{-lam h}) * W x₀ ≥ lam * h * W x₀ - (lam * h)² * (M_r / lam)`.
  have hexp_quad : Real.exp (-lam * h) ≤ 1 - lam * h + (lam * h) ^ 2 := by
    have h1 := Real.add_one_le_exp (lam * h)
    have hpos : 0 < Real.exp (lam * h) := Real.exp_pos _
    have hmul : Real.exp (-lam * h) * Real.exp (lam * h) = 1 := by
      rw [← Real.exp_add]; simp
    have : Real.exp (-lam * h) * (1 + lam * h) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * h)).le
      linarith only [this, hmul]
    have hsq : 0 ≤ (lam * h) ^ 2 := sq_nonneg _
    have h2 : 1 - (lam * h) ^ 2 = (1 - lam * h) * (1 + lam * h) := by ring
    have h3 : Real.exp (-lam * h) ≤ 1 - lam * h + (lam * h) ^ 2 := by
      have hmul2 : (1 - lam * h + (lam * h) ^ 2) * (1 + lam * h) = 1 + (lam * h) ^ 3 := by
        ring
      have hcube : 0 ≤ (lam * h) ^ 3 := by positivity
      have h1p : 0 < 1 + lam * h := by positivity
      exact le_of_mul_le_mul_right (by linarith only [this, hmul2, hcube]) h1p
    exact h3
  have h1_sub_e : lam * h * W x₀ - (lam * h) ^ 2 * (M_r / lam) ≤
      (1 - Real.exp (-lam * h)) * W x₀ := by
    have hdiff : lam * h - (1 - Real.exp (-lam * h)) ≤ (lam * h) ^ 2 := by linarith only [hexp_quad]
    have hnonneg : 0 ≤ lam * h - (1 - Real.exp (-lam * h)) := by
      have := Real.add_one_le_exp (-lam * h); linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hW_abs).2 hnonneg
    have h2 := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ M_r / lam)
    linarith only [h1, h2]
  have he_le1 : Real.exp (-lam * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hh])
  have hstep : lam * h * W x₀ - (lam * h) ^ 2 * (M_r / lam) ≤
      h * (-ctrlHamMax f r x₀ q + ε / 2 + lam * h * (M_r + M_f * hjNorm q)) +
        ε * h / 2 := by
    have hcomp := mul_le_mul_of_nonneg_left (hW_diff.trans hφ_err) (Real.exp_pos (-lam * h)).le
    have hcomb1 : (1 - Real.exp (-lam * h)) * W x₀ ≤
        (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * h) * dotCLM q (τ.x h - x₀) +
        (1 + Real.exp (-lam * h)) * (ε * h / 4) := by
      have hd1 : (1 - Real.exp (-lam * h)) * W x₀ = W x₀ - Real.exp (-lam * h) * W x₀ := by ring
      have hd2 : (1 + Real.exp (-lam * h)) * (ε * h / 4) =
          ε * h / 4 + Real.exp (-lam * h) * (ε * h / 4) := by ring
      have hsh := mul_le_mul_of_nonneg_left hshift_le (Real.exp_pos (-lam * h)).le
      have hd3 : Real.exp (-lam * h) * (W (τ.x h) - W x₀) =
          Real.exp (-lam * h) * W (τ.x h) - Real.exp (-lam * h) * W x₀ := by ring
      have hd4 : Real.exp (-lam * h) * (dotCLM q (τ.x h - x₀) + ε * h / 4) =
          Real.exp (-lam * h) * dotCLM q (τ.x h - x₀) +
          Real.exp (-lam * h) * (ε * h / 4) := by ring
      linarith only [hτ_opt, hW_split, hsh, hcomp, hd1, hd2, hd3, hd4]
    have he_eps : (1 + Real.exp (-lam * h)) * (ε * h / 4) ≤ ε * h / 2 := by
      nlinarith only [he_le1, mul_pos hε hh]
    linarith only [h1_sub_e, hcomb1, hint_bound, he_eps]
  have hdiv : lam * W x₀ + ctrlHamMax f r x₀ q ≤ ε + lam * h * M_tot := by
    have hmul : h * (lam * W x₀ + ctrlHamMax f r x₀ q) ≤ h * (ε + lam * h * M_tot) := by
      have htot_eq : M_r + M_f * hjNorm q + lam * (M_r / lam) ≤ M_tot := by
        dsimp [M_tot]; linarith
      have ht := mul_le_mul_of_nonneg_left htot_eq (by positivity : 0 ≤ lam * h ^ 2)
      have heq1 : lam * h ^ 2 * (M_r + M_f * hjNorm q + lam * (M_r / lam)) =
          h * (lam * h * (M_r + M_f * hjNorm q)) + (lam * h) ^ 2 * (M_r / lam) := by ring
      have heq2 : lam * h ^ 2 * M_tot = h * (lam * h * M_tot) := by ring
      have hdL : h * (lam * W x₀ + ctrlHamMax f r x₀ q) =
          lam * h * W x₀ + h * ctrlHamMax f r x₀ q := by ring
      have hdR : h * (-ctrlHamMax f r x₀ q + ε / 2 + lam * h * (M_r + M_f * hjNorm q)) =
          -h * ctrlHamMax f r x₀ q + ε * h / 2 +
          h * (lam * h * (M_r + M_f * hjNorm q)) := by ring
      have hdM : h * (ε + lam * h * M_tot) = ε * h + h * (lam * h * M_tot) := by ring
      linarith only [hstep, ht, heq1, heq2, hdL, hdR, hdM]
    exact le_of_mul_le_mul_left hmul hh
  have hlam_h_tot : lam * h * M_tot ≤ ε := by
    have h1 : h ≤ ε / (4 * (lam * M_tot + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (lam * M_tot + 1))).mp h1
    have h2 : lam * h * M_tot ≤ h * (lam * M_tot + 1) := by
      calc lam * h * M_tot = h * (lam * M_tot) := by ring
        _ ≤ h * (lam * M_tot + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    have h3 : h * (lam * M_tot + 1) ≤ h * (4 * (lam * M_tot + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hlam hMtot]) hh.le
    linarith only [hmul, h2, h3]
  linarith only [hdiv, hlam_h_tot]

/-- **Reward bound along `ViableTraj.concat`.** -/
theorem trajReward_concat {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {r : (Fin d → ℝ) → A → ℝ}
    {lam M_r M_f : ℝ} (hlam : 0 < lam) (hMr : 0 ≤ M_r)
    (hf_cont : Continuous (Function.uncurry f)) (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    {x₀ : Fin d → ℝ} (τ₁ : ViableTraj Ω f x₀) {h : ℝ} (hh : 0 ≤ h)
    (τ₂ : ViableTraj Ω f (τ₁.x h)) :
    trajReward r lam (τ₁.concat hh τ₂ hf_bdd) =
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ₁.x s) (τ₁.α s) ∂volume) +
      Real.exp (-lam * h) * trajReward r lam τ₂ := by
  have hsplit := trajReward_eq_split hlam hMr hf_cont hr_cont hf_bdd hr_bdd
    (τ₁.concat hh τ₂ hf_bdd) hh
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ (congrArg (Real.exp (-lam * h) * ·) ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [ViableTraj.concat, hs.2, ↓reduceIte]
  · unfold trajReward
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hgt : ¬ s + h ≤ h := by change 0 < s at hs; linarith
    simp only [ViableTraj.shift, ViableTraj.concat, hgt, ↓reduceIte, add_sub_cancel_right]

/-- **Unconditional Dynamic Programming Principle** (`state_constrained_dpp`, no `hconcat`!):
for every `x₀ ∈ Ω` and every `h ≥ 0`,
`W(x₀) = sup_{τ viable from x₀} (∫₀^h e^{-λ s} r(x(s), α(s)) ds + e^{-λ h} W(x(h)))`.
Both inequalities are proved genuinely using `ViableTraj.shift` and `ViableTraj.concat`.
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Section 5, state-constrained DPP"
  (relation := adapted)]
theorem state_constrained_dpp {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → A → (Fin d → ℝ)} {r : (Fin d → ℝ) → A → ℝ}
    {lam M_r M_f : ℝ} (hlam : 0 < lam) (hMr : 0 ≤ M_r)
    (hf_cont : Continuous (Function.uncurry f)) (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x))
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ Ω) {h : ℝ} (hh : 0 ≤ h) :
    ctrlValue Ω f r lam x₀ =
      sSup ((fun τ : ViableTraj Ω f x₀ ↦
        (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * h) * ctrlValue Ω f r lam (τ.x h)) '' univ) := by
  have hbdd_W : ∀ x ∈ Ω, BddAbove (trajReward r lam '' (univ : Set (ViableTraj Ω f x))) :=
    fun x _ ↦ ⟨M_r / lam, by
      rintro _ ⟨τ, _, rfl⟩
      exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ)⟩
  have hconcat : ∀ τ₁ : ViableTraj Ω f x₀,
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ₁.x s) (τ₁.α s) ∂volume) +
      Real.exp (-lam * h) * ctrlValue Ω f r lam (τ₁.x h) ≤ ctrlValue Ω f r lam x₀ := fun τ₁ ↦ by
    have hpos : 0 < Real.exp (-lam * h) := Real.exp_pos _
    have h1 : ctrlValue Ω f r lam (τ₁.x h) ≤
        (ctrlValue Ω f r lam x₀ -
          ∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ₁.x s) (τ₁.α s) ∂volume) /
          Real.exp (-lam * h) := by
      refine csSup_le (by obtain ⟨τ₂⟩ := hviable _ (τ₁.viable h hh); exact ⟨_, τ₂, mem_univ _, rfl⟩)
        ?_
      rintro _ ⟨τ₂, _, rfl⟩
      rw [le_div_iff₀' hpos]
      have hsp := trajReward_concat hlam hMr hf_cont hr_cont hf_bdd hr_bdd τ₁ hh τ₂
      have hle : trajReward r lam (τ₁.concat hh τ₂ hf_bdd) ≤ ctrlValue Ω f r lam x₀ :=
        le_csSup (hbdd_W x₀ hx₀) ⟨τ₁.concat hh τ₂ hf_bdd, mem_univ _, rfl⟩
      linarith only [hsp, hle]
    have hmul := (le_div_iff₀' hpos).mp h1
    linarith only [hmul]
  have hle_rhs : ∀ τ : ViableTraj Ω f x₀,
      trajReward r lam τ ≤
        (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * h) * ctrlValue Ω f r lam (τ.x h) := fun τ ↦ by
    rw [trajReward_eq_split hlam hMr hf_cont hr_cont hf_bdd hr_bdd τ hh]
    have hshift_le : trajReward r lam (τ.shift hh hf_cont hf_bdd) ≤
        ctrlValue Ω f r lam (τ.x h) :=
      le_csSup (hbdd_W _ (τ.viable h hh)) ⟨τ.shift hh hf_cont hf_bdd, mem_univ _, rfl⟩
    linarith [mul_le_mul_of_nonneg_left hshift_le (Real.exp_pos (-lam * h)).le]
  have hbdd_rhs : BddAbove ((fun τ : ViableTraj Ω f x₀ ↦
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
      Real.exp (-lam * h) * ctrlValue Ω f r lam (τ.x h)) '' univ) :=
    ⟨ctrlValue Ω f r lam x₀, by rintro _ ⟨τ, _, rfl⟩; exact hconcat τ⟩
  refine le_antisymm ?_ (csSup_le (by
      obtain ⟨τ⟩ := hviable x₀ hx₀; exact ⟨_, τ, mem_univ τ, rfl⟩)
    (by rintro _ ⟨τ, _, rfl⟩; exact hconcat τ))
  refine csSup_le (by obtain ⟨τ⟩ := hviable x₀ hx₀; exact ⟨_, τ, mem_univ _, rfl⟩) ?_
  rintro _ ⟨τ, _, rfl⟩
  exact (hle_rhs τ).trans (le_csSup hbdd_rhs ⟨τ, mem_univ τ, rfl⟩)

/-- **Short-Time Constant-Control Viability via Picard–Lindelöf:**
at any interior point `x₀ ∈ interior Ω` and any control `a : A`, under boundedness and
Lipschitz continuity of `f` on `Ω` plus viability of `Ω`, there exists `h₀ > 0` and an
admissible viable trajectory `τ : ViableTraj Ω f x₀` with `τ.α s = a` for all `s ∈ [0, h₀]`. -/
theorem exists_const_control_viableTraj
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, hjNorm (f x a - f y a) ≤ L_f * hjNorm (x - y))
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x))
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ interior Ω) (a : A) :
    ∃ h₀ > 0, ∃ τ : ViableTraj Ω f x₀, ∀ s ∈ Icc 0 h₀, τ.α s = a := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hball_sub : Metric.closedBall x₀ ρ ⊆ Ω := fun y hy ↦
    interior_subset (hball (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith) hy))
  let h₀ : ℝ := ρ / (M_f + 1)
  have hh₀ : 0 < h₀ := by positivity
  let a_nn : NNReal := ⟨ρ, hρ.le⟩
  let L_nn : NNReal := ⟨M_f, hMf⟩
  let K_nn : NNReal := ⟨L_f * Real.sqrt (d : ℝ), by positivity⟩
  have hPL : IsPicardLindelof (fun (_ : ℝ) x ↦ f x a)
      (⟨0, le_rfl, hh₀.le⟩ : Icc (0 : ℝ) h₀) x₀ a_nn 0 L_nn K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      change ‖f x a - f y a‖ ≤ (L_f * Real.sqrt (d : ℝ)) * ‖x - y‖
      calc ‖f x a - f y a‖
          ≤ hjNorm (f x a - f y a) := norm_le_hjNorm _
        _ ≤ L_f * hjNorm (x - y) := hf_lip x (hball_sub hx) y (hball_sub hy) a
        _ ≤ L_f * (Real.sqrt (d : ℝ) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hLf
        _ = (L_f * Real.sqrt (d : ℝ)) * ‖x - y‖ := by ring
    · intro _ _; exact continuousOn_const
    · intro _ _ x hx
      exact (norm_le_hjNorm _).trans (hf_bdd x (hball_sub hx) a)
    · change M_f * max (h₀ - 0) (0 - 0) ≤ ρ - 0
      rw [sub_zero, sub_self, sub_zero, max_eq_left hh₀.le]
      dsimp only [h₀]
      have hpos : 0 < M_f + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith only [hρ, hMf]
  obtain ⟨γ, hγ0, hγ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ_cont : ContinuousOn γ (Icc 0 h₀) := fun t ht ↦ (hγ_deriv t ht).continuousWithinAt
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) h₀, γ t ∈ Metric.closedBall x₀ ρ := by
    intro t ht
    by_contra hout
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hout
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) h₀ | ρ < ‖γ s - x₀‖}
    have hS_ne : S.Nonempty := ⟨t, ht, hout⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let sstar := sInf S
    have hs_mem : sstar ∈ Icc (0 : ℝ) h₀ :=
      ⟨le_csInf hS_ne fun _ hs ↦ hs.1.1, csInf_le_of_le hS_bdd ⟨ht, hout⟩ ht.2⟩
    have hnorm_cont : ContinuousOn (fun s : ℝ ↦ ‖γ s - x₀‖) (Icc 0 h₀) :=
      (hγ_cont.sub continuousOn_const).norm
    have hs_ge : ρ ≤ ‖γ sstar - x₀‖ := by
      by_contra hlt; push Not at hlt
      have hopen := (hnorm_cont sstar hs_mem).eventually (gt_mem_nhds hlt)
      obtain ⟨δu, hδu, hbu⟩ := Metric.mem_nhdsWithin_iff.mp hopen
      have hle_ext : sstar + δu / 2 ≤ sInf S := by
        refine le_csInf hS_ne fun s hs ↦ ?_
        by_contra hslt; push Not at hslt
        have hge_s : sstar ≤ s := csInf_le hS_bdd hs
        have hsmem : s ∈ Metric.ball sstar δu ∩ Icc 0 h₀ :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_s)]; linarith,
           hs.1⟩
        have hbad : ‖γ s - x₀‖ < ρ := hbu hsmem
        linarith only [hbad, hs.2]
      linarith only [hle_ext, hδu]
    have hsub_le : ∀ s ∈ Icc (0 : ℝ) sstar, ‖γ s - x₀‖ ≤ ρ := by
      intro s hs
      by_cases hseq : s = sstar
      · by_contra hgt; push Not at hgt
        rw [hseq] at hgt
        have hs_pos : 0 < sstar := by
          refine lt_of_le_of_ne hs_mem.1 fun heq ↦ ?_
          rw [← heq, hγ0, sub_self, norm_zero] at hgt; linarith only [hgt, hρ]
        have hopen := (hnorm_cont sstar hs_mem).eventually (lt_mem_nhds hgt)
        obtain ⟨δu, hδu, hbu⟩ := Metric.mem_nhdsWithin_iff.mp hopen
        let s' := max 0 (sstar - δu / 2)
        have hs'_lt : s' < sstar := max_lt hs_pos (by linarith only [hδu])
        have hs'_Icc : s' ∈ Icc (0 : ℝ) h₀ := ⟨le_max_left _ _, hs'_lt.le.trans hs_mem.2⟩
        have hs'_in : s' ∈ Metric.ball sstar δu ∩ Icc 0 h₀ :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
              dsimp [s']; linarith only [le_max_right (0 : ℝ) (sstar - δu / 2), hδu], hs'_Icc⟩
        have hle_s : sstar ≤ s' := csInf_le hS_bdd ⟨hs'_Icc, hbu hs'_in⟩
        linarith only [hle_s, hs'_lt]
      · have hslt : s < sstar := lt_of_le_of_ne hs.2 hseq
        by_contra hgt; push Not at hgt
        have hle_s : sstar ≤ s := csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans hs_mem.2⟩, hgt⟩
        linarith only [hle_s, hslt]
    have hbd_mvt : ‖γ sstar - γ 0‖ ≤ M_f * ‖sstar - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hγ_deriv s ⟨hs.1, hs.2.trans hs_mem.2⟩).mono
          (Icc_subset_Icc_right hs_mem.2))
        (fun s hs ↦ (norm_le_hjNorm _).trans
          (hf_bdd (γ s) (hball_sub (by
            rw [Metric.mem_closedBall, dist_eq_norm]; exact hsub_le s hs)) a))
        (convex_Icc 0 sstar) ⟨le_rfl, hs_mem.1⟩ ⟨hs_mem.1, le_rfl⟩
    rw [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs_mem.1] at hbd_mvt
    have hlt_ρ : M_f * sstar < ρ := by
      have h1 : M_f * sstar ≤ M_f * h₀ := mul_le_mul_of_nonneg_left hs_mem.2 hMf
      have h2 : M_f * h₀ < ρ := by
        dsimp only [h₀]
        have hpos : 0 < M_f + 1 := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith only [hρ, hMf]
      linarith only [h1, h2]
    linarith only [hs_ge, hbd_mvt, hlt_ρ]
  have hγ_ode : ∀ t ∈ Icc (0 : ℝ) h₀,
      γ t = x₀ + ∫ s in Ioc 0 t, f (γ s) a ∂volume := by
    intro t ht
    have hcont_f : ContinuousOn (fun s : ℝ ↦ f (γ s) a) (Icc 0 t) :=
      hf_cont.comp_continuousOn ((hγ_cont.mono (Icc_subset_Icc_right ht.2)).prodMk
        continuousOn_const)
    have hftc : ∫ s in (0 : ℝ)..t, f (γ s) a = γ t - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (hγ_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hγ_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))))
        (hcont_f.intervalIntegrable_of_Icc ht.1)
    rw [intervalIntegral.integral_of_le ht.1, hγ0] at hftc
    rw [hftc]; abel
  obtain ⟨τ₂⟩ := hviable (γ h₀) (hball_sub (hγ_ball h₀ ⟨hh₀.le, le_rfl⟩))
  have hqmp_sub : Measure.QuasiMeasurePreserving (fun s : ℝ ↦ s - h₀)
      (volume.restrict (Ioi h₀)) (volume.restrict (Ici 0)) := by
    have hmp := measurePreserving_sub_right volume h₀
    refine ⟨measurable_sub_const h₀, Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_⟩
    rw [Measure.map_apply (measurable_sub_const h₀) hs,
      Measure.restrict_apply (hs.preimage (measurable_sub_const h₀))]
    rw [Measure.restrict_apply hs] at hz
    have hsub : (fun u : ℝ ↦ u - h₀) ⁻¹' s ∩ Ioi h₀ ⊆
        (fun u : ℝ ↦ u - h₀) ⁻¹' (s ∩ Ici 0) :=
      fun u ⟨h1, h2⟩ ↦ ⟨h1, by change h₀ < u at h2; change 0 ≤ u - h₀; linarith⟩
    exact measure_mono_null hsub
      ((hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet).symm ▸ hz)
  have hsplit_meas : (volume.restrict (Ici (0 : ℝ))) =
      volume.restrict (Icc 0 h₀) + volume.restrict (Ioi h₀) := by
    rw [← Measure.restrict_union (Iic_disjoint_Ioi le_rfl |>.mono_left Icc_subset_Iic_self)
      measurableSet_Ioi, Icc_union_Ioi_eq_Ici hh₀.le]
  let τ : ViableTraj Ω f x₀ :=
    { x := fun t ↦ if t ≤ h₀ then γ t else τ₂.x (t - h₀)
      α := fun t ↦ if t ≤ h₀ then a else τ₂.α (t - h₀)
      cont_x := by
        refine ContinuousOn.if ?_
          (hγ_cont.mono fun t ht ↦ ⟨ht.1,
            isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2⟩)
          (τ₂.cont_x.comp (continuous_id.sub continuous_const).continuousOn
            fun t ht ↦ by
              have hsub : {s : ℝ | ¬ s ≤ h₀} ⊆ Ici h₀ := fun s hs ↦ le_of_lt (not_le.mp hs)
              exact sub_nonneg.mpr (isClosed_Ici.closure_subset_iff.mpr hsub ht.2))
        intro t ht
        have h1 : t ∈ frontier (Iic h₀) := by simpa only [show {s : ℝ | s ≤ h₀} = Iic h₀ from rfl]
          using ht.2
        have hteq : t = h₀ := le_antisymm
          (isClosed_Iic.closure_subset_iff.mpr Subset.rfl h1.1)
          (isClosed_Ici.closure_subset_iff.mpr (fun s hs ↦ le_of_lt (not_le.mp hs))
            (by have h1' : t ∈ frontier (Iic h₀)ᶜ := by rwa [frontier_compl]
                exact h1'.1))
        subst hteq; simp only [sub_self, τ₂.init]
      meas_f := by
        rw [hsplit_meas]
        refine AEStronglyMeasurable.add_measure ?_ ?_
        · have hc : ContinuousOn (fun t : ℝ ↦ f (γ t) a) (Icc 0 h₀) :=
            hf_cont.comp_continuousOn (hγ_cont.prodMk continuousOn_const)
          refine (hc.aestronglyMeasurable measurableSet_Icc).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp only [ht.2, ↓reduceIte]
        · refine (τ₂.meas_f.comp_quasiMeasurePreserving hqmp_sub).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simp only [not_le.mpr ht, ↓reduceIte]; rfl
      meas_α := fun l hl ↦ by
        rw [hsplit_meas]
        refine AEStronglyMeasurable.add_measure ?_ ?_
        · have hc : ContinuousOn (fun t : ℝ ↦ l (γ t) a) (Icc 0 h₀) :=
            hl.comp_continuousOn (hγ_cont.prodMk continuousOn_const)
          refine (hc.aestronglyMeasurable measurableSet_Icc).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp only [ht.2, ↓reduceIte]
        · refine ((τ₂.meas_α l hl).comp_quasiMeasurePreserving hqmp_sub).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simp only [not_le.mpr ht, ↓reduceIte]; rfl
      init := by simp [hh₀.le, hγ0]
      ode := fun t ht ↦ by
        by_cases hth : t ≤ h₀
        · simp only [hth, ↓reduceIte]
          rw [hγ_ode t ⟨ht, hth⟩]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          simp only [hs.2.trans hth, ↓reduceIte]
        · push Not at hth
          simp only [not_le.mpr hth, ↓reduceIte]
          have hunion : Ioc (0 : ℝ) t = Ioc 0 h₀ ∪ Ioc h₀ t :=
            (Ioc_union_Ioc_eq_Ioc hh₀.le hth.le).symm
          have hdisj : Disjoint (Ioc (0 : ℝ) h₀) (Ioc h₀ t) := Ioc_disjoint_Ioc_of_le le_rfl
          have h1_int : IntegrableOn (fun s ↦ f (γ s) a) (Ioc 0 h₀) volume :=
            (hf_cont.comp_continuousOn (hγ_cont.prodMk continuousOn_const)).integrableOn_Icc
              |>.mono_set Ioc_subset_Icc_self
          have h2_int : IntegrableOn (fun s ↦ f (τ₂.x (s - h₀)) (τ₂.α (s - h₀)))
              (Ioc h₀ t) volume := by
            have hqmp_ioc : Measure.QuasiMeasurePreserving (fun s : ℝ ↦ s - h₀)
                (volume.restrict (Ioc h₀ t)) (volume.restrict (Ici 0)) := by
              have hmp := measurePreserving_sub_right volume h₀
              refine ⟨measurable_sub_const h₀, Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_⟩
              rw [Measure.map_apply (measurable_sub_const h₀) hs,
                Measure.restrict_apply (hs.preimage (measurable_sub_const h₀))]
              rw [Measure.restrict_apply hs] at hz
              have hsub : (fun u : ℝ ↦ u - h₀) ⁻¹' s ∩ Ioc h₀ t ⊆
                  (fun u : ℝ ↦ u - h₀) ⁻¹' (s ∩ Ici 0) :=
                fun u ⟨h1, h2⟩ ↦ ⟨h1, by change 0 ≤ u - h₀; linarith [h2.1]⟩
              exact measure_mono_null hsub
                ((hmp.measure_preimage (hs.inter measurableSet_Ici).nullMeasurableSet).symm ▸ hz)
            refine (integrableOn_const (C := M_f) (by exact measure_Ioc_lt_top.ne)).mono'
              (τ₂.meas_f.comp_quasiMeasurePreserving hqmp_ioc) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (norm_le_hjNorm _).trans (hf_bdd _ (τ₂.viable (s - h₀) (by linarith [hs.1])) _)
          have hleft : ∫ s in Ioc 0 h₀,
                f (if s ≤ h₀ then γ s else τ₂.x (s - h₀))
                  (if s ≤ h₀ then a else τ₂.α (s - h₀)) ∂volume =
              ∫ s in Ioc 0 h₀, f (γ s) a ∂volume :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [hs.2, ↓reduceIte]
          have hright : ∫ s in Ioc h₀ t,
                f (if s ≤ h₀ then γ s else τ₂.x (s - h₀))
                  (if s ≤ h₀ then a else τ₂.α (s - h₀)) ∂volume =
              ∫ s in Ioc 0 (t - h₀), f (τ₂.x s) (τ₂.α s) ∂volume := by
            have hcongr : ∫ s in Ioc h₀ t,
                  f (if s ≤ h₀ then γ s else τ₂.x (s - h₀))
                    (if s ≤ h₀ then a else τ₂.α (s - h₀)) ∂volume =
                ∫ s in Ioc h₀ t, f (τ₂.x (s - h₀)) (τ₂.α (s - h₀)) ∂volume :=
              setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
                simp only [not_le.mpr hs.1, ↓reduceIte]
            rw [hcongr]
            have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
              (fun s ↦ (Ioc h₀ t).indicator (fun u ↦ f (τ₂.x (u - h₀)) (τ₂.α (u - h₀))) s) h₀
            have hind : (fun s : ℝ ↦ (Ioc h₀ t).indicator
                  (fun u ↦ f (τ₂.x (u - h₀)) (τ₂.α (u - h₀))) (s + h₀)) =
                (Ioc 0 (t - h₀)).indicator (fun s ↦ f (τ₂.x s) (τ₂.α s)) := by
              ext s; by_cases hs : s ∈ Ioc 0 (t - h₀)
              · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
                  (show s + h₀ ∈ Ioc h₀ t from ⟨by linarith [hs.1], by linarith [hs.2]⟩),
                  add_sub_cancel_right]
              · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
                  (show s + h₀ ∉ Ioc h₀ t from fun ⟨ha, hb⟩ ↦ hs ⟨by linarith, by linarith⟩)]
            rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
              ← hsh, hind]
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (h1_int.congr_fun (fun s hs ↦ by simp only [hs.2, ↓reduceIte]) measurableSet_Ioc)
            (h2_int.congr_fun (fun s hs ↦ by simp only [not_le.mpr hs.1, ↓reduceIte])
              measurableSet_Ioc),
            hleft, hright, ← add_assoc, ← hγ_ode h₀ ⟨hh₀.le, le_rfl⟩,
            τ₂.ode (t - h₀) (by linarith)]
      viable := fun t ht ↦ by
        by_cases hth : t ≤ h₀
        · simp only [hth, ↓reduceIte]; exact hball_sub (hγ_ball t ⟨ht, hth⟩)
        · simp only [hth, ↓reduceIte]; exact τ₂.viable (t - h₀) (by linarith) }
  exact ⟨h₀, hh₀, τ, fun s hs ↦ by dsimp only [τ]; simp only [hs.2, ↓reduceIte]⟩

/-- **Continuity of the State-Constrained Value Function** under small-time local reachability
inside `Ω` (Bardi–Capuzzo-Dolcetta 1997, Chapter IV, Proposition 1.2 / §5): if for every
`x₀ ∈ Ω` and `ε > 0` there is `δ > 0` such that nearby points `x ∈ Ω` can steer to `x₀` and
from `x₀` to `x` inside `Ω` in time `T ∈ [0, ε]`, then `ContinuousOn (ctrlValue Ω f r lam) Ω`. -/
theorem ctrlValue_continuousOn_of_stlc
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {lam M_f M_r : ℝ}
    (hlam : 0 < lam) (hMr : 0 ≤ M_r)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x))
    (hstlc : ∀ x₀ ∈ Ω, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, hjNorm (x - x₀) < δ →
      (∃ T₁ ∈ Icc (0 : ℝ) ε, ∃ τ₁ : ViableTraj Ω f x, τ₁.x T₁ = x₀) ∧
      (∃ T₂ ∈ Icc (0 : ℝ) ε, ∃ τ₂ : ViableTraj Ω f x₀, τ₂.x T₂ = x)) :
    ContinuousOn (ctrlValue Ω f r lam) Ω := by
  have hbdd_W : ∀ x ∈ Ω, BddAbove (trajReward r lam '' (univ : Set (ViableTraj Ω f x))) :=
    fun x _ ↦ ⟨M_r / lam, by
      rintro _ ⟨τ, _, rfl⟩
      exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ)⟩
  have hW_abs : ∀ x ∈ Ω, |ctrlValue Ω f r lam x| ≤ M_r / lam := fun x hx ↦ by
    obtain ⟨τ₀⟩ := hviable x hx
    exact abs_le.mpr
      ⟨(abs_le.mp (abs_trajReward_le hlam hMr hr_cont hr_bdd τ₀)).1.trans
          (le_csSup (hbdd_W x hx) ⟨τ₀, mem_univ _, rfl⟩),
       csSup_le ⟨_, τ₀, mem_univ _, rfl⟩ (by
          rintro _ ⟨τ, _, rfl⟩
          exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ))⟩
  have hstep : ∀ {x y : Fin d → ℝ} {T : ℝ}, x ∈ Ω → y ∈ Ω → 0 ≤ T →
      (∃ τ : ViableTraj Ω f x, τ.x T = y) →
      ctrlValue Ω f r lam y - 2 * M_r * T ≤ ctrlValue Ω f r lam x := by
    rintro x _ T hx hy hT ⟨τ, rfl⟩
    have hconc : (∫ s in Ioc 0 T, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * T) * ctrlValue Ω f r lam (τ.x T) ≤ ctrlValue Ω f r lam x := by
      have hpos : 0 < Real.exp (-lam * T) := Real.exp_pos _
      have h1 : ctrlValue Ω f r lam (τ.x T) ≤
          (ctrlValue Ω f r lam x -
            ∫ s in Ioc 0 T, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) /
            Real.exp (-lam * T) := by
        refine csSup_le (by obtain ⟨τ₂⟩ := hviable _ hy; exact ⟨_, τ₂, mem_univ _, rfl⟩) ?_
        rintro _ ⟨τ₂, _, rfl⟩
        rw [le_div_iff₀' hpos]
        have hsp := trajReward_concat hlam hMr hf_cont hr_cont hf_bdd hr_bdd τ hT τ₂
        have hle : trajReward r lam (τ.concat hT τ₂ hf_bdd) ≤ ctrlValue Ω f r lam x :=
          le_csSup (hbdd_W x hx) ⟨τ.concat hT τ₂ hf_bdd, mem_univ _, rfl⟩
        linarith only [hsp, hle]
      linarith only [(le_div_iff₀' hpos).mp h1]
    have hint_lo : -(M_r * T) ≤
        ∫ s in Ioc 0 T, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume := by
      have hint_r : IntegrableOn (fun s ↦ Real.exp (-lam * s) * r (τ.x s) (τ.α s))
          (Ioc 0 T) volume :=
        IntegrableOn.mono_set (integrable_discounted_reward hlam hMr hr_cont hr_bdd τ)
          (fun _ hs ↦ hs.1.le)
      have h1 : ∫ _s in Ioc (0 : ℝ) T, (-M_r) ∂volume ≤
          ∫ s in Ioc 0 T, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume :=
        setIntegral_mono_on (integrableOn_const (by exact measure_Ioc_lt_top.ne)) hint_r
          measurableSet_Ioc fun s hs ↦ by
            have he1 : Real.exp (-lam * s) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hlam, hs.1])
            have hb := (abs_le.mp (hr_bdd (τ.x s) (τ.viable s hs.1.le) (τ.α s))).1
            have h2 := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-lam * s)).le
            have h3 := mul_le_mul_of_nonneg_right he1 hMr
            have hneg : Real.exp (-lam * s) * (-M_r) = -(Real.exp (-lam * s) * M_r) := by ring
            linarith only [h2, h3, hneg]
      have h2 : ∫ _s in Ioc (0 : ℝ) T, (-M_r) ∂volume = -(M_r * T) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hT, smul_eq_mul]; ring
      linarith only [h1, h2]
    have hexp_lo : ctrlValue Ω f r lam (τ.x T) - M_r * T ≤
        Real.exp (-lam * T) * ctrlValue Ω f r lam (τ.x T) := by
      have h1 : 1 - Real.exp (-lam * T) ≤ lam * T := by
        have := Real.add_one_le_exp (-lam * T); linarith only [this]
      have hnn : 0 ≤ 1 - Real.exp (-lam * T) := by
        have := Real.exp_le_one_iff.mpr (show -lam * T ≤ 0 by nlinarith [hlam, hT])
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hW_abs _ hy)).2 hnn
      have h3 := mul_le_mul_of_nonneg_right h1 (div_nonneg hMr hlam.le)
      have hcan : lam * T * (M_r / lam) = M_r * T := by field_simp [hlam.ne']
      linarith only [h2, h3, hcan]
    linarith only [hconc, hint_lo, hexp_lo]
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ η hη
  let ε : ℝ := η / (2 * (2 * M_r + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hreach⟩ := hstlc x₀ hx₀ ε hε
  let δ' : ℝ := δ / (Real.sqrt (d : ℝ) + 1)
  refine ⟨δ', by positivity, fun x hx hdist ↦ ?_⟩
  have hhj : hjNorm (x - x₀) < δ := by
    rw [dist_eq_norm] at hdist
    have h1 := hjNorm_le_sqrt_d_mul_norm (x - x₀)
    have h2 := mul_le_mul_of_nonneg_right
      (show Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) + 1 by linarith) (norm_nonneg (x - x₀))
    have h3 : (Real.sqrt (d : ℝ) + 1) * ‖x - x₀‖ < (Real.sqrt (d : ℝ) + 1) * δ' :=
      mul_lt_mul_of_pos_left hdist (by positivity)
    have hcan : (Real.sqrt (d : ℝ) + 1) * δ' = δ := by
      dsimp only [δ']; field_simp [(by positivity : Real.sqrt (d : ℝ) + 1 ≠ 0)]
    linarith only [h1, h2, h3, hcan]
  obtain ⟨⟨T₁, hT₁, τ₁, hτ₁⟩, ⟨T₂, hT₂, τ₂, hτ₂⟩⟩ := hreach x hx hhj
  have hlo := hstep hx hx₀ hT₁.1 ⟨τ₁, hτ₁⟩
  have hhi := hstep hx₀ hx hT₂.1 ⟨τ₂, hτ₂⟩
  have hbd : ∀ {T : ℝ}, T ≤ ε → 2 * M_r * T < η := fun {T} hT ↦ by
    have h1 : 2 * M_r * T ≤ 2 * M_r * ε := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : 2 * M_r * ε < (2 * M_r + 1) * ε := by linarith only [hε]
    have h3 : (2 * M_r + 1) * ε = η / 2 := by
      dsimp only [ε]; field_simp [(by positivity : 2 * M_r + 1 ≠ 0)]
    linarith only [h1, h2, h3, hη]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo, hbd hT₁.2], by linarith only [hhi, hbd hT₂.2]⟩

/-- **Supersolution Property of `ctrlValue` on `interior Ω`:**
derived directly via Picard–Lindelöf (`exists_const_control_viableTraj`) and `ViableTraj.concat`,
with **no** assumed `hconst` hypothesis!
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorem 5.2, constrained supersolution via DPP"
  (relation := adapted)]
theorem ctrlValue_isConstrainedSupersol [CompactSpace A] [Nonempty A]
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {lam M_f M_r L_f : ℝ}
    (hlam : 0 < lam) (hMf : 0 ≤ M_f) (hMr : 0 ≤ M_r) (hLf : 0 ≤ L_f)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, hjNorm (f x a - f y a) ≤ L_f * hjNorm (x - y))
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x)) :
    IsConstrainedSupersol Ω (fun x s q ↦ lam * s + ctrlHamMax f r x q)
      (ctrlValue Ω f r lam) := by
  have hconst : ∀ x₀ ∈ interior Ω, ∀ a : A,
      ∃ h₀ > 0, ∃ τ : ViableTraj Ω f x₀, ∀ s ∈ Icc 0 h₀, τ.α s = a :=
    fun _ hx₀ a ↦ exists_const_control_viableTraj hMf hLf hf_cont hf_bdd hf_lip hviable hx₀ a
  intro x₀ hx₀ φ q hφ hmin
  set W := ctrlValue Ω f r lam
  have hbdd_W : ∀ x ∈ Ω, BddAbove (trajReward r lam '' (univ : Set (ViableTraj Ω f x))) :=
    fun x _ ↦ ⟨M_r / lam, by
      rintro _ ⟨τ, _, rfl⟩
      exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ)⟩
  have hW_abs : |W x₀| ≤ M_r / lam := by
    obtain ⟨τ₀⟩ := hviable x₀ (interior_subset hx₀)
    exact abs_le.mpr
      ⟨(abs_le.mp (abs_trajReward_le hlam hMr hr_cont hr_bdd τ₀)).1.trans
          (le_csSup (hbdd_W x₀ (interior_subset hx₀)) ⟨τ₀, mem_univ _, rfl⟩),
       csSup_le ⟨_, τ₀, mem_univ _, rfl⟩ (by
          rintro _ ⟨τ, _, rfl⟩
          exact (le_abs_self _).trans (abs_trajReward_le hlam hMr hr_cont hr_bdd τ))⟩
  have hpointwise : ∀ a : A, 0 ≤ lam * W x₀ - dotProduct (f x₀ a) q - r x₀ a := fun a ↦ by
    obtain ⟨h₀, hh₀, τ, hα_eq⟩ := hconst x₀ hx₀ a
    suffices hε_all : ∀ ε > 0, -2 * ε ≤ lam * W x₀ - dotProduct (f x₀ a) q - r x₀ a by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      linarith [hε_all (δ / 2) (by positivity)]
    intro ε hε
    obtain ⟨ρ₁, hρ₁, hmin_ball⟩ := Metric.mem_nhds_iff.mp hmin
    obtain ⟨ρ₂, hρ₂, hφ_o⟩ := Metric.mem_nhds_iff.mp
      (hφ.isLittleO.bound (by positivity : 0 < ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1))))
    let K_x : Set (Fin d → ℝ) := Metric.closedBall x₀ 1
    have hK_prod : IsCompact (K_x ×ˢ (univ : Set A)) :=
      (isCompact_closedBall _ _).prod isCompact_univ
    obtain ⟨δ_f, hδf, hf_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_prod.uniformContinuousOn_of_continuous hf_cont.continuousOn)
      (ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1))) (by have := hjNorm_nonneg q; positivity)
    obtain ⟨δ_r, hδr, hr_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_prod.uniformContinuousOn_of_continuous hr_cont.continuousOn) (ε / 4) (by positivity)
    let ρ := min (min (min ρ₁ ρ₂) 1) (min δ_f δ_r)
    have hρ : 0 < ρ := by positivity
    let M_tot := M_r + M_f * hjNorm q + lam * (M_r / lam) + 1
    have hMtot : 0 < M_tot := by have := hjNorm_nonneg q; positivity
    let h := min (min h₀ (ρ / (2 * (Real.sqrt (d : ℝ) * M_f + 1))))
      (min (1 / (lam + 1)) (ε / (4 * (lam * M_tot + 1))))
    have hh : 0 < h := by positivity
    have hh_le_h₀ : h ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hlh_le1 : lam * h ≤ 1 := by
      have h1 : h ≤ 1 / (lam + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < lam + 1)).mp h1
      nlinarith only [hmul, hh]
    have hf_int : IntegrableOn (fun u ↦ f (τ.x u) (τ.α u)) (Ioc 0 h) volume :=
      (integrableOn_const (C := M_f) (by exact measure_Ioc_lt_top.ne)).mono'
        (τ.meas_f.mono_measure (Measure.restrict_mono (fun s hs ↦ hs.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact (norm_le_hjNorm _).trans (hf_bdd _ (τ.viable u hu.1.le) _))
    have hdist_s : ∀ s ∈ Icc (0 : ℝ) h, hjNorm (τ.x s - x₀) ≤ Real.sqrt (d : ℝ) * M_f * s :=
      fun s hs ↦ by
        rw [τ.ode s hs.1, add_sub_cancel_left]
        have h1 : ‖∫ u in Ioc 0 s, f (τ.x u) (τ.α u) ∂volume‖ ≤ M_f * s :=
          calc ‖∫ u in Ioc 0 s, f (τ.x u) (τ.α u) ∂volume‖
              ≤ ∫ u in Ioc 0 s, ‖f (τ.x u) (τ.α u)‖ ∂volume := norm_integral_le_integral_norm _
            _ ≤ ∫ _u in Ioc 0 s, M_f ∂volume :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrableOn_const (by exact measure_Ioc_lt_top.ne))
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                      exact (norm_le_hjNorm _).trans (hf_bdd _ (τ.viable u hu.1.le) _))
            _ = M_f * s := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal hs.1, smul_eq_mul, mul_comm]
        exact (hjNorm_le_sqrt_d_mul_norm _).trans
          ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq (by ring))
    have hdist_lt_ρ : ∀ s ∈ Icc (0 : ℝ) h, hjNorm (τ.x s - x₀) < ρ := fun s hs ↦ by
      have h1 := hdist_s s hs
      have h2 := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ Real.sqrt (d : ℝ) * M_f)
      have hh_le : h ≤ ρ / (2 * (Real.sqrt (d : ℝ) * M_f + 1)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (Real.sqrt (d : ℝ) * M_f + 1))).mp hh_le
      nlinarith only [h1, h2, hmul, Real.sqrt_nonneg (d : ℝ), hMf, hh, hρ]
    -- DPP lower bound via `ViableTraj.concat` with an `(ε * h / 4)`-optimal tail from `τ.x h`!
    have hne_tail : (trajReward r lam '' (univ : Set (ViableTraj Ω f (τ.x h)))).Nonempty := by
      obtain ⟨τ₂⟩ := hviable (τ.x h) (τ.viable h hh.le); exact ⟨_, τ₂, mem_univ _, rfl⟩
    obtain ⟨_, ⟨τ₂, _, rfl⟩, hτ₂_opt⟩ := exists_lt_of_lt_csSup hne_tail
      (show W (τ.x h) - ε * h / 4 < W (τ.x h) by linarith [mul_pos hε hh])
    have hW_ge : (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * h) * (W (τ.x h) - ε * h / 4) ≤ W x₀ := by
      have hc := trajReward_concat hlam hMr hf_cont hr_cont hf_bdd hr_bdd τ hh.le τ₂
      have hle_W : trajReward r lam (τ.concat hh.le τ₂ hf_bdd) ≤ W x₀ :=
        le_csSup (hbdd_W x₀ (interior_subset hx₀)) ⟨τ.concat hh.le τ₂ hf_bdd, mem_univ _, rfl⟩
      linarith only [hc, hle_W, mul_le_mul_of_nonneg_left hτ₂_opt.le (Real.exp_pos (-lam * h)).le]
    have hxh_lt := hdist_lt_ρ h ⟨hh.le, le_rfl⟩
    have hW_diff : φ (τ.x h) - φ x₀ ≤ W (τ.x h) - W x₀ := by
      have hmem : τ.x h ∈ Metric.ball x₀ ρ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_hjNorm _).trans_lt hxh_lt).trans_le
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
      have := hmin_ball hmem; change W x₀ - φ x₀ ≤ W (τ.x h) - φ (τ.x h) at this
      linarith only [this]
    have hφ_err : dotCLM q (τ.x h - x₀) - ε * h / 4 ≤ φ (τ.x h) - φ x₀ := by
      have hmem2 : τ.x h ∈ Metric.ball x₀ ρ₂ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_hjNorm _).trans_lt hxh_lt).trans_le
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
      have h1 := (abs_le.mp (by simpa [Real.norm_eq_abs] using hφ_o hmem2)).1
      have h2 := mul_le_mul_of_nonneg_left (norm_le_hjNorm (τ.x h - x₀))
        (by positivity : 0 ≤ ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)))
      have h3 := mul_le_mul_of_nonneg_left (hdist_s h ⟨hh.le, le_rfl⟩)
        (by positivity : 0 ≤ ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)))
      have hfr : ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * (Real.sqrt (d : ℝ) * M_f * h) ≤
          ε * h / 4 := by
        have hq : Real.sqrt (d : ℝ) * M_f / (Real.sqrt (d : ℝ) * M_f + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        calc ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * (Real.sqrt (d : ℝ) * M_f * h)
            = (ε * h / 4) * (Real.sqrt (d : ℝ) * M_f / (Real.sqrt (d : ℝ) * M_f + 1)) := by
                have hd_pos : Real.sqrt (d : ℝ) * M_f + 1 ≠ 0 := by positivity
                field_simp [hd_pos]
          _ ≤ (ε * h / 4) * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = ε * h / 4 := mul_one _
      have h1' : -(ε / (4 * (Real.sqrt (d : ℝ) * M_f + 1)) * ‖τ.x h - x₀‖) ≤
          φ (τ.x h) - φ x₀ - dotCLM q (τ.x h - x₀) := h1
      linarith only [h1', h2, h3, hfr]
    have hdot_int : dotCLM q (τ.x h - x₀) =
        ∫ s in Ioc 0 h, dotProduct (f (τ.x s) (τ.α s)) q ∂volume := by
      rw [τ.ode h hh.le, add_sub_cancel_left, ← (dotCLM q).integral_comp_comm hf_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [dotCLM_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hpt : ∀ s ∈ Ioc (0 : ℝ) h,
        r x₀ a + dotProduct (f x₀ a) q - ε / 2 - lam * h * (M_r + M_f * hjNorm q) ≤
        Real.exp (-lam * s) * r (τ.x s) (τ.α s) +
          Real.exp (-lam * h) * dotProduct (f (τ.x s) (τ.α s)) q := fun s hs ↦ by
      have ha_eq : τ.α s = a := hα_eq s ⟨hs.1.le, hs.2.trans hh_le_h₀⟩
      rw [ha_eq]
      have hsd := hdist_lt_ρ s ⟨hs.1.le, hs.2⟩
      have hxs_K : τ.x s ∈ K_x := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ((norm_le_hjNorm _).trans_lt hsd).le.trans
          ((min_le_left _ _).trans (min_le_right _ _))
      have hx₀_K : x₀ ∈ K_x := Metric.mem_closedBall_self zero_le_one
      have hdist_p : ∀ {δ_t : ℝ}, ρ ≤ δ_t → dist (τ.x s, a) (x₀, a) < δ_t := fun hρδ ↦ by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact ((norm_le_hjNorm _).trans_lt hsd).trans_le hρδ
      have hr_close : r x₀ a - r (τ.x s) a ≤ ε / 4 := by
        have h := hr_mod (τ.x s, a) ⟨hxs_K, mem_univ _⟩ (x₀, a) ⟨hx₀_K, mem_univ _⟩
          (hdist_p ((min_le_right _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq] at h
        change |r (τ.x s) a - r x₀ a| < ε / 4 at h
        linarith only [(abs_lt.mp h).1]
      have hf_close : dotProduct (f x₀ a) q - dotProduct (f (τ.x s) a) q ≤ ε / 4 := by
        have hd : hjNorm (f x₀ a - f (τ.x s) a) ≤
            ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) := by
          have := hf_mod (τ.x s, a) ⟨hxs_K, mem_univ _⟩ (x₀, a) ⟨hx₀_K, mem_univ _⟩
            (hdist_p ((min_le_right _ _).trans (min_le_left _ _)))
          rw [dist_eq_norm, norm_sub_rev] at this
          exact (hjNorm_le_sqrt_d_mul_norm _).trans
            ((mul_le_mul_of_nonneg_left this.le (Real.sqrt_nonneg (d : ℝ))).trans_eq
              (mul_comm _ _))
        have h1 : dotProduct (f x₀ a) q - dotProduct (f (τ.x s) a) q =
            dotProduct (f x₀ a - f (τ.x s) a) q := by
          simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [h1]
        have h2 := (le_abs_self _).trans (abs_dotProduct_le_hjNorm (f x₀ a - f (τ.x s) a) q)
        have h3 := mul_le_mul_of_nonneg_right hd (hjNorm_nonneg q)
        have h4 : ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) * hjNorm q ≤
            ε / 4 := by
          have hfr : Real.sqrt (d : ℝ) * hjNorm q / (Real.sqrt (d : ℝ) * hjNorm q + 1) ≤ 1 :=
            (div_le_one (by have := hjNorm_nonneg q; positivity)).mpr (by linarith)
          calc ε / (4 * (Real.sqrt (d : ℝ) * hjNorm q + 1)) * Real.sqrt (d : ℝ) * hjNorm q
              = (ε / 4) * (Real.sqrt (d : ℝ) * hjNorm q / (Real.sqrt (d : ℝ) * hjNorm q + 1)) := by
                  have hd_pos : Real.sqrt (d : ℝ) * hjNorm q + 1 ≠ 0 := by
                    have := hjNorm_nonneg q; positivity
                  field_simp [hd_pos]
            _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hfr (by positivity)
            _ = ε / 4 := mul_one _
        exact h2.trans (h3.trans h4)
      have he_s : 1 - Real.exp (-lam * s) ≤ lam * h := by
        have := Real.add_one_le_exp (-lam * s); nlinarith only [this, hlam, hs.2]
      have he_h : 1 - Real.exp (-lam * h) ≤ lam * h := by
        have := Real.add_one_le_exp (-lam * h); linarith only [this]
      have hr_e : r (τ.x s) a - lam * h * M_r ≤ Real.exp (-lam * s) * r (τ.x s) a := by
        have hneg : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hs.1])
        have hb := (abs_le.mp (hr_bdd (τ.x s) (τ.viable s hs.1.le) a)).2
        have h1 : -(1 - Real.exp (-lam * s)) * M_r ≤ (Real.exp (-lam * s) - 1) * r (τ.x s) a := by
          nlinarith only [hneg, hb]
        linarith only [h1, mul_le_mul_of_nonneg_right he_s hMr]
      have hf_e : dotProduct (f (τ.x s) a) q - lam * h * (M_f * hjNorm q) ≤
          Real.exp (-lam * h) * dotProduct (f (τ.x s) a) q := by
        have hneg : Real.exp (-lam * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hh])
        have hfn := (abs_dotProduct_le_hjNorm (f (τ.x s) a) q).trans
          (mul_le_mul_of_nonneg_right (hf_bdd _ (τ.viable s hs.1.le) a) (hjNorm_nonneg q))
        have h1 : -(1 - Real.exp (-lam * h)) * (M_f * hjNorm q) ≤
            (Real.exp (-lam * h) - 1) * dotProduct (f (τ.x s) a) q := by
          have hfn' : dotProduct (f (τ.x s) a) q ≤ M_f * hjNorm q := (abs_le.mp hfn).2
          nlinarith only [hneg, hfn']
        have h2 := mul_le_mul_of_nonneg_right he_h
          (by have := hjNorm_nonneg q; positivity : 0 ≤ M_f * hjNorm q)
        linarith only [h1, h2]
      linarith only [hr_e, hf_e, hr_close, hf_close]
    have hint1 : IntegrableOn (fun s ↦ Real.exp (-lam * s) * r (τ.x s) (τ.α s))
        (Ioc 0 h) volume :=
      IntegrableOn.mono_set (integrable_discounted_reward hlam hMr hr_cont hr_bdd τ)
      (fun s hs ↦ hs.1.le)
    have hint2 : IntegrableOn (fun s ↦ Real.exp (-lam * h) *
        dotProduct (f (τ.x s) (τ.α s)) q) (Ioc 0 h) volume :=
      (((dotCLM q).integrable_comp hf_int).const_mul _).congr
        (Filter.Eventually.of_forall fun s ↦ by
          simp only [dotCLM_apply, dotProduct]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hint_lb : h * (r x₀ a + dotProduct (f x₀ a) q - ε / 2 - lam * h * (M_r + M_f * hjNorm q)) ≤
        (∫ s in Ioc 0 h, Real.exp (-lam * s) * r (τ.x s) (τ.α s) ∂volume) +
        Real.exp (-lam * h) * dotCLM q (τ.x h - x₀) := by
      rw [hdot_int, ← integral_const_mul, ← integral_add hint1 hint2]
      have hc : ∫ _s in Ioc 0 h,
            (r x₀ a + dotProduct (f x₀ a) q - ε / 2 - lam * h * (M_r + M_f * hjNorm q)) ∂volume =
          h * (r x₀ a + dotProduct (f x₀ a) q - ε / 2 - lam * h * (M_r + M_f * hjNorm q)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hh.le, smul_eq_mul]
      rw [← hc]
      exact integral_mono_ae (integrableOn_const (by exact measure_Ioc_lt_top.ne))
        (hint1.add hint2) (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                              exact hpt s hs)
    have hexp_quad : Real.exp (-lam * h) ≤ 1 - lam * h + (lam * h) ^ 2 := by
      have h1 := Real.add_one_le_exp (lam * h)
      have hmul : Real.exp (-lam * h) * Real.exp (lam * h) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-lam * h) * (1 + lam * h) ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * h)).le, hmul]
      nlinarith only [h2, hlh_le1, mul_pos hlam hh, Real.exp_pos (-lam * h)]
    have h1_sub_e : (1 - Real.exp (-lam * h)) * W x₀ ≤
        lam * h * W x₀ + (lam * h) ^ 2 * (M_r / lam) := by
      have hdiff : lam * h - (1 - Real.exp (-lam * h)) ≤ (lam * h) ^ 2 := by
        linarith only [hexp_quad]
      have hnn : 0 ≤ lam * h - (1 - Real.exp (-lam * h)) := by
        have := Real.add_one_le_exp (-lam * h); linarith only [this]
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hW_abs).1 hnn
      have h2 := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ M_r / lam)
      linarith only [h1, h2]
    have he_le1 : Real.exp (-lam * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hh])
    have hcomp := mul_le_mul_of_nonneg_left (hφ_err.trans hW_diff) (Real.exp_pos (-lam * h)).le
    have hstep : h * (r x₀ a + dotProduct (f x₀ a) q - ε / 2 - lam * h * (M_r + M_f * hjNorm q)) -
        ε * h / 2 ≤ lam * h * W x₀ + (lam * h) ^ 2 * (M_r / lam) := by
      have he_eps : Real.exp (-lam * h) * (ε * h / 4) + Real.exp (-lam * h) * (ε * h / 4) ≤
          ε * h / 2 := by nlinarith only [he_le1, mul_pos hε hh]
      linarith only [hint_lb, hW_ge, hcomp, h1_sub_e, he_eps]
    have hdiv : -(ε + lam * h * M_tot) ≤ lam * W x₀ - dotProduct (f x₀ a) q - r x₀ a := by
      have hmul : h * (-(ε + lam * h * M_tot)) ≤
          h * (lam * W x₀ - dotProduct (f x₀ a) q - r x₀ a) := by
        have htot_eq : M_r + M_f * hjNorm q + lam * (M_r / lam) ≤ M_tot := by
          dsimp [M_tot]; linarith
        have ht := mul_le_mul_of_nonneg_left htot_eq (by positivity : 0 ≤ lam * h ^ 2)
        have heq1 : lam * h ^ 2 * (M_r + M_f * hjNorm q + lam * (M_r / lam)) =
            h * (lam * h * (M_r + M_f * hjNorm q)) + (lam * h) ^ 2 * (M_r / lam) := by ring
        have heq2 : lam * h ^ 2 * M_tot = h * (lam * h * M_tot) := by ring
        have hdL : h * (-(ε + lam * h * M_tot)) = -ε * h - h * (lam * h * M_tot) := by ring
        have hdR : h * (lam * W x₀ - dotProduct (f x₀ a) q - r x₀ a) =
            lam * h * W x₀ - h * dotProduct (f x₀ a) q - h * r x₀ a := by ring
        have hdM : h * (r x₀ a + dotProduct (f x₀ a) q - ε / 2 -
              lam * h * (M_r + M_f * hjNorm q)) =
            h * r x₀ a + h * dotProduct (f x₀ a) q - ε * h / 2 -
            h * (lam * h * (M_r + M_f * hjNorm q)) := by ring
        linarith only [hstep, ht, heq1, heq2, hdL, hdR, hdM]
      exact le_of_mul_le_mul_left hmul hh
    have hlam_h_tot : lam * h * M_tot ≤ ε := by
      have h1 : h ≤ ε / (4 * (lam * M_tot + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (lam * M_tot + 1))).mp h1
      have h2 : lam * h * M_tot ≤ h * (lam * M_tot + 1) := by
        calc lam * h * M_tot = h * (lam * M_tot) := by ring
          _ ≤ h * (lam * M_tot + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.le
      have h3 : h * (lam * M_tot + 1) ≤ h * (4 * (lam * M_tot + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_pos hlam hMtot]) hh.le
      linarith only [hmul, h2, h3]
    linarith only [hdiv, hlam_h_tot]
  have hle : -(lam * W x₀) ≤ ctrlHamMax f r x₀ q := by
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨a, _, rfl⟩; linarith only [hpointwise a]
  linarith only [hle]

/-- **Complete Characterization of the State-Constrained Optimal Control Value Function**
([bardi1997], Chapter IV, Theorems 5.2 & 5.8):
`ctrlValue Ω f r lam` is a continuous constrained viscosity solution of
`λ W + ctrlHamMax f r x (DW) = 0` on closed `Ω` — with **no** assumed `hW_cont`, **no** assumed
`hconst`, **no** assumed `hconcat`, and **no** boundary condition prescribed!
Adapted from [soner1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite soner1986 "Chapter IV, Theorems 5.2 & 5.8, complete characterization"
  (relation := adapted)]
theorem ctrlValue_isConstrainedViscSol [CompactSpace A] [Nonempty A]
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → A → (Fin d → ℝ)}
    {r : (Fin d → ℝ) → A → ℝ} {lam M_f M_r L_f : ℝ}
    (hΩ_closed : IsClosed Ω) (hlam : 0 < lam) (hMf : 0 ≤ M_f) (hMr : 0 ≤ M_r) (hLf : 0 ≤ L_f)
    (hf_cont : Continuous (Function.uncurry f))
    (hr_cont : Continuous (Function.uncurry r))
    (hf_bdd : ∀ x ∈ Ω, ∀ a : A, hjNorm (f x a) ≤ M_f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : A, hjNorm (f x a - f y a) ≤ L_f * hjNorm (x - y))
    (hr_bdd : ∀ x ∈ Ω, ∀ a : A, |r x a| ≤ M_r)
    (hviable : ∀ x ∈ Ω, Nonempty (ViableTraj Ω f x))
    (hstlc : ∀ x₀ ∈ Ω, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, hjNorm (x - x₀) < δ →
      (∃ T₁ ∈ Icc (0 : ℝ) ε, ∃ τ₁ : ViableTraj Ω f x, τ₁.x T₁ = x₀) ∧
      (∃ T₂ ∈ Icc (0 : ℝ) ε, ∃ τ₂ : ViableTraj Ω f x₀, τ₂.x T₂ = x)) :
    IsConstrainedViscSol Ω (fun x s q ↦ lam * s + ctrlHamMax f r x q)
      (ctrlValue Ω f r lam) :=
  ⟨ctrlValue_continuousOn_of_stlc hlam hMr hf_cont hr_cont hf_bdd hr_bdd hviable hstlc,
    ctrlValue_isConstrainedSubsol hΩ_closed hlam hMf hMr hf_cont hr_cont hf_bdd hr_bdd hviable,
    ctrlValue_isConstrainedSupersol hlam hMf hMr hLf hf_cont hr_cont hf_bdd hf_lip hr_bdd hviable⟩

end OptimalControl

end OptimizationDynamics.PDE.Viscosity.StateConstrained
