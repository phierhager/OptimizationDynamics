/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.TwoTimescaleActorCritic
public import OptimizationDynamics.Convergence.RL.ProjectedBellmanLFA
public import OptimizationDynamics.Convergence.RL.ActorCritic
public import OptimizationDynamics.Convergence.StochasticOptimization.IterateBoundedness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Borkar–Meyn Stability and End-to-End Linear-TD Actor–Critic (`15.20`–`15.21`)

1. **Borkar–Meyn radial / `ODE@∞` stability (`borkar_meyn_radial_dissipativity_of_ode_at_inf`,
   `borkar_meyn_almost_sure_bounded`):**
   On any complete real Hilbert space `E`, proves that asymptotic radial dissipativity of the
   rescaled drift `h_c(x) = c⁻¹ • h (c • x)` implies exterior radial dissipativity
   `⟪h x, x⟫ ≤ -(κ / 2) ‖x‖²` outside a large ball `B(0, R₀)`, and derives almost-sure iterate
   boundedness of `x_{n+1} = x_n + α_n • (h (x_n) + ξ_n)` under `∑ α_n² < ∞` and linear growth
   (without global monotonicity or `∑ α_n < ∞`) via the globally `1`-smooth excess-radius
   Lyapunov function `V(x) = (max 0 (‖x‖ - R₀))²` and
   `sgd_almost_sure_bounded_of_lyapunov_supermartingale`.

2. **Removing critic & actor monotonicity gaps in two-timescale Actor–Critic:**
   - `linear_td_critic_hypotheses_of_feature_map`: derives **`hA_mono`**, **`hA_bound`**,
     **`hA_cont`**, and **`hwStar_lip`** for the projected linear `TD(λ)` critic operator
     `A(θ) = Φ* (I - γ P_λ(θ)) Φ` directly from `td_lambda_operator_coercive` and the resolvent
     perturbation identity (no matrix inversion required).
   - `two_timescale_linear_td_ac_almost_sure_convergence`: feeds
     `linear_td_critic_hypotheses_of_feature_map` into `two_timescale_ac_almost_sure_convergence`,
     eliminating `hA_mono`, `hA_bound`, `hA_cont`, and `hwStar_lip`.
   - `two_timescale_ac_nonconvex_stationarity_rate`: eliminates **`hF₁_bar_mono`** completely for
     smooth nonconvex actor objectives `J` (`IsSmoothGrad J g L`), establishing an explicit
     `O(1 / √T)` average expected squared gradient-norm rate under tuned step sizes
     `α = c_α / √T`, `β = c_β / √T`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace
open OptimizationDynamics.RL.ProjectedBellmanLFA
open OptimizationDynamics.StochasticOptimization

namespace OptimizationDynamics.RL.BorkarMeynActorCritic

/-! ### Part 1: Borkar–Meyn `ODE@∞` radial stability and almost-sure boundedness -/

section BorkarMeyn

/-- **Borkar–Meyn `ODE@∞` radial dissipativity criterion (`[borkar1997]`).**
On any real inner product space `E`, if the rescaled vector field `h_c(x) = c⁻¹ • h (c • x)`
converges uniformly on the unit sphere to a radially dissipative limit field `hInf`
(`∀ u, ‖u‖ = 1 → ⟪hInf u, u⟫ ≤ -κ` with `κ > 0`), then there exists `R₀ > 0` such that
`⟪h x, x⟫ ≤ -(κ / 2) ‖x‖²` for all `‖x‖ ≥ R₀`.
Adapted; differs from [borkar1997] in formalization scope. -/
@[main_result, cite borkar1997 "Radial scaling stability criterion (ODE@∞)" (relation := adapted),
  convergence (problem := general) (algorithm := robbinsMonro) (mode := lastIterate)]
theorem borkar_meyn_radial_dissipativity_of_ode_at_inf {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h hInf : E → E} {ε : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hε_tend : Tendsto ε atTop (𝓝 0))
    (hscale : ∀ c : ℝ, 1 ≤ c → ∀ u : E, ‖u‖ = 1 → ‖c⁻¹ • h (c • u) - hInf u‖ ≤ ε c)
    (hdiss : ∀ u : E, ‖u‖ = 1 → ⟪hInf u, u⟫_ℝ ≤ -κ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : E, R₀ ≤ ‖x‖ → ⟪h x, x⟫_ℝ ≤ -(κ / 2) * ‖x‖ ^ 2 := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hε_tend (Iic_mem_nhds (by positivity : (0 : ℝ) < κ / 2)))
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨R₀, hR₀_pos, fun x hx ↦ ?_⟩
  set c : ℝ := ‖x‖
  have hc_ge1 : 1 ≤ c := (le_max_right R 1).trans hx
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge1
  have hεc : ε c ≤ κ / 2 := hR c ((le_max_left R 1).trans hx)
  let u : E := c⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
  have hcu : c • u = x := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hdiff_inner : ⟪c⁻¹ • h (c • u), u⟫_ℝ ≤ ⟪hInf u, u⟫_ℝ + ε c := by
    have hcs : ⟪c⁻¹ • h (c • u) - hInf u, u⟫_ℝ ≤ ε c :=
      (real_inner_le_norm _ _).trans (by
        rw [hu_norm, mul_one]; exact hscale c hc_ge1 u hu_norm)
    rw [inner_sub_left] at hcs
    linarith
  have hinner_eq : ⟪h x, x⟫_ℝ = c ^ 2 * ⟪c⁻¹ • h (c • u), u⟫_ℝ := by
    rw [hcu, real_inner_smul_left]
    have hx_eq : x = c • u := hcu.symm
    conv_lhs => rw [hx_eq]
    rw [real_inner_smul_right, hcu]
    field_simp [hc_pos.ne']
  rw [hinner_eq]
  have h1 : ⟪c⁻¹ • h (c • u), u⟫_ℝ ≤ -(κ / 2) := by linarith [hdiss u hu_norm]
  nlinarith [sq_nonneg c]

/-- Globally `1`-smoothness of the excess squared radius `V(x) = (max 0 (‖x‖ - R₀))²` on any real
inner product space `E`, with exact subgradient
`g(x) = (if ‖x‖ ≤ R₀ then 0 else (‖x‖ - R₀)/‖x‖) • x`.
Crucially, `g(x) = 0` inside `closedBall 0 R₀`, eliminating any `O(α_n)` drift term there. -/
private lemma excess_radius_sq_smooth_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (x δ : E) :
    let g : E := if ‖x‖ ≤ R₀ then 0 else ((‖x‖ - R₀) / ‖x‖) • x
    (max 0 (‖x + δ‖ - R₀)) ^ 2 ≤
      (max 0 (‖x‖ - R₀)) ^ 2 + 2 * ⟪g, δ⟫_ℝ + ‖δ‖ ^ 2 := by
  intro g
  by_cases hx : ‖x‖ ≤ R₀
  · have hg0 : g = 0 := ite_eq_left hx
    have hr0 : max 0 (‖x‖ - R₀) = 0 := max_eq_left (sub_nonpos.mpr hx)
    have hr1 : max 0 (‖x + δ‖ - R₀) ≤ ‖δ‖ :=
      max_le (norm_nonneg δ) (by linarith [norm_add_le x δ])
    rw [hg0, hr0, inner_zero_left, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_add]
    exact pow_le_pow_left₀ (le_max_left _ _) hr1 2
  · have hlt : R₀ < ‖x‖ := not_le.mp hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR₀ hlt
    have hg : g = ((‖x‖ - R₀) / ‖x‖) • x := ite_eq_right hx
    have hr : max 0 (‖x‖ - R₀) = ‖x‖ - R₀ := max_eq_right (sub_nonneg.mpr hlt.le)
    rw [hg, hr, real_inner_smul_left]
    by_cases hy : ‖x + δ‖ ≤ R₀
    · have hr1 : max 0 (‖x + δ‖ - R₀) = 0 := max_eq_left (sub_nonpos.mpr hy)
      rw [hr1, zero_pow (by norm_num : 2 ≠ 0)]
      have hsq : 0 ≤ ‖(((‖x‖ - R₀) / ‖x‖) • x) + δ‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg
          (div_nonneg (sub_nonneg.mpr hlt.le) hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne', real_inner_smul_left] at hsq
      linarith
    · have hlt' : R₀ < ‖x + δ‖ := not_le.mp hy
      have hr1 : max 0 (‖x + δ‖ - R₀) = ‖x + δ‖ - R₀ := max_eq_right (sub_nonneg.mpr hlt'.le)
      rw [hr1]
      have hcs : ‖x‖ ^ 2 + ⟪x, δ⟫_ℝ ≤ ‖x‖ * ‖x + δ‖ := by
        have h1 : ⟪x, x + δ⟫_ℝ ≤ ‖x‖ * ‖x + δ‖ := real_inner_le_norm x (x + δ)
        rw [inner_add_right, real_inner_self_eq_norm_sq] at h1
        exact h1
      have hdiv : ‖x‖ + ⟪x, δ⟫_ℝ / ‖x‖ ≤ ‖x + δ‖ := by
        have := div_le_div_of_nonneg_right hcs hx_pos.le
        have hl : (‖x‖ ^ 2 + ⟪x, δ⟫_ℝ) / ‖x‖ = ‖x‖ + ⟪x, δ⟫_ℝ / ‖x‖ := by
          field_simp [hx_pos.ne']
        have hr' : ‖x‖ * ‖x + δ‖ / ‖x‖ = ‖x + δ‖ := by field_simp [hx_pos.ne']
        linarith
      have hmul : -2 * R₀ * ‖x + δ‖ ≤ -2 * R₀ * (‖x‖ + ⟪x, δ⟫_ℝ / ‖x‖) := by nlinarith
      have hexp : ‖x + δ‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, δ⟫_ℝ + ‖δ‖ ^ 2 := norm_add_sq_real x δ
      have hsimp : 2 * ((‖x‖ - R₀) / ‖x‖ * ⟪x, δ⟫_ℝ) =
          2 * ⟪x, δ⟫_ℝ - 2 * R₀ * (⟪x, δ⟫_ℝ / ‖x‖) := by
        field_simp [hx_pos.ne']
      nlinarith

/-- **Borkar–Meyn almost-sure iterate boundedness on Hilbert spaces (`[borkar1997]`).**
Let `x_{n+1} = x_n + α_n • (h (x_n) + ξ_n)` evolve on an arbitrary complete real Hilbert space `E`
and filtered probability space `(Ω, mΩ, μ, ℱ)`. Assume:
- `0 ≤ α_n` and `∑ α_n² < ∞` (note: `∑ α_n` may diverge!);
- linear growth `‖h x‖ ≤ L * (1 + ‖x‖)`;
- **exterior radial dissipativity** `∃ R₀ ≥ 0, ∀ x, R₀ ≤ ‖x‖ → ⟪h x, x⟫ ≤ 0` (which follows from
  `borkar_meyn_radial_dissipativity_of_ode_at_inf` — no monotonicity required inside `ball 0 R₀`!);
- conditionally centered noise `μ[ξ_n | ℱ_n] = 0` with `μ[‖ξ_n‖² | ℱ_n] ≤ A + B * ‖x_n‖²`.

Then almost surely the excess squared radius `(max 0 (‖x_n‖ - R₀))²` converges to a finite limit
and the iterates remain bounded (`BddAbove (Set.range fun n ↦ ‖x n ω‖)`).
Adapted; differs from [borkar1997] in formalization scope. -/
@[main_result, cite borkar1997 "Almost-sure boundedness under exterior radial dissipativity"
  (relation := adapted),
  convergence (problem := general) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness under ∑ α_n² < ∞ and ODE@∞ dissipativity")]
theorem borkar_meyn_almost_sure_bounded {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {h : E → E} {L R₀ A B : ℝ} {α : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hL : 0 ≤ L) (hR₀ : 0 ≤ R₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh_growth : ∀ v : E, ‖h v‖ ≤ L * (1 + ‖v‖))
    (hdiss : ∀ v : E, R₀ ≤ ‖v‖ → ⟪h v, v⟫_ℝ ≤ 0)
    (hα_nn : ∀ n, 0 ≤ α n) (hα_sq : Summable fun n ↦ α n ^ 2)
    (hx_ad : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hξ_lp : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω‖ ^ 2)
    (hupd : ∀ n ω, x (n + 1) ω = x n ω + α n • (h (x n ω) + ξ n ω)) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ (max 0 (‖x n ω‖ - R₀)) ^ 2) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  let g : E → E := fun v ↦ if ‖v‖ ≤ R₀ then 0 else ((‖v‖ - R₀) / ‖v‖) • v
  have hg_norm (v : E) : ‖g v‖ ≤ ‖v‖ := by
    dsimp only [g]
    split_ifs with hv
    · simp
    · have hlt : R₀ < ‖v‖ := not_le.mp hv
      have hvp : 0 < ‖v‖ := lt_of_le_of_lt hR₀ hlt
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hlt.le) hvp.le),
        div_mul_cancel₀ _ hvp.ne']
      linarith
  have hg_diss (v : E) : ⟪g v, h v⟫_ℝ ≤ 0 := by
    dsimp only [g]
    split_ifs with hv
    · simp
    · have hlt : R₀ < ‖v‖ := not_le.mp hv
      have hvp : 0 < ‖v‖ := lt_of_le_of_lt hR₀ hlt
      rw [real_inner_smul_left, real_inner_comm (h v) v]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sub_nonneg.mpr hlt.le) hvp.le) (hdiss v hlt.le)
  have hL2 : ∀ n, MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      have hmaj : MemLp (fun ω ↦ (1 + α n * L) * ‖x n ω‖ + α n * L + α n * ‖ξ n ω‖) 2 μ :=
        ((ih.norm.const_mul (1 + α n * L)).add (memLp_const (α n * L))).add
          ((hξ_lp n).norm.const_mul (α n))
      refine hmaj.of_le ((hx_ad (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have h1 : ‖x (n + 1) ω‖ ≤ (1 + α n * L) * ‖x n ω‖ + α n * L + α n * ‖ξ n ω‖ := by
        rw [hupd n ω]
        have ha : 0 ≤ α n := hα_nn n
        calc ‖x n ω + α n • (h (x n ω) + ξ n ω)‖
            ≤ ‖x n ω‖ + ‖α n • (h (x n ω) + ξ n ω)‖ := norm_add_le _ _
          _ = ‖x n ω‖ + α n * ‖h (x n ω) + ξ n ω‖ := by
              rw [norm_smul, Real.norm_of_nonneg ha]
          _ ≤ ‖x n ω‖ + α n * (‖h (x n ω)‖ + ‖ξ n ω‖) := by
              gcongr; exact norm_add_le _ _
          _ ≤ ‖x n ω‖ + α n * (L * (1 + ‖x n ω‖) + ‖ξ n ω‖) := by
              gcongr; exact hh_growth _
          _ = (1 + α n * L) * ‖x n ω‖ + α n * L + α n * ‖ξ n ω‖ := by ring
      have hr_nn : 0 ≤ (1 + α n * L) * ‖x n ω‖ + α n * L + α n * ‖ξ n ω‖ := by
        have := hα_nn n; positivity
      exact h1.trans_eq (Real.norm_of_nonneg hr_nn).symm
  let V : ℕ → Ω → ℝ := fun n ω ↦ (max 0 (‖x n ω‖ - R₀)) ^ 2
  let a : ℕ → Ω → ℝ := fun n _ ↦ (8 * L ^ 2 + 4 * B) * α n ^ 2
  let b : ℕ → Ω → ℝ := fun n _ ↦ (4 * L ^ 2 + 2 * A + (8 * L ^ 2 + 4 * B) * R₀ ^ 2) * α n ^ 2
  have hVm : StronglyAdapted ℱ V := fun n ↦
    ((continuous_const.max (continuous_norm.sub continuous_const)).pow 2).comp_stronglyMeasurable
      (hx_ad n)
  have hVi (n : ℕ) : Integrable (V n) μ := by
    refine (hL2 n).norm.integrable_sq.mono' ((hVm n).mono (ℱ.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hle : max 0 (‖x n ω‖ - R₀) ≤ ‖x n ω‖ := max_le (norm_nonneg _) (by linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) hle 2
  have hstep (n : ℕ) : μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * V n ω + b n ω - 0 := by
    have hgx_sm : StronglyMeasurable[ℱ n] fun ω ↦ g (x n ω) := by
      have hset : MeasurableSet[ℱ n] {ω | ‖x n ω‖ ≤ R₀} :=
        (hx_ad n).norm.measurable (measurableSet_Iic)
      have hbody : StronglyMeasurable[ℱ n] fun ω ↦ ((‖x n ω‖ - R₀) / ‖x n ω‖) • x n ω :=
        (((hx_ad n).norm.sub stronglyMeasurable_const).div (hx_ad n).norm).smul (hx_ad n)
      exact stronglyMeasurable_const.ite hset hbody
    have hgx_lp : MemLp (fun ω ↦ g (x n ω)) 2 μ :=
      (hL2 n).norm.of_le (hgx_sm.mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          change ‖g (x n ω)‖ ≤ ‖‖x n ω‖‖
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hg_norm _)
    have hcross_int : Integrable (fun ω ↦ ⟪g (x n ω), ξ n ω⟫_ℝ) μ := by
      refine (hgx_lp.norm.integrable_sq.add (hξ_lp n).norm.integrable_sq).mono'
        (hgx_lp.aestronglyMeasurable.inner (hξ_lp n).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      change ‖g (x n ω)‖ * ‖ξ n ω‖ ≤ ‖g (x n ω)‖ ^ 2 + ‖ξ n ω‖ ^ 2
      nlinarith [sq_nonneg (‖g (x n ω)‖ - ‖ξ n ω‖)]
    have hcross_zero : μ[fun ω ↦ ⟪g (x n ω), ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgx_sm hcross_int
        ((hξ_lp n).integrable one_le_two)
      filter_upwards [hpull, hmean n] with ω h1 h2
      change μ[fun ω ↦ ⟪g (x n ω), ξ n ω⟫_ℝ | ℱ n] ω = _ at h1
      change μ[ξ n | ℱ n] ω = 0 at h2
      rw [h1, h2, map_zero, Pi.zero_apply]
    have hnorm_sq_int : Integrable (fun ω ↦ ‖x n ω‖ ^ 2) μ := (hL2 n).norm.integrable_sq
    have hξ2_int : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := (hξ_lp n).norm.integrable_sq
    have hrhs_pt (ω : Ω) :
        V (n + 1) ω ≤
          (V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2)) +
          2 * α n * ⟪g (x n ω), ξ n ω⟫_ℝ +
          2 * α n ^ 2 * ‖ξ n ω‖ ^ 2 := by
      have hsm := excess_radius_sq_smooth_le hR₀ (x n ω) (α n • (h (x n ω) + ξ n ω))
      have heq : x (n + 1) ω = x n ω + α n • (h (x n ω) + ξ n ω) := hupd n ω
      dsimp only [V]
      rw [heq]
      dsimp only at hsm
      rw [real_inner_smul_right, inner_add_right, norm_smul,
        Real.norm_of_nonneg (hα_nn n), mul_pow] at hsm
      have hgd : ⟪g (x n ω), h (x n ω)⟫_ℝ ≤ 0 := hg_diss (x n ω)
      have hsum_sq : ‖h (x n ω) + ξ n ω‖ ^ 2 ≤ 2 * ‖h (x n ω)‖ ^ 2 + 2 * ‖ξ n ω‖ ^ 2 := by
        have ht := norm_add_le (h (x n ω)) (ξ n ω)
        nlinarith [sq_nonneg (‖h (x n ω)‖ - ‖ξ n ω‖),
          norm_nonneg (h (x n ω)), norm_nonneg (ξ n ω),
          norm_nonneg (h (x n ω) + ξ n ω)]
      have hh_sq : ‖h (x n ω)‖ ^ 2 ≤ 2 * L ^ 2 * (1 + ‖x n ω‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hh_growth (x n ω)) 2
        nlinarith [sq_nonneg (1 - ‖x n ω‖), sq_nonneg L]
      nlinarith [hα_nn n, sq_nonneg (α n)]
    have hV_m : StronglyMeasurable[ℱ n] fun ω ↦ V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2) :=
      (hVm n).add (stronglyMeasurable_const.mul
        (stronglyMeasurable_const.add ((hx_ad n).norm.pow 2)))
    have hV_int : Integrable (fun ω ↦ V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2)) μ :=
      (hVi n).add (((integrable_const (1 : ℝ)).add hnorm_sq_int).const_mul _)
    have hm1 := condExp_mono (m := ℱ n) (hVi (n + 1))
      ((hV_int.add (hcross_int.const_mul (2 * α n))).add (hξ2_int.const_mul (2 * α n ^ 2)))
      (ae_of_all _ hrhs_pt)
    have ha1 := condExp_add (hV_int.add (hcross_int.const_mul (2 * α n)))
      (hξ2_int.const_mul (2 * α n ^ 2)) (ℱ n)
    have ha2 := condExp_add hV_int (hcross_int.const_mul (2 * α n)) (ℱ n)
    have hsm1 := condExp_smul (2 * α n) (fun ω ↦ ⟪g (x n ω), ξ n ω⟫_ℝ) (ℱ n) (μ := μ)
    have hsm2 := condExp_smul (2 * α n ^ 2) (fun ω ↦ ‖ξ n ω‖ ^ 2) (ℱ n) (μ := μ)
    have hself : μ[fun ω ↦ V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2) | ℱ n] =
        fun ω ↦ V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2) :=
      condExp_of_stronglyMeasurable (ℱ.le n) hV_m hV_int
    filter_upwards [hm1, ha1, ha2, hsm1, hsm2, hcross_zero, hvar n] with
      ω hm ha1' ha2' hs1 hs2 hc hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha1' ha2' hs1 hs2 hc
    have hce_rhs : μ[(fun ω' ↦ (V n ω' + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω'‖ ^ 2)) +
          2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ + 2 * α n ^ 2 * ‖ξ n ω'‖ ^ 2) | ℱ n] ω =
        V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2) +
          2 * α n * (μ[fun ω' ↦ ⟪g (x n ω'), ξ n ω'⟫_ℝ | ℱ n] ω) +
          2 * α n ^ 2 * (μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω) := by
      have ha1'' : μ[(fun ω' ↦ (V n ω' + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω'‖ ^ 2)) +
            2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ + 2 * α n ^ 2 * ‖ξ n ω'‖ ^ 2) | ℱ n] ω =
          μ[(fun ω' ↦ (V n ω' + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω'‖ ^ 2)) +
            2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ) | ℱ n] ω +
          μ[(fun ω' ↦ 2 * α n ^ 2 * ‖ξ n ω'‖ ^ 2) | ℱ n] ω := ha1'
      have ha2'' : μ[(fun ω' ↦ (V n ω' + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω'‖ ^ 2)) +
            2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ) | ℱ n] ω =
          μ[(fun ω' ↦ V n ω' + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω'‖ ^ 2)) | ℱ n] ω +
          μ[(fun ω' ↦ 2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ) | ℱ n] ω := ha2'
      have hs1'' : μ[(fun ω' ↦ 2 * α n * ⟪g (x n ω'), ξ n ω'⟫_ℝ) | ℱ n] ω =
          2 * α n * μ[fun ω' ↦ ⟪g (x n ω'), ξ n ω'⟫_ℝ | ℱ n] ω := hs1
      have hs2'' : μ[(fun ω' ↦ 2 * α n ^ 2 * ‖ξ n ω'‖ ^ 2) | ℱ n] ω =
          2 * α n ^ 2 * μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω := hs2
      rw [ha1'', ha2'', hself, hs1'', hs2'']
    have hm' : μ[V (n + 1) | ℱ n] ω ≤
        V n ω + 4 * L ^ 2 * α n ^ 2 * (1 + ‖x n ω‖ ^ 2) +
          2 * α n * (μ[fun ω' ↦ ⟪g (x n ω'), ξ n ω'⟫_ℝ | ℱ n] ω) +
          2 * α n ^ 2 * (μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω) := hm.trans_eq hce_rhs
    rw [hc, mul_zero, add_zero] at hm'
    have hnorm_V : ‖x n ω‖ ^ 2 ≤ 2 * V n ω + 2 * R₀ ^ 2 := by
      have hle : ‖x n ω‖ ≤ max 0 (‖x n ω‖ - R₀) + R₀ := by
        linarith [le_max_right (0 : ℝ) (‖x n ω‖ - R₀)]
      have hsq1 : ‖x n ω‖ ^ 2 ≤ (max 0 (‖x n ω‖ - R₀) + R₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      dsimp only [V]
      nlinarith [sq_nonneg (max 0 (‖x n ω‖ - R₀) - R₀)]
    have hv_mul : 2 * α n ^ 2 * (μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω) ≤
        2 * α n ^ 2 * (A + B * ‖x n ω‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have hn_mul : (4 * L ^ 2 + 2 * B) * α n ^ 2 * ‖x n ω‖ ^ 2 ≤
        (4 * L ^ 2 + 2 * B) * α n ^ 2 * (2 * V n ω + 2 * R₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_V (by positivity)
    dsimp only [a, b]
    linarith
  have hbdd := sgd_almost_sure_bounded_of_lyapunov_supermartingale (ℱ := ℱ)
    (V := V) (a := a) (b := b) (c := fun _ _ ↦ 0) (x := x) (p := 0)
    (φ := fun r ↦ (max 0 (r - R₀)) ^ 2)
    hVm (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
    hVi hstep
    (ae_of_all _ fun _ ↦ hα_sq.mul_left _)
    (ae_of_all _ fun _ ↦ hα_sq.mul_left _)
    (fun n ω ↦ by simp [V])
    (fun R ↦ ⟨R₀ + max R 1, fun r hr ↦ by
      by_cases h1 : r - R₀ ≤ 1
      · linarith [le_max_right R 1]
      · have hgt : 1 < r - R₀ := not_le.mp h1
        have hm : max 0 (r - R₀) = r - R₀ := max_eq_right (by linarith)
        rw [hm] at hr
        have hsq : r - R₀ ≤ (r - R₀) ^ 2 := by nlinarith
        linarith [le_max_left R 1]⟩)
  filter_upwards [hbdd] with ω ⟨hlim, _, hrange⟩
  exact ⟨hlim, hrange⟩

end BorkarMeyn

/-! ### Part 2: Removing critic (`hA_*`, `hwStar_lip`) and actor (`hF₁_bar_mono`) gaps -/

section LinearTDCritic

variable {E₁ E₂ H : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected linear `TD(λ)` critic stiffness matrix `A(θ) = Φ* (I - γ P_λ(θ)) Φ`. -/
noncomputable def projectedTDOperator (Φ : E₂ →L[ℝ] H) (P : E₁ → H →L[ℝ] H) (γ lam : ℝ)
    (θ : E₁) : E₂ →L[ℝ] E₂ :=
  Φ.adjoint.comp ((ContinuousLinearMap.id ℝ H - γ • tdLambdaKernel (P θ) γ lam).comp Φ)

private lemma norm_tdLambdaKernel_le_bound (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    ‖tdLambdaKernel P γ lam‖ ≤ (1 - lam) / (1 - γ * lam) := by
  dsimp only [tdLambdaKernel]
  rw [dite_eq_left ⟨hP, hγ0, hγ1, hl0, hl1⟩]
  exact LinearMap.mkContinuous_norm_le _ (div_nonneg (sub_nonneg.mpr hl1.le) (by nlinarith)) _

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] in
/-- **Derivation of `hA_mono`, `hA_bound`, `hA_cont`, and `hwStar_lip` for linear `TD(λ)` critics.**
Directly derives all four critic regularity hypotheses consumed by `two_timescale_ac_*` from
`td_lambda_operator_coercive` and the resolvent perturbation identity (no matrix inversion
required).
Adapted from [tsitsiklis1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite tsitsiklis1997 "Lemma 7, linear TD(λ) critic coercivity and sensitivity"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)]
theorem linear_td_critic_hypotheses_of_feature_map
    (Φ : E₂ →L[ℝ] H) (P : E₁ → H →L[ℝ] H) (hP : ∀ θ, ‖P θ‖ ≤ 1)
    {γ lam σmin σmax L_A L_b M_b : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hσmin : 0 < σmin) (hσmin_le : ∀ d : E₂, σmin * ‖d‖ ≤ ‖Φ d‖)
    (hσmax : 0 ≤ σmax) (hσmax_le : ∀ d : E₂, ‖Φ d‖ ≤ σmax * ‖d‖)
    (hL_A : 0 ≤ L_A) (hL_b : 0 ≤ L_b) (hM_b : 0 ≤ M_b)
    (hA_lip : ∀ θ₁ θ₂, ‖projectedTDOperator Φ P γ lam θ₁ -
      projectedTDOperator Φ P γ lam θ₂‖ ≤ L_A * ‖θ₁ - θ₂‖)
    {b : E₁ → E₂} {wStar : E₁ → E₂}
    (hsol : ∀ θ, projectedTDOperator Φ P γ lam θ (wStar θ) = b θ)
    (hb_bd : ∀ θ, ‖b θ‖ ≤ M_b)
    (hb_lip : ∀ θ₁ θ₂, ‖b θ₁ - b θ₂‖ ≤ L_b * ‖θ₁ - θ₂‖) :
    let A := projectedTDOperator Φ P γ lam
    let κ₂ := (1 - tdLambdaModulus γ lam) * σmin ^ 2
    let L₂ := (1 + tdLambdaModulus γ lam) * σmax ^ 2
    let L_w := (L_b + L_A * (M_b / κ₂)) / κ₂
    0 < κ₂ ∧ 0 ≤ L₂ ∧ 0 ≤ L_w ∧
    Continuous A ∧
    (∀ θ d, κ₂ * ‖d‖ ^ 2 ≤ ⟪A θ d, d⟫_ℝ) ∧
    (∀ θ, ‖A θ‖ ≤ L₂) ∧
    (∀ θ₁ θ₂, ‖wStar θ₁ - wStar θ₂‖ ≤ L_w * ‖θ₁ - θ₂‖) := by
  intro A κ₂ L₂ L_w
  have hκ_lt1 : tdLambdaModulus γ lam < 1 := tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le
  have hκ_nn : 0 ≤ tdLambdaModulus γ lam := tdLambdaModulus_nonneg hγ0 hγ1 hl0 hl1.le
  have hκ₂_pos : 0 < κ₂ := mul_pos (sub_pos.mpr hκ_lt1) (sq_pos_of_pos hσmin)
  have hL₂_nn : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hL_w_nn : 0 ≤ L_w := by dsimp only [L_w]; positivity
  have hA_cont : Continuous A :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_A, hL_A⟩) fun θ₁ θ₂ ↦ by
      change dist (A θ₁) (A θ₂) ≤ L_A * dist θ₁ θ₂
      simpa only [dist_eq_norm] using hA_lip θ₁ θ₂).continuous
  have hA_mono (θ : E₁) (d : E₂) : κ₂ * ‖d‖ ^ 2 ≤ ⟪A θ d, d⟫_ℝ := by
    change κ₂ * ‖d‖ ^ 2 ≤ ⟪Φ.adjoint (Φ d - γ • tdLambdaKernel (P θ) γ lam (Φ d)), d⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hco := td_lambda_operator_coercive (P θ) (hP θ) hγ0 hγ1 hl0 hl1 (Φ d)
    have hsq : σmin ^ 2 * ‖d‖ ^ 2 ≤ ‖Φ d‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hσmin_le d) 2
    nlinarith [sub_nonneg.mpr hκ_lt1.le]
  have hA_bound (θ : E₁) : ‖A θ‖ ≤ L₂ := by
    have hΦn : ‖Φ‖ ≤ σmax := ContinuousLinearMap.opNorm_le_bound Φ hσmax hσmax_le
    have hΦan : ‖Φ.adjoint‖ ≤ σmax := by rwa [ContinuousLinearMap.adjoint.norm_map]
    have hkn : ‖ContinuousLinearMap.id ℝ H - γ • tdLambdaKernel (P θ) γ lam‖ ≤
        1 + tdLambdaModulus γ lam := by
      calc ‖ContinuousLinearMap.id ℝ H - γ • tdLambdaKernel (P θ) γ lam‖
          ≤ ‖ContinuousLinearMap.id ℝ H‖ + ‖γ • tdLambdaKernel (P θ) γ lam‖ := norm_sub_le _ _
        _ ≤ 1 + γ * ‖tdLambdaKernel (P θ) γ lam‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ0]
            exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
        _ ≤ 1 + γ * ((1 - lam) / (1 - γ * lam)) := by
            gcongr; exact norm_tdLambdaKernel_le_bound (P θ) (hP θ) hγ0 hγ1 hl0 hl1
        _ = 1 + tdLambdaModulus γ lam := by dsimp only [tdLambdaModulus]; ring
    calc ‖A θ‖
        ≤ ‖Φ.adjoint‖ * ‖(ContinuousLinearMap.id ℝ H - γ • tdLambdaKernel (P θ) γ lam).comp Φ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Φ.adjoint‖ * (‖ContinuousLinearMap.id ℝ H - γ • tdLambdaKernel (P θ) γ lam‖ * ‖Φ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ σmax * ((1 + tdLambdaModulus γ lam) * σmax) := by gcongr
      _ = L₂ := by dsimp only [L₂]; ring
  have hwStar_bd (θ : E₁) : ‖wStar θ‖ ≤ M_b / κ₂ := by
    have h1 : κ₂ * ‖wStar θ‖ ^ 2 ≤ M_b * ‖wStar θ‖ := by
      calc κ₂ * ‖wStar θ‖ ^ 2 ≤ ⟪A θ (wStar θ), wStar θ⟫_ℝ := hA_mono θ (wStar θ)
        _ = ⟪b θ, wStar θ⟫_ℝ := by rw [hsol θ]
        _ ≤ ‖b θ‖ * ‖wStar θ‖ := real_inner_le_norm _ _
        _ ≤ M_b * ‖wStar θ‖ := mul_le_mul_of_nonneg_right (hb_bd θ) (norm_nonneg _)
    by_cases h0 : ‖wStar θ‖ = 0
    · rw [h0]; exact div_nonneg hM_b hκ₂_pos.le
    · have hp : 0 < ‖wStar θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀ hκ₂_pos]; nlinarith
  have hwStar_lip (θ₁ θ₂ : E₁) : ‖wStar θ₁ - wStar θ₂‖ ≤ L_w * ‖θ₁ - θ₂‖ := by
    set d := wStar θ₁ - wStar θ₂
    have hres : A θ₁ d = (b θ₁ - b θ₂) - (A θ₁ - A θ₂) (wStar θ₂) := by
      dsimp only [d]
      rw [map_sub, hsol θ₁, sub_apply, hsol θ₂]
      abel
    have h1 : κ₂ * ‖d‖ ^ 2 ≤ (L_b + L_A * (M_b / κ₂)) * ‖θ₁ - θ₂‖ * ‖d‖ := by
      calc κ₂ * ‖d‖ ^ 2 ≤ ⟪A θ₁ d, d⟫_ℝ := hA_mono θ₁ d
        _ ≤ ‖A θ₁ d‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (‖b θ₁ - b θ₂‖ + ‖(A θ₁ - A θ₂) (wStar θ₂)‖) * ‖d‖ := by
            rw [hres]; gcongr; exact norm_sub_le _ _
        _ ≤ (L_b * ‖θ₁ - θ₂‖ + (L_A * ‖θ₁ - θ₂‖) * (M_b / κ₂)) * ‖d‖ := by
            gcongr
            · exact hb_lip θ₁ θ₂
            · exact ((A θ₁ - A θ₂).le_opNorm _).trans
                (mul_le_mul (hA_lip θ₁ θ₂) (hwStar_bd θ₂) (norm_nonneg _) (by positivity))
        _ = (L_b + L_A * (M_b / κ₂)) * ‖θ₁ - θ₂‖ * ‖d‖ := by ring
    by_cases h0 : ‖d‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      dsimp only [L_w]
      have hmul : κ₂ * ‖d‖ ≤ (L_b + L_A * (M_b / κ₂)) * ‖θ₁ - θ₂‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ₂_pos]
      linarith
  exact ⟨hκ₂_pos, hL₂_nn, hL_w_nn, hA_cont, hA_mono, hA_bound, hwStar_lip⟩

/-- **Two-timescale linear-`TD(λ)` Actor–Critic almost-sure convergence (`15.21`, `[konda2003]`).**
Eliminates `hA_mono`, `hA_bound`, `hA_cont`, and `hwStar_lip` from
`two_timescale_ac_almost_sure_convergence` by deriving them directly from
`linear_td_critic_hypotheses_of_feature_map`.
Adapted; differs from [konda2003] in formalization scope. -/
@[main_result, cite konda2003 "Theorem 4.1, two-timescale linear-TD AC convergence"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure convergence to (θStar, wStar θStar)")]
theorem two_timescale_linear_td_ac_almost_sure_convergence {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {θStar : E₁}
    (Φ : E₂ →L[ℝ] H) (P : E₁ → H →L[ℝ] H) (hP : ∀ θ, ‖P θ‖ ≤ 1)
    {γ lam σmin σmax L_A L_b M_b L₁ L₁₂ κ₁ σ₁ σ₂ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hσmin : 0 < σmin) (hσmin_le : ∀ d : E₂, σmin * ‖d‖ ≤ ‖Φ d‖)
    (hσmax : 0 ≤ σmax) (hσmax_le : ∀ d : E₂, ‖Φ d‖ ≤ σmax * ‖d‖)
    (hL_A : 0 ≤ L_A) (hL_b : 0 ≤ L_b) (hM_b : 0 ≤ M_b)
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hκ₁ : 0 < κ₁)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hA_lip : ∀ θ₁ θ₂, ‖projectedTDOperator Φ P γ lam θ₁ -
      projectedTDOperator Φ P γ lam θ₂‖ ≤ L_A * ‖θ₁ - θ₂‖)
    {b : E₁ → E₂} {wStar : E₁ → E₂}
    (hsol : ∀ θ, projectedTDOperator Φ P γ lam θ (wStar θ) = b θ)
    (hb_bd : ∀ θ, ‖b θ‖ ≤ M_b)
    (hb_lip : ∀ θ₁ θ₂, ‖b θ₁ - b θ₂‖ ≤ L_b * ‖θ₁ - θ₂‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - θStar‖ ^ 2 ≤ ⟪F₁ u (wStar u), u - θStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (wStar u)‖ ≤ L₁ * ‖u - θStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (wStar u)‖ ≤ L₁₂ * ‖v - wStar u‖)
    (α β : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hβL : ∀ k, β k * ((1 + tdLambdaModulus γ lam) * σmax ^ 2) ^ 2 ≤
      (1 - tdLambdaModulus γ lam) * σmin ^ 2)
    (hβκ : ∀ k, β k * ((1 - tdLambdaModulus γ lam) * σmin ^ 2) ≤ 1)
    (hα_div : ¬ Summable α) (hα_sq : Summable fun k ↦ α k ^ 2)
    (hβ_sq : Summable fun k ↦ β k ^ 2) (hα2_β : Summable fun k ↦ α k ^ 2 / β k)
    (hα_β_tend : Tendsto (fun k ↦ α k / β k) atTop (𝓝 0))
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (w₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_sq : ∀ n, MemLp (ξ₁ n) 2 μ) (hξ₂_sq : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0) (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let z := twoTimescaleSA F₁ (linearCriticOp (projectedTDOperator Φ P γ lam) wStar)
      α β ξ₁ ξ₂ θ₀ w₀
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (z n ω).1) atTop (𝓝 θStar) ∧
        Tendsto (fun n ↦ (z n ω).2) atTop (𝓝 (wStar θStar)) := by
  obtain ⟨hκ₂_pos, hL₂_nn, hL_w_nn, hA_cont, hA_mono, hA_bound, hwStar_lip⟩ :=
    linear_td_critic_hypotheses_of_feature_map Φ P hP hγ0 hγ1 hl0 hl1 hσmin hσmin_le
      hσmax hσmax_le hL_A hL_b hM_b hA_lip hsol hb_bd hb_lip
  exact two_timescale_ac_almost_sure_convergence hL₁ hL₁₂ hL₂_nn hL_w_nn hκ₁ hκ₂_pos
    hF₁_cont hA_cont hwStar_lip hF₁_bar_mono hF₁_bar_lip hF₁_coup hA_mono hA_bound
    α β hα_pos hβ_pos hβL hβκ hα_div hα_sq hβ_sq hα2_β hα_β_tend ξ₁ ξ₂ θ₀ w₀
    hξ₁_m hξ₂_m hξ₁_sq hξ₂_sq hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var

omit [CompleteSpace E₁] in
/-- **Nonconvex two-timescale Actor–Critic `O(1 / √T)` stationarity rate without `hF₁_bar_mono`
(`15.20`–`15.21`, `[konda2003]`).**
Completely removes the actor strong monotonicity hypothesis `hF₁_bar_mono` for smooth nonconvex
policy objectives `J : E₁ → ℝ` (`IsSmoothGrad J g L`), combining `actor_critic_gradient_norm_bound`
with `actor_critic_tracking_error_le` under tuned step sizes `α = c_α / √T`, `β = c_β / √T`.
Adapted; differs from [konda2003] in formalization scope. -/
@[main_result, cite konda2003 "Nonconvex actor-critic stationarity without actor monotonicity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation) (rate := "O(1/√T)")]
theorem two_timescale_ac_nonconvex_stationarity_rate {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : E₁ → ℝ} {g : E₁ → E₁} {L Jstar L_b σ c_α c_β c_ρ c_d σ_c : ℝ}
    {T : ℕ} (hT : 0 < T)
    (hL : 0 < L) (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hc_ρ : 0 < c_ρ) (hc_d : 0 ≤ c_d)
    (hαL : (c_α / Real.sqrt (T : ℝ)) * L ≤ 1 / 2)
    (hβρ : c_ρ * (c_β / Real.sqrt (T : ℝ)) ≤ 1)
    (hsmooth : IsSmoothGrad J g L) (hJ_lo : ∀ θ, Jstar ≤ J θ)
    (θ b e ξ : ℕ → Ω → E₁)
    (hupd : ∀ t ω, θ (t + 1) ω =
      θ t ω - (c_α / Real.sqrt (T : ℝ)) • (g (θ t ω) + b t ω + ξ t ω))
    (hbias : ∀ t ω, ‖b t ω‖ ≤ L_b * ‖e t ω‖)
    (hJ_int : ∀ t, Integrable (fun ω ↦ J (θ t ω)) μ)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g (θ t ω)‖ ^ 2) μ)
    (he_int : ∀ t, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ)
    (hξ_int : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hcross_int : ∀ t, Integrable (fun ω ↦ ⟪g (θ t ω), ξ t ω⟫_ℝ) μ)
    (horth : ∀ t, ∫ ω, ⟪g (θ t ω), ξ t ω⟫_ℝ ∂μ = 0)
    (hvar : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hcritic : ∀ t, (∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) ≤
      (1 - c_ρ * (c_β / Real.sqrt (T : ℝ))) * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) +
        c_d * (c_α / Real.sqrt (T : ℝ)) ^ 2 + (c_β / Real.sqrt (T : ℝ)) ^ 2 * σ_c ^ 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ ≤
      (2 * (∫ ω, J (θ 0 ω) ∂μ - Jstar) / c_α +
        L_b ^ 2 * ((∫ ω, ‖e 0 ω‖ ^ 2 ∂μ) / (c_ρ * c_β) +
          (c_d * c_α ^ 2 + c_β ^ 2 * σ_c ^ 2) / (c_ρ * c_β)) +
        2 * L * c_α * σ ^ 2) / Real.sqrt (T : ℝ) := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTR
  have hα : 0 < c_α / Real.sqrt (T : ℝ) := div_pos hc_α hsqT
  have hβ : 0 < c_β / Real.sqrt (T : ℝ) := div_pos hc_β hsqT
  have hactor := actor_critic_gradient_norm_bound hL hα hαL hsmooth hJ_lo θ b e ξ hupd hbias
    hJ_int hg_int he_int hξ_int hcross_int horth hvar hT
  have htr := (actor_critic_tracking_error_le (mul_pos hc_ρ hβ) hβρ
    (mul_nonneg hc_d (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg σ_c))
    (fun t ↦ ∫ ω, ‖e t ω‖ ^ 2 ∂μ) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hcritic).2 hT
  have hmul := mul_le_mul_of_nonneg_left htr (sq_nonneg L_b)
  have hsq_eq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTR.le
  have hcomb :
      2 * (∫ ω, J (θ 0 ω) ∂μ - Jstar) / ((c_α / Real.sqrt (T : ℝ)) * (T : ℝ)) +
        L_b ^ 2 * ((∫ ω, ‖e 0 ω‖ ^ 2 ∂μ) / (c_ρ * (c_β / Real.sqrt (T : ℝ)) * (T : ℝ)) +
          (c_d * (c_α / Real.sqrt (T : ℝ)) ^ 2 + (c_β / Real.sqrt (T : ℝ)) ^ 2 * σ_c ^ 2) /
            (c_ρ * (c_β / Real.sqrt (T : ℝ)))) +
        2 * L * (c_α / Real.sqrt (T : ℝ)) * σ ^ 2 =
      (2 * (∫ ω, J (θ 0 ω) ∂μ - Jstar) / c_α +
        L_b ^ 2 * ((∫ ω, ‖e 0 ω‖ ^ 2 ∂μ) / (c_ρ * c_β) +
          (c_d * c_α ^ 2 + c_β ^ 2 * σ_c ^ 2) / (c_ρ * c_β)) +
        2 * L * c_α * σ ^ 2) / Real.sqrt (T : ℝ) := by
    field_simp [hsqT.ne', hTR.ne', hc_α.ne', hc_β.ne', hc_ρ.ne']
    rw [hsq_eq]
    ring
  linarith

end LinearTDCritic

end OptimizationDynamics.RL.BorkarMeynActorCritic
