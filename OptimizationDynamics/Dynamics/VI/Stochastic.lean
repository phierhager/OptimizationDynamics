/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Prox.Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Meta.Provenance

/-!
# Stochastic variational inequalities (`7.06`)

Develops stochastic variational inequalities `VI(F, C)` on **arbitrary complete real Hilbert spaces
`H`** (no `FiniteDimensional`, `EuclideanSpace`, or `Fintype` restrictions):

1. **Projected Robbins–Monro stochastic VI (`[robbins1951]`, `[robbins1971]`):**
   - `stochastic_vi_projected_rm_ae_convergence`: almost-sure convergence of projected iterates
     `x (n + 1) ω = P (x n ω - γ n • (F (x n ω) + ξ n ω))` to a constrained VI solution `x⋆ ∈ C`
     (allowing nonzero boundary field `F x⋆ ≠ 0`), under one-point strong monotonicity, linear
     growth relative to `x⋆`, martingale-difference noise with conditional variance
     `μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - x⋆‖²`, and `∑ γ n = ∞`, `∑ γ n² < ∞`.
   - `stochastic_vi_projected_rm_l2_rate`: non-asymptotic `L²` tracking bound for constant stepsize
     `γ > 0` with explicit geometric contraction `(1 - 2 κ γ + 4 L² γ²)^n` and variance floor.
2. **Sample Average Approximation (SAA) consistency (`[facchinei2004]`, `[juditsky2011]`):**
   - `stochastic_vi_saa_error_bound_and_l2`: deterministic error inequality
     `κ * ‖x_N - x⋆‖ ≤ ‖F_N x⋆ - F x⋆‖` for empirical strongly monotone VIs, implying strong
     consistency and explicit `O(σ² / (κ² N))` `L²` error for uncorrelated centered noise.
   - `stochastic_vi_saa_compact_consistency`: general non-strongly-monotone SAA consistency on any
     compact convex subset `C ⊆ H` under uniform convergence `F_N → F` on `C`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

section ProjectedRobbinsMonro

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

omit [CompleteSpace H] in
/-- One-step deterministic expansion for projected stochastic VI iterates around a constrained
VI solution `xStar ∈ C`, allowing nonzero boundary field `F xStar ≠ 0`. -/
private lemma norm_proj_sub_smul_sq_le {C : Set H} {P F : H → H} {xStar u w : H}
    {κ L γ : ℝ} (hP : IsMetricProjection C P)
    (hsol : IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar)
    (hu : u ∈ C) (hγ : 0 ≤ γ)
    (hmono : κ * ‖u - xStar‖ ^ 2 ≤ ⟪F u - F xStar, u - xStar⟫_ℝ)
    (hlip : ‖F u - F xStar‖ ≤ L * ‖u - xStar‖) :
    ‖P (u - γ • (F u + w)) - xStar‖ ^ 2 ≤
      (1 - 2 * κ * γ + 4 * L ^ 2 * γ ^ 2) * ‖u - xStar‖ ^ 2 -
        2 * γ * ⟪u - xStar, w⟫_ℝ + 2 * γ ^ 2 * ‖w‖ ^ 2 + 4 * γ ^ 2 * ‖F xStar‖ ^ 2 := by
  have hproj : ‖P (u - γ • (F u + w)) - xStar‖ ≤ ‖u - γ • (F u + w) - xStar‖ := by
    have := hP.norm_sub_le (u - γ • (F u + w)) xStar
    rwa [hP.apply_of_mem hsol.1] at this
  have hsq : ‖P (u - γ • (F u + w)) - xStar‖ ^ 2 ≤ ‖(u - xStar) - γ • (F u + w)‖ ^ 2 := by
    rw [show (u - xStar) - γ • (F u + w) = u - γ • (F u + w) - xStar by abel]
    exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hvi : 0 ≤ ⟪F xStar, u - xStar⟫_ℝ := by
    simpa only [innerSL_apply_apply] using hsol.2 hu
  have hmono' : κ * ‖u - xStar‖ ^ 2 ≤ ⟪F u, u - xStar⟫_ℝ := by
    rw [inner_sub_left] at hmono; linarith
  have hFu_sq : ‖F u‖ ^ 2 ≤ 2 * L ^ 2 * ‖u - xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2 := by
    have htri : ‖F u‖ ≤ ‖F u - F xStar‖ + ‖F xStar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F u - F xStar) (F xStar)
    have h1 : ‖F u‖ ≤ L * ‖u - xStar‖ + ‖F xStar‖ := htri.trans (by linarith)
    nlinarith [sq_nonneg (L * ‖u - xStar‖ - ‖F xStar‖), norm_nonneg (F u)]
  have hsum_sq : ‖F u + w‖ ^ 2 ≤ 2 * ‖F u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have htri : ‖F u + w‖ ≤ ‖F u‖ + ‖w‖ := norm_add_le _ _
    nlinarith [sq_nonneg (‖F u‖ - ‖w‖), norm_nonneg (F u + w)]
  have hexp : ‖(u - xStar) - γ • (F u + w)‖ ^ 2 =
      ‖u - xStar‖ ^ 2 - 2 * γ * ⟪F u, u - xStar⟫_ℝ - 2 * γ * ⟪u - xStar, w⟫_ℝ +
        γ ^ 2 * ‖F u + w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, mul_pow, inner_smul_right,
      inner_add_right, real_inner_comm (u - xStar) (F u)]
    ring
  calc ‖P (u - γ • (F u + w)) - xStar‖ ^ 2
      ≤ ‖(u - xStar) - γ • (F u + w)‖ ^ 2 := hsq
    _ = ‖u - xStar‖ ^ 2 - 2 * γ * ⟪F u, u - xStar⟫_ℝ - 2 * γ * ⟪u - xStar, w⟫_ℝ +
          γ ^ 2 * ‖F u + w‖ ^ 2 := hexp
    _ ≤ ‖u - xStar‖ ^ 2 - 2 * γ * (κ * ‖u - xStar‖ ^ 2) - 2 * γ * ⟪u - xStar, w⟫_ℝ +
          γ ^ 2 * (2 * (2 * L ^ 2 * ‖u - xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2) + 2 * ‖w‖ ^ 2) := by
        have h1 : 2 * γ * (κ * ‖u - xStar‖ ^ 2) ≤ 2 * γ * ⟪F u, u - xStar⟫_ℝ :=
          mul_le_mul_of_nonneg_left hmono' (by positivity)
        have h2 : γ ^ 2 * ‖F u + w‖ ^ 2 ≤
            γ ^ 2 * (2 * (2 * L ^ 2 * ‖u - xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2) + 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hsum_sq, hFu_sq]) (sq_nonneg γ)
        linarith
    _ = (1 - 2 * κ * γ + 4 * L ^ 2 * γ ^ 2) * ‖u - xStar‖ ^ 2 -
          2 * γ * ⟪u - xStar, w⟫_ℝ + 2 * γ ^ 2 * ‖w‖ ^ 2 + 4 * γ ^ 2 * ‖F xStar‖ ^ 2 := by
        ring

omit [CompleteSpace H] in
private lemma memLp_two_proj_step {C : Set H} {P F : H → H} {xStar : H} {L γ : ℝ}
    {v w y : Ω → H} (hP : IsMetricProjection C P) (hsol_mem : xStar ∈ C)
    (hlip : ∀ u ∈ C, ‖F u - F xStar‖ ≤ L * ‖u - xStar‖)
    (hmem : ∀ ω, v ω ∈ C) (hy_m : AEStronglyMeasurable y μ)
    (hupdate : ∀ ω, y ω = P (v ω - γ • (F (v ω) + w ω)))
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) [IsFiniteMeasure μ] :
    MemLp y 2 μ := by
  have hsub : MemLp (fun ω ↦ y ω - xStar) 2 μ := by
    refine MemLp.mono' (g := fun ω ↦
      (1 + |γ| * L) * ‖v ω - xStar‖ + |γ| * ‖w ω‖ + |γ| * ‖F xStar‖) ?_
      (hy_m.sub aestronglyMeasurable_const) ?_
    · exact (((hv.sub (memLp_const xStar)).norm.const_mul _).add
        (hw.norm.const_mul _)).add (memLp_const _)
    · refine ae_of_all _ fun ω ↦ ?_
      rw [hupdate ω]
      calc ‖P (v ω - γ • (F (v ω) + w ω)) - xStar‖
          ≤ ‖(v ω - xStar) - γ • (F (v ω) + w ω)‖ := by
            have := hP.norm_sub_le (v ω - γ • (F (v ω) + w ω)) xStar
            rw [hP.apply_of_mem hsol_mem] at this
            simpa only [sub_right_comm] using this
        _ ≤ ‖v ω - xStar‖ + ‖γ • (F (v ω) + w ω)‖ := norm_sub_le _ _
        _ = ‖v ω - xStar‖ + |γ| * ‖F (v ω) + w ω‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v ω - xStar‖ + |γ| * (‖F (v ω) - F xStar‖ + ‖F xStar‖ + ‖w ω‖) := by
            gcongr
            calc ‖F (v ω) + w ω‖ ≤ ‖F (v ω)‖ + ‖w ω‖ := norm_add_le _ _
              _ ≤ ‖F (v ω) - F xStar‖ + ‖F xStar‖ + ‖w ω‖ := by
                have htri := norm_add_le (F (v ω) - F xStar) (F xStar)
                rw [sub_add_cancel] at htri; linarith
        _ ≤ ‖v ω - xStar‖ + |γ| * (L * ‖v ω - xStar‖ + ‖F xStar‖ + ‖w ω‖) := by
            gcongr; exact hlip (v ω) (hmem ω)
        _ = (1 + |γ| * L) * ‖v ω - xStar‖ + |γ| * ‖w ω‖ + |γ| * ‖F xStar‖ := by ring
  have hy_eq : y = (fun ω ↦ y ω - xStar) + fun _ ↦ xStar :=
    funext fun ω ↦ (sub_add_cancel (y ω) xStar).symm
  rw [hy_eq]
  exact hsub.add (memLp_const xStar)

private lemma condExp_proj_vi_step_le [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {C : Set H} {P F : H → H} {xStar : H} {κ L A B γ : ℝ}
    {v w y : Ω → H} (hP : IsMetricProjection C P)
    (hsol : IsVISolution (fun u ↦ innerSL ℝ (F u)) C xStar)
    (hγ : 0 ≤ γ) (hmono : ∀ u ∈ C, κ * ‖u - xStar‖ ^ 2 ≤ ⟪F u - F xStar, u - xStar⟫_ℝ)
    (hlip : ∀ u ∈ C, ‖F u - F xStar‖ ≤ L * ‖u - xStar‖)
    (hmem : ∀ ω, v ω ∈ C) (hvm : StronglyMeasurable[m] v)
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hy : Integrable (fun ω ↦ ‖y ω - xStar‖ ^ 2) μ)
    (hupdate : ∀ ω, y ω = P (v ω - γ • (F (v ω) + w ω)))
    (hmean : μ[w | m] =ᵐ[μ] 0)
    (hvar : μ[fun ω ↦ ‖w ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ A + B * ‖v ω - xStar‖ ^ 2) :
    μ[fun ω ↦ ‖y ω - xStar‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦
      (1 + (4 * L ^ 2 + 2 * B) * γ ^ 2) * ‖v ω - xStar‖ ^ 2 +
        (4 * ‖F xStar‖ ^ 2 + 2 * A) * γ ^ 2 - 2 * κ * γ * ‖v ω - xStar‖ ^ 2 := by
  set c : ℝ := 1 - 2 * κ * γ + 4 * L ^ 2 * γ ^ 2
  set d : ℝ := 4 * γ ^ 2 * ‖F xStar‖ ^ 2
  set V : Ω → ℝ := fun ω ↦ ‖v ω - xStar‖ ^ 2
  set I : Ω → ℝ := fun ω ↦ ⟪v ω - xStar, w ω⟫_ℝ
  set W : Ω → ℝ := fun ω ↦ ‖w ω‖ ^ 2
  have hVi : Integrable V μ := (hv.sub (memLp_const xStar)).norm.integrable_sq
  have hIi : Integrable I μ := by
    have hprod := (hv.sub (memLp_const xStar)).norm.integrable_mul hw.norm
    exact hprod.mono' (((hvm.mono hm).sub stronglyMeasurable_const).aestronglyMeasurable.inner
      hw.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hWi : Integrable W μ := hw.norm.integrable_sq
  have hVm : StronglyMeasurable[m] V := ((hvm.sub stronglyMeasurable_const).norm).pow 2
  have hI0 : μ[I | m] =ᵐ[μ] 0 := by
    have hpull : μ[I | m] =ᵐ[μ] fun ω ↦ ⟪v ω - xStar, (μ[w | m]) ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hvm.sub stronglyMeasurable_const)
        hIi (hw.integrable one_le_two)
    filter_upwards [hpull, hmean] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, inner_zero_right, Pi.zero_apply]
  have hmaj_int : Integrable (c • V + ((-(2 * γ)) • I + ((2 * γ ^ 2) • W + fun _ ↦ d))) μ :=
    (hVi.smul c).add ((hIi.smul _).add ((hWi.smul _).add (integrable_const d)))
  have hpt : (fun ω ↦ ‖y ω - xStar‖ ^ 2) ≤ᵐ[μ]
      c • V + ((-(2 * γ)) • I + ((2 * γ ^ 2) • W + fun _ ↦ d)) :=
    ae_of_all _ fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, V, I, W, hupdate ω]
      have := norm_proj_sub_smul_sq_le (w := w ω) hP hsol (hmem ω) hγ
        (hmono (v ω) (hmem ω)) (hlip (v ω) (hmem ω))
      linarith
  have hmaj : μ[c • V + ((-(2 * γ)) • I + ((2 * γ ^ 2) • W + fun _ ↦ d)) | m] =ᵐ[μ]
      c • V + ((-(2 * γ)) • μ[I | m] + ((2 * γ ^ 2) • μ[W | m] + fun _ ↦ d)) := by
    refine (condExp_add (hVi.smul c) ((hIi.smul _).add ((hWi.smul _).add (integrable_const d)))
      m).trans ?_
    rw [condExp_of_stronglyMeasurable hm (hVm.const_smul c) (hVi.smul c)]
    refine EventuallyEq.add (EventuallyEq.refl _ _) ?_
    refine (condExp_add (hIi.smul _) ((hWi.smul _).add (integrable_const d)) m).trans ?_
    refine (condExp_smul _ _ _).add ?_
    refine (condExp_add (hWi.smul _) (integrable_const d) m).trans ?_
    rw [condExp_const hm d]
    exact (condExp_smul _ _ _).add (EventuallyEq.refl _ _)
  filter_upwards [condExp_mono hy hmaj_int hpt, hmaj, hI0, hvar] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 h3
  rw [h2, h3] at h1
  have h4' : 2 * γ ^ 2 * (μ[W | m]) ω ≤ 2 * γ ^ 2 * (A + B * V ω) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  simp only [V, c, d] at h1 h4' ⊢
  nlinarith

/-- **Projected Robbins–Monro almost-sure convergence for stochastic VIs (`7.06`, [robbins1951],
[robbins1971]).** On an arbitrary complete real Hilbert space `H`, let `C` be closed convex with
metric projection `P`, let `xStar ∈ C` solve `VI(F, C)` (allowing nonzero boundary field `F xStar`),
and let `F` be `κ`-strongly monotone at `xStar` with linear growth relative to `xStar` on `C`. If
the projected stochastic iterates `x (n + 1) = P (x n - γ n • (F (x n) + ξ n))` have conditionally
centered noise with `μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - xStar‖²` and Robbins–Monro stepsizes
`∑ γ n = ∞`, `∑ γ n² < ∞`, then `x n → xStar` almost surely. This differs from [robbins1951]
by working on constrained closed convex subsets of arbitrary real Hilbert spaces with nonzero
boundary VI fields. -/
@[main_result, cite robbins1971 "Almost-supermartingale convergence for projected stochastic VI"
  (relation := adapted)]
theorem stochastic_vi_projected_rm_ae_convergence [IsFiniteMeasure μ]
    {C : Set H} {P F : H → H} {xStar : H} {κ L A B : ℝ} {γ : ℕ → ℝ} {x ξ : ℕ → Ω → H}
    (hP : IsMetricProjection C P) (hsol : IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar)
    (hκ : 0 < κ)
    (hmono : ∀ u ∈ C, κ * ‖u - xStar‖ ^ 2 ≤ ⟪F u - F xStar, u - xStar⟫_ℝ)
    (hlip : ∀ u ∈ C, ‖F u - F xStar‖ ≤ L * ‖u - xStar‖)
    (hγ : ∀ n, 0 ≤ γ n) (hγs : ¬ Summable γ) (hγ2 : Summable fun n ↦ γ n ^ 2)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ) (hx0_mem : ∀ ω, x 0 ω ∈ C)
    (hupdate : ∀ n ω, x (n + 1) ω = P (x n ω - γ n • (F (x n ω) + ξ n ω)))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) := by
  have hmem : ∀ n ω, x n ω ∈ C := by
    intro n ω
    cases n with
    | zero => exact hx0_mem ω
    | succ n => rw [hupdate n ω]; exact hP.mem _
  have hL2 : ∀ n, MemLp (x n) 2 μ := by
    intro n; induction n with
    | zero => exact hx0
    | succ n ih =>
      exact memLp_two_proj_step hP hsol.1 hlip (hmem n)
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (hupdate n) ih (hξ n)
  refine ae_tendsto_of_condExp_norm_sub_sq_le (ℱ := ℱ)
    (a := fun n ↦ (4 * L ^ 2 + 2 * B) * γ n ^ 2)
    (b := fun n ↦ (4 * ‖F xStar‖ ^ 2 + 2 * A) * γ n ^ 2)
    (γ := fun n ↦ 2 * κ * γ n) hx
    (fun n ↦ ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq)
    (fun n ↦ by positivity) (hγ2.mul_left _)
    (fun n ↦ by positivity) (hγ2.mul_left _)
    (fun n ↦ mul_nonneg (by positivity) (hγ n))
    (fun h ↦ hγs ((h.mul_left (2 * κ)⁻¹).congr fun n ↦ by field_simp))
    fun n ↦ ?_
  exact condExp_proj_vi_step_le (ℱ.le n) hP hsol (hγ n) hmono hlip (hmem n) (hx n)
    (hL2 n) (hξ n) ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
    (hupdate n) (hmean n) (hvar n)

/-- **Constant-stepsize `L²` convergence rate for projected stochastic VIs (`7.06`, [robbins1951],
[juditsky2011]).** On an arbitrary complete real Hilbert space `H` with probability measure `μ`,
constant stepsize `γ > 0` satisfying `q := 1 - 2 κ γ + (4 L² + 2 B) γ² ∈ [0, 1)` gives the exact
geometric `L²` tracking bound `𝔼‖x n - xStar‖² ≤ q^n 𝔼‖x 0 - xStar‖² + d / (1 - q)`, where
`d = (4 ‖F xStar‖² + 2 A) γ²`. This differs from [robbins1951] by proving a non-asymptotic
constrained Hilbert-space `L²` bound with nonzero boundary field `F xStar`. -/
@[main_result, cite robbins1951 "Theorem 1, L2 stochastic approximation rate"
  (relation := adapted)]
theorem stochastic_vi_projected_rm_l2_rate [IsProbabilityMeasure μ]
    {C : Set H} {P F : H → H} {xStar : H} {κ L A B γ : ℝ} {x ξ : ℕ → Ω → H}
    (hP : IsMetricProjection C P) (hsol : IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar)
    (hγ : 0 < γ)
    (hmono : ∀ u ∈ C, κ * ‖u - xStar‖ ^ 2 ≤ ⟪F u - F xStar, u - xStar⟫_ℝ)
    (hlip : ∀ u ∈ C, ‖F u - F xStar‖ ≤ L * ‖u - xStar‖)
    (hq0 : 0 ≤ 1 - 2 * κ * γ + (4 * L ^ 2 + 2 * B) * γ ^ 2)
    (hq1 : 1 - 2 * κ * γ + (4 * L ^ 2 + 2 * B) * γ ^ 2 < 1)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ) (hx0_mem : ∀ ω, x 0 ω ∈ C)
    (hupdate : ∀ n ω, x (n + 1) ω = P (x n ω - γ • (F (x n ω) + ξ n ω)))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    let q := 1 - 2 * κ * γ + (4 * L ^ 2 + 2 * B) * γ ^ 2
    let d := (4 * ‖F xStar‖ ^ 2 + 2 * A) * γ ^ 2
    ∀ n : ℕ, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤
      q ^ n * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + d / (1 - q) := by
  intro q d n
  have hmem : ∀ k ω, x k ω ∈ C := by
    intro k ω
    cases k with
    | zero => exact hx0_mem ω
    | succ k => rw [hupdate k ω]; exact hP.mem _
  have hL2 : ∀ k, MemLp (x k) 2 μ := by
    intro k; induction k with
    | zero => exact hx0
    | succ k ih =>
      exact memLp_two_proj_step hP hsol.1 hlip (hmem k)
        ((hx (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable (hupdate k) ih (hξ k)
  have hstep : ∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      q * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) + d := fun k ↦ by
    have hce := condExp_proj_vi_step_le (ℱ.le k) hP hsol hγ.le hmono hlip (hmem k) (hx k)
      (hL2 k) (hξ k) ((hL2 (k + 1)).sub (memLp_const xStar)).norm.integrable_sq
      (hupdate k) (hmean k) (hvar k)
    have hVi : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hL2 k).sub (memLp_const xStar)).norm.integrable_sq
    calc ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ
        = ∫ ω, (μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k]) ω ∂μ := (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ ω, ((1 + (4 * L ^ 2 + 2 * B) * γ ^ 2) * ‖x k ω - xStar‖ ^ 2 + d -
            2 * κ * γ * ‖x k ω - xStar‖ ^ 2) ∂μ :=
          integral_mono_ae integrable_condExp
            (((hVi.const_mul _).add (integrable_const d)).sub (hVi.const_mul _)) hce
      _ = ∫ ω, (q * ‖x k ω - xStar‖ ^ 2 + d) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [q]; ring)
      _ = q * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) + d := by
          rw [integral_add (hVi.const_mul q) (integrable_const d), integral_const_mul]
          simp
  have hgeom : ∀ k : ℕ, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤
      q ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + (∑ j ∈ Finset.range k, q ^ j) * d := by
    have hsum_id : ∀ k : ℕ,
        q * (∑ j ∈ Finset.range k, q ^ j) + 1 = ∑ j ∈ Finset.range (k + 1), q ^ j := fun k ↦ by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ
          ≤ q * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) + d := hstep k
        _ ≤ q * (q ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
              (∑ j ∈ Finset.range k, q ^ j) * d) + d := by
            linarith [mul_le_mul_of_nonneg_left ih hq0]
        _ = q ^ (k + 1) * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
              (∑ j ∈ Finset.range (k + 1), q ^ j) * d := by
            rw [← hsum_id k, pow_succ']; ring
  have hd_nn : 0 ≤ d := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
        (∑ j ∈ Finset.range k, q ^ j) * d) atTop (𝓝 (d / (1 - q))) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      have hgs := (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat
      simpa only [zero_mul, zero_add, div_eq_inv_mul] using
        (hp.mul_const (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ)).add (hgs.mul_const d)
    have hdiv_nn : 0 ≤ d / (1 - q) := ge_of_tendsto' hlim fun k ↦
      (integral_nonneg fun _ ↦ sq_nonneg _).trans (hgeom k)
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun h ↦ by linarith) |>.1
  have hsum_le : ∑ j ∈ Finset.range n, q ^ j ≤ (1 - q)⁻¹ := by
    have hhs := hasSum_geometric_of_lt_one hq0 hq1
    exact hhs.tsum_eq ▸ hhs.summable.sum_le_tsum (Finset.range n) fun j _ ↦ pow_nonneg hq0 j
  calc ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ
      ≤ q ^ n * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + (∑ j ∈ Finset.range n, q ^ j) * d := hgeom n
    _ ≤ q ^ n * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + (1 - q)⁻¹ * d := by
        linarith [mul_le_mul_of_nonneg_right hsum_le hd_nn]
    _ = q ^ n * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + d / (1 - q) := by rw [div_eq_inv_mul]

end ProjectedRobbinsMonro

section SampleAverageApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **SAA error bound and `L²` consistency for strongly monotone stochastic VIs (`7.06`,
[facchinei2004], [juditsky2011]).** On any real Hilbert space `H` (no completeness or finite
dimension needed), if `xStar` solves `VI(F, C)` and `xN` solves an empirical `κ`-strongly monotone
VI `VI(F_N, C)` with `κ > 0`, then `κ * ‖xN - xStar‖ ≤ ‖F_N xStar - F xStar‖`. When `F_N xStar`
is the sample average `(1 / N) ∑_{k < N} Φ(xStar, ω_k)` of square-integrable uncorrelated centered
samples around `F xStar` with variance bound `σ²`, the empirical solutions satisfy
`𝔼‖xN - xStar‖² ≤ σ² / (κ² N)`. This differs from [facchinei2004] by working on arbitrary real
Hilbert spaces and giving the explicit finite-sample `L²` rate. -/
@[main_result, cite facchinei2004
  "Chapter 2, stability and SAA error bound for strongly monotone VI" (relation := adapted)]
theorem stochastic_vi_saa_error_bound_and_l2 {C : Set H} {F : H → H} {xStar : H} {κ σsq : ℝ}
    {N : ℕ} (hN : 0 < N) (hκ : 0 < κ)
    (hsol : IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar)
    {Φ : H → Fin N → Ω → H} {xN : Ω → H}
    (hmono : ∀ ω u, u ∈ C →
      κ * ‖u - xStar‖ ^ 2 ≤
        ⟪((N : ℝ)⁻¹ • ∑ k : Fin N, Φ u k ω) - ((N : ℝ)⁻¹ • ∑ k : Fin N, Φ xStar k ω),
          u - xStar⟫_ℝ)
    (hsolN : ∀ ω, IsVISolution
      (fun y ↦ innerSL ℝ ((N : ℝ)⁻¹ • ∑ k : Fin N, Φ y k ω)) C (xN ω))
    (hL2 : ∀ k : Fin N, MemLp (fun ω ↦ Φ xStar k ω - F xStar) 2 μ)
    (hunc : ∀ j k : Fin N, j ≠ k →
      ∫ ω, ⟪Φ xStar j ω - F xStar, Φ xStar k ω - F xStar⟫_ℝ ∂μ = 0)
    (hvar : ∀ k : Fin N, ∫ ω, ‖Φ xStar k ω - F xStar‖ ^ 2 ∂μ ≤ σsq)
    (hxN_int : Integrable (fun ω ↦ ‖xN ω - xStar‖ ^ 2) μ) :
    (∀ ω, κ * ‖xN ω - xStar‖ ≤ ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Φ xStar k ω) - F xStar‖) ∧
    ∫ ω, ‖xN ω - xStar‖ ^ 2 ∂μ ≤ σsq / (κ ^ 2 * N) := by
  have hdet : ∀ ω, κ * ‖xN ω - xStar‖ ≤
      ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Φ xStar k ω) - F xStar‖ := fun ω ↦ by
    set FN : H → H := fun y ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, Φ y k ω
    have h1 : 0 ≤ ⟪F xStar, xN ω - xStar⟫_ℝ := by
      simpa only [innerSL_apply_apply] using hsol.2 (hsolN ω).1
    have h2 : 0 ≤ ⟪FN (xN ω), xStar - xN ω⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (hsolN ω).2 hsol.1
    have h3 : ⟪FN (xN ω), xN ω - xStar⟫_ℝ ≤ 0 := by
      have : ⟪FN (xN ω), xStar - xN ω⟫_ℝ = -⟪FN (xN ω), xN ω - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have h4 : κ * ‖xN ω - xStar‖ ^ 2 ≤ ⟪F xStar - FN xStar, xN ω - xStar⟫_ℝ := by
      have hm := hmono ω (xN ω) (hsolN ω).1
      rw [inner_sub_left] at hm ⊢
      linarith
    have hcs : ⟪F xStar - FN xStar, xN ω - xStar⟫_ℝ ≤
        ‖FN xStar - F xStar‖ * ‖xN ω - xStar‖ := by
      calc ⟪F xStar - FN xStar, xN ω - xStar⟫_ℝ
          ≤ ‖F xStar - FN xStar‖ * ‖xN ω - xStar‖ := real_inner_le_norm _ _
        _ = ‖FN xStar - F xStar‖ * ‖xN ω - xStar‖ := by rw [norm_sub_rev]
    have hsq : κ * ‖xN ω - xStar‖ ^ 2 ≤ ‖FN xStar - F xStar‖ * ‖xN ω - xStar‖ := h4.trans hcs
    by_cases hz : ‖xN ω - xStar‖ = 0
    · rw [hz, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖xN ω - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  refine ⟨hdet, ?_⟩
  let e : Fin N → Ω → H := fun k ω ↦ Φ xStar k ω - F xStar
  have havg_eq : ∀ ω, ((N : ℝ)⁻¹ • ∑ k : Fin N, Φ xStar k ω) - F xStar =
      (N : ℝ)⁻¹ • ∑ k : Fin N, e k ω := fun ω ↦ by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hsum_L2 : MemLp (fun ω ↦ ∑ k : Fin N, e k ω) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ hL2 k
  have hpt : ∀ ω, κ ^ 2 * ‖xN ω - xStar‖ ^ 2 ≤
      (N : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin N, e k ω‖ ^ 2 := fun ω ↦ by
    have hd := hdet ω
    rw [havg_eq ω] at hd
    have hsq := pow_le_pow_left₀ (mul_nonneg hκ.le (norm_nonneg _)) hd 2
    rw [mul_pow, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hsq
    exact hsq
  have hinner_int : ∀ j k : Fin N, Integrable (fun ω ↦ ⟪e j ω, e k ω⟫_ℝ) μ := fun j k ↦ by
    have hprod := (hL2 j).norm.integrable_mul (hL2 k).norm
    exact hprod.mono' ((hL2 j).aestronglyMeasurable.inner (hL2 k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have horth : ∫ ω, ‖∑ k : Fin N, e k ω‖ ^ 2 ∂μ =
      ∑ k : Fin N, ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
    have hexp : ∀ ω, ‖∑ k : Fin N, e k ω‖ ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, ⟪e j ω, e k ω⟫_ℝ := fun ω ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hinner_int j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hinner_int j k]
    rw [Finset.sum_eq_single j]
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq (e j ω))
    · intro k _ hk; exact hunc j k hk.symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hvar_sum : ∫ ω, ‖∑ k : Fin N, e k ω‖ ^ 2 ∂μ ≤ (N : ℝ) * σsq := by
    rw [horth]
    calc ∑ k : Fin N, ∫ ω, ‖e k ω‖ ^ 2 ∂μ
        ≤ ∑ _k : Fin N, σsq := Finset.sum_le_sum fun k _ ↦ hvar k
      _ = (N : ℝ) * σsq := by simp
  have hint_le : κ ^ 2 * ∫ ω, ‖xN ω - xStar‖ ^ 2 ∂μ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * σsq) := by
    calc κ ^ 2 * ∫ ω, ‖xN ω - xStar‖ ^ 2 ∂μ
        = ∫ ω, κ ^ 2 * ‖xN ω - xStar‖ ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (N : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin N, e k ω‖ ^ 2 ∂μ :=
          integral_mono (hxN_int.const_mul _) (hsum_L2.norm.integrable_sq.const_mul _) hpt
      _ = (N : ℝ)⁻¹ ^ 2 * ∫ ω, ‖∑ k : Fin N, e k ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * σsq) := mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hrhs : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * σsq) = σsq / (N : ℝ) := by field_simp
  rw [hrhs] at hint_le
  calc ∫ ω, ‖xN ω - xStar‖ ^ 2 ∂μ
      ≤ (σsq / (N : ℝ)) / κ ^ 2 := (le_div_iff₀' hκ2_pos).mpr hint_le
    _ = σsq / (κ ^ 2 * N) := by field_simp

/-- **General SAA consistency on compact convex sets (`7.06`, [facchinei2004]).** On any real
Hilbert space `H` and compact subset `C ⊆ H`, if empirical operators `F_N` converge uniformly to a
continuous operator `F` on `C` and `xN ∈ C` solves `VI(F_N, C)` for every `N`, then every cluster
point of `(xN)` solves `VI(F, C)` (and if `VI(F, C)` has a unique solution `xStar`, then
`xN → xStar`). This differs from [facchinei2004] Theorem 5.3.1 by removing finite-dimensionality
and allowing arbitrary compact sets in a real Hilbert space. -/
@[main_result, cite facchinei2004 "Chapter 5, uniform SAA consistency for variational inequalities"
  (relation := adapted)]
theorem stochastic_vi_saa_compact_consistency {C : Set H} {F : H → H} {FN : ℕ → H → H}
    {xN : ℕ → H} (hC : IsCompact C) (hF : ContinuousOn F C)
    (hunif : ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ C, ‖FN N x - F x‖ ≤ ε)
    (hsolN : ∀ N, IsVISolution (fun y ↦ innerSL ℝ (FN N y)) C (xN N)) :
    (∀ xBar, MapClusterPt xBar atTop xN → IsVISolution (fun y ↦ innerSL ℝ (F y)) C xBar) ∧
    (∀ xStar, (∀ x, IsVISolution (fun y ↦ innerSL ℝ (F y)) C x → x = xStar) →
      Tendsto xN atTop (𝓝 xStar)) := by
  have hcl : ∀ xBar, MapClusterPt xBar atTop xN →
      IsVISolution (fun y ↦ innerSL ℝ (F y)) C xBar := fun xBar hxBar ↦ by
    have hx_mem : ∀ N, xN N ∈ C := fun N ↦ (hsolN N).1
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hxBar.tendsto_subseq
    have hmem : xBar ∈ C :=
      hC.isClosed.mem_of_tendsto hφ_tend (Eventually.of_forall fun k ↦ hx_mem (φ k))
    refine ⟨hmem, fun y hy ↦ ?_⟩
    change 0 ≤ ⟪F xBar, y - xBar⟫_ℝ
    have hgap : Tendsto (fun N ↦ ‖FN N (xN N) - F (xN N)‖) atTop (𝓝 0) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
        exact ⟨N₀, fun N hN ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          exact (hN₀ N hN (xN N) (hx_mem N)).trans_lt (half_lt_self hε)⟩
    have ht_FN : Tendsto (fun k ↦ FN (φ k) (xN (φ k))) atTop (𝓝 (F xBar)) := by
      have ht_F : Tendsto (fun k ↦ F (xN (φ k))) atTop (𝓝 (F xBar)) :=
        (hF xBar hmem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
            (Eventually.of_forall fun k ↦ hx_mem (φ k)))
      have hdiff : Tendsto (fun k ↦ FN (φ k) (xN (φ k)) - F (xN (φ k))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hgap.comp hφ_mono.tendsto_atTop)
      simpa only [sub_add_cancel, zero_add] using hdiff.add ht_F
    have hinner : Tendsto (fun k ↦ ⟪FN (φ k) (xN (φ k)), y - xN (φ k)⟫_ℝ) atTop
        (𝓝 ⟪F xBar, y - xBar⟫_ℝ) :=
      ht_FN.inner (tendsto_const_nhds.sub hφ_tend)
    exact ge_of_tendsto' hinner fun k ↦ by
      simpa only [innerSL_apply_apply] using (hsolN (φ k)).2 hy
  refine ⟨hcl, fun xStar huniq ↦ ?_⟩
  refine hC.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun N ↦ (hsolN N).1) ?_
  intro xBar _ hxBar
  exact huniq xBar (hcl xBar hxBar)

end SampleAverageApproximation

end OptimizationDynamics.VI
