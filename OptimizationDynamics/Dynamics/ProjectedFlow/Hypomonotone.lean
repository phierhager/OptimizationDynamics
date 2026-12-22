/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.ProjectedFlow.Nonmonotone
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import OptimizationDynamics.Dynamics.ProjectedFlow

/-! # Hypomonotone and Lipschitz projected dynamical systems on Hilbert spaces

Extends `OptimizationDynamics.Dynamics.ProjectedFlow` beyond continuous monotone fields to
**general continuous `ρ`-hypomonotone fields** and **nonmonotone Lipschitz / Lipschitz-on-`C`
fields** on nonempty closed convex sets in arbitrary real Hilbert spaces (without properness,
compactness, separability, or growth assumptions).

Main results:
- `projected_hypomonotone_stability`: exponential Grönwall stability
  `dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) * exp (ρ * t)` and uniqueness for any two
  projected solutions of a `ρ`-hypomonotone field on `C`.
- `exists_hilbert_hypomonotone_projected_solution`: global existence, uniqueness, feasibility,
  native absolute continuity, metric-projection differential equation a.e., exponential
  stability, and VI equilibrium stationarity on arbitrary real Hilbert spaces.
- `exists_hilbert_lipschitz_projected_solution`: global corollary for `L`-Lipschitz fields.
- `exists_hilbert_lipschitzOn_projected_solution`: global corollary for fields that are
  `L`-Lipschitz on `C` (and optionally `ρ`-hypomonotone on `C` for the sharper stability rate),
  extended via `F ∘ metricProjection C`.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Stability, uniqueness, and equilibrium invariance for hypomonotone fields -/

/-- A function `F : H → H` is `ρ`-hypomonotone on `C` if
`⟪F x - F y, x - y⟫ ≥ -ρ * ‖x - y‖²` for all `x, y ∈ C`. -/
@[expose, folklore]
def IsHypomonotoneOn (C : Set H) (ρ : ℝ) (F : H → H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, -ρ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ

private lemma isMonotone_add_smul_of_hypomonotone {F : H → H} {ρ : ℝ}
    (hF : IsHypomonotoneOn univ ρ F) :
    (SetValuedOperator.ofFunction (fun x ↦ F x + ρ • x)).IsMonotone := by
  rintro x y _ _ rfl rfl
  have h := hF x (mem_univ x) y (mem_univ y)
  have hvec : (F x + ρ • x) - (F y + ρ • y) = (F x - F y) + ρ • (x - y) := by
    rw [smul_sub]; abel
  rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma isHypomonotoneOn_of_lipschitzOnWith {C : Set H} {L : NNReal} {F : H → H}
    (hF : LipschitzOnWith L F C) : IsHypomonotoneOn C (L : ℝ) F := by
  intro x hx y hy
  have hcs := abs_real_inner_le_norm (F x - F y) (x - y)
  have hlip : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul x hx y hy
  have hmul : ‖F x - F y‖ * ‖x - y‖ ≤ (L : ℝ) * ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y)]
  linarith [(abs_le.mp hcs).1]

private lemma isForcedProjectedSolutionOn_iff_projectedOn
    {C : Set H} {F : H → H} {ρ T : ℝ} {γ : ℝ → H} :
    IsForcedProjectedSolutionOn C (fun x ↦ F x + ρ • x) (fun t ↦ ρ • γ t) T γ ↔
      (∀ t ∈ Icc 0 T, γ t ∈ C) ∧
        AbsolutelyContinuousOnInterval γ 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt γ (metricProjection (posTangentConeAt C (γ t)) (-F (γ t))) t := by
  have heq (x : H) : ρ • x - (F x + ρ • x) = -F x := by abel
  simp only [IsForcedProjectedSolutionOn, heq]

/-- **Exponential Grönwall stability for hypomonotone projected solutions.**
For any two feasible absolutely continuous solutions `γ₁, γ₂` of `γ' = P_{T_C(γ)}(-F(γ))` a.e.
on `[0, T]` with `F` `ρ`-hypomonotone on `C` (`ρ ≥ 0`),
`dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) * Real.exp (ρ * t)` for all `t ∈ [0, T]`.
Note that hypomonotonicity is only assumed on `C`, not globally on `H`.
Adapted from [brezis1973] (differs from the monotone contraction bound by allowing
`ρ`-hypomonotone fields via Grönwall's inequality). -/
@[main_result, cite brezis1973 "Contraction and stability for monotone evolutions"
  (relation := adapted)]
theorem projected_hypomonotone_stability [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {F : H → H} {ρ T : ℝ}
    (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hF : IsHypomonotoneOn C ρ F)
    {γ₁ γ₂ : ℝ → H}
    (h₁ : IsProjectedSolution C F γ₁) (h₂ : IsProjectedSolution C F γ₂) :
    ∀ t ∈ Icc 0 T, dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) * Real.exp (ρ * t) := by
  have hdiff_ac : AbsolutelyContinuousOnInterval (fun r ↦ γ₁ r - γ₂ r) 0 T :=
    (h₁.2.1 T hT).sub (h₂.2.1 T hT)
  have hsq_ac : AbsolutelyContinuousOnInterval (fun r ↦ ‖γ₁ r - γ₂ r‖ ^ 2) 0 T :=
    hdiff_ac.comp_of_contDiffAt (φ := fun x : H ↦ ‖x‖ ^ 2)
      fun _ _ ↦ (contDiff_norm_sq ℝ (n := 1) (E := H)).contDiffAt
  have hnormal {x u : H} (hx : x ∈ C) :
      u - metricProjection (posTangentConeAt C x) u ∈ SetValuedOperator.normalCone C x := by
    have hconv : Convex ℝ (posTangentConeAt C x) := by
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]
      exact convex_distClarkeTangentCone C x
    have hP := isMetricProjection_metricProjection
      ⟨0, zero_mem_posTangentConeAt_of_mem hx⟩
      (isClosed_posTangentConeAt C x).isComplete hconv u
    set d := metricProjection (posTangentConeAt C x) u
    have hpolar : ∀ w ∈ posTangentConeAt C x, ⟪u - d, w⟫_ℝ ≤ 0 := fun w hw ↦ by
      have hsum : d + w ∈ posTangentConeAt C x := by
        have h1 : d ∈ posTangentConeAt C x := hP.1
        rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx] at h1 hw ⊢
        exact add_mem_distClarkeTangentCone h1 hw
      simpa only [add_sub_cancel_left] using hP.2 hsum
    refine ⟨hx, innerSL_mem_normalCone_iff.mpr fun z hz ↦ ?_⟩
    exact hpolar (z - x) (by
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]
      exact sub_mem_distClarkeTangentCone_of_convex hC hx hz)
  have hder_restrict {γ : ℝ → H} (hγ : IsProjectedSolution C F γ) :
      ∀ᵐ r ∂volume.restrict (Icc 0 T),
        HasDerivAt γ (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r := by
    have hsub : Ioc 0 T ⊆ Ioi 0 := fun _ hr ↦ hr.1
    have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hγ.2.2
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h1
  have hinner_le : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      ∃ d : H, HasDerivAt (fun s ↦ γ₁ s - γ₂ s) d r ∧
        ⟪γ₁ r - γ₂ r, d⟫_ℝ ≤ ρ * ‖γ₁ r - γ₂ r‖ ^ 2 := by
    filter_upwards [hder_restrict h₁, hder_restrict h₂, ae_restrict_mem measurableSet_Icc]
      with r hd1 hd2 hr
    set d₁ := metricProjection (posTangentConeAt C (γ₁ r)) (-F (γ₁ r))
    set d₂ := metricProjection (posTangentConeAt C (γ₂ r)) (-F (γ₂ r))
    have hn₁ := hnormal (h₁.1 r hr.1) (u := -F (γ₁ r))
    have hn₂ := hnormal (h₂.1 r hr.1) (u := -F (γ₂ r))
    have hmonoN : 0 ≤ ⟪(-F (γ₁ r) - d₁) - (-F (γ₂ r) - d₂), γ₁ r - γ₂ r⟫_ℝ :=
      SetValuedOperator.isMonotone_normalCone C hn₁ hn₂
    have hhypo := hF (γ₁ r) (h₁.1 r hr.1) (γ₂ r) (h₂.1 r hr.1)
    have hvec : d₁ - d₂ = -(F (γ₁ r) - F (γ₂ r)) -
        ((-F (γ₁ r) - d₁) - (-F (γ₂ r) - d₂)) := by abel
    refine ⟨d₁ - d₂, hd1.sub hd2, ?_⟩
    rw [hvec, inner_sub_right, inner_neg_right,
      real_inner_comm (F (γ₁ r) - F (γ₂ r)) (γ₁ r - γ₂ r),
      real_inner_comm ((-F (γ₁ r) - d₁) - (-F (γ₂ r) - d₂)) (γ₁ r - γ₂ r)]
    linarith
  have hgron (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖γ₁ t - γ₂ t‖ ^ 2 ≤ ‖γ₁ 0 - γ₂ 0‖ ^ 2 * Real.exp (2 * ρ * t) := by
    have hle : ∀ s ∈ Icc 0 T,
        ‖γ₁ s - γ₂ s‖ ^ 2 ≤
          ‖γ₁ 0 - γ₂ 0‖ ^ 2 + ∫ r in (0 : ℝ)..s, (2 * ρ) * ‖γ₁ r - γ₂ r‖ ^ 2 :=
      fun s hs ↦ by
        have hsub : AbsolutelyContinuousOnInterval (fun r ↦ ‖γ₁ r - γ₂ r‖ ^ 2) 0 s :=
          hsq_ac.mono (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
        have hder : ∀ᵐ r ∂volume.restrict (Icc 0 s),
            deriv (fun u ↦ ‖γ₁ u - γ₂ u‖ ^ 2) r ≤
              (2 * ρ) * ‖γ₁ r - γ₂ r‖ ^ 2 := by
          filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl)
            hinner_le] with r ⟨d, hd, hle_r⟩
          rw [hd.norm_sq.deriv]; linarith
        have hi_r : IntervalIntegrable (fun r ↦ (2 * ρ) * ‖γ₁ r - γ₂ r‖ ^ 2) volume 0 s :=
          (hsq_ac.continuousOn.mono (by
            rw [uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)).const_mul (2 * ρ)
            |>.intervalIntegrable_of_Icc hs.1
        have hint := intervalIntegral.integral_mono_ae_restrict hs.1
          hsub.intervalIntegrable_deriv hi_r hder
        rw [hsub.integral_deriv_eq_sub] at hint
        linarith
    have hg := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ ‖γ₁ s - γ₂ s‖ ^ 2) (k := fun _ ↦ 2 * ρ)
      (by simpa only [uIcc_of_le hT] using hsq_ac.continuousOn)
      (integrableOn_const (by simp))
      (.of_forall fun _ ↦ by linarith)
      hle t ht
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (2 * ρ)] using hg
  intro t ht
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := Real.sqrt_le_sqrt (hgron t ht)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h1
  have hexp : Real.sqrt (Real.exp (2 * ρ * t)) = Real.exp (ρ * t) := by
    rw [show 2 * ρ * t = ρ * t + ρ * t by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  rwa [hexp] at h1

/-- Constant curves at variational-inequality equilibria are projected solutions for any field. -/
lemma isProjectedSolution_const_of_vi [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {F : H → H} {p : H} (hp : p ∈ C)
    (hvi : ∀ z ∈ C, 0 ≤ ⟪F p, z - p⟫_ℝ) :
    IsProjectedSolution C F (fun _ ↦ p) := by
  refine ⟨fun _ _ ↦ hp,
    fun T _ ↦ (LipschitzWith.const p).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  have hproj : metricProjection (posTangentConeAt C p) (-F p) = 0 := by
    have hconv : Convex ℝ (posTangentConeAt C p) := by
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hp]
      exact convex_distClarkeTangentCone C p
    have hP := isMetricProjection_metricProjection
      ⟨0, zero_mem_posTangentConeAt_of_mem hp⟩
      (isClosed_posTangentConeAt C p).isComplete hconv
    apply hP.eq_of_inner_le_zero (zero_mem_posTangentConeAt_of_mem hp)
    intro w hw
    rw [sub_zero]
    have hpolar : innerSL ℝ (-F p) ∈ dualClarkeNormalCone C p :=
      (mem_dualClarkeNormalCone_iff_of_convex hC hp).mpr fun z hz ↦ by
        simp only [innerSL_apply_apply, inner_neg_left]; linarith [hvi z hz]
    have h := hpolar.2 w (by rwa [distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hp])
    simpa only [sub_zero, innerSL_apply_apply] using h
  exact .of_forall fun t ↦ by rw [hproj]; exact hasDerivAt_const t p

/-! ### Local contraction and global existence for hypomonotone fields -/

private theorem exists_local_hypomonotone_projected_solution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : IsHypomonotoneOn univ ρ F) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) :
    let τ := 1 / (2 * (ρ + 1))
    ∃ u : ℝ → H, u 0 = p ∧
      IsForcedProjectedSolutionOn C (fun x ↦ F x + ρ • x) (fun t ↦ ρ • u t) τ u ∧
      LipschitzOnWith (2 * ‖F p‖).toNNReal u (Icc 0 τ) := by
  intro τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hρτ : ρ * τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  set G : H → H := fun x ↦ F x + ρ • x
  have hG_mono : (SetValuedOperator.ofFunction G).IsMonotone :=
    isMonotone_add_smul_of_hypomonotone hF
  have hG_cont : Continuous G := hcont.add (continuous_const.smul continuous_id)
  set M : ℝ := 2 * ‖F p‖
  have hM_nn : 0 ≤ M := by positivity
  let S : Set C(Icc 0 τ, H) :=
    {w | w ⟨0, left_mem_Icc.mpr hτ_pos.le⟩ = p ∧
      ∀ s t : Icc 0 τ, dist (w s) (w t) ≤ M * dist s t}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {w : C(Icc 0 τ, H) | w ⟨0, left_mem_Icc.mpr hτ_pos.le⟩ = p} :=
      isClosed_eq
        (continuous_eval_const (⟨0, left_mem_Icc.mpr hτ_pos.le⟩ : Icc 0 τ)) continuous_const
    have h2 : IsClosed {w : C(Icc 0 τ, H) |
        ∀ s t : Icc 0 τ, dist (w s) (w t) ≤ M * dist s t} := by
      have hset : {w : C(Icc 0 τ, H) | ∀ s t : Icc 0 τ, dist (w s) (w t) ≤ M * dist s t} =
          ⋂ (s : Icc 0 τ) (t : Icc 0 τ), {w | dist (w s) (w t) ≤ M * dist s t} := by
        ext w; simp only [mem_ofPred_eq, mem_iInter]
      rw [hset]
      exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
    exact h1.inter h2
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let pConst : S := ⟨ContinuousMap.const (Icc 0 τ) p, rfl, fun s t ↦ by
    simp [mul_nonneg hM_nn dist_nonneg]⟩
  let gOf (w : S) : ℝ → H := fun t ↦ ρ • IccExtend hτ_pos.le (fun s ↦ w.1 s) t
  have hgOf_lip (w : S) : LipschitzWith (ρ * M).toNNReal (gOf w) := by
    apply LipschitzWith.of_dist_le_mul
    rw [Real.coe_toNNReal _ (mul_nonneg hρ hM_nn)]
    intro s t
    dsimp only [gOf]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, ← dist_eq_norm]
    have h1 := w.2.2 (projIcc 0 τ hτ_pos.le s) (projIcc 0 τ hτ_pos.le t)
    have h2 : dist (projIcc 0 τ hτ_pos.le s) (projIcc 0 τ hτ_pos.le t) ≤ dist s t := by
      simpa using (LipschitzWith.projIcc hτ_pos.le).dist_le_mul s t
    calc ρ * dist (IccExtend hτ_pos.le (fun r ↦ w.1 r) s)
            (IccExtend hτ_pos.le (fun r ↦ w.1 r) t)
        ≤ ρ * (M * dist (projIcc 0 τ hτ_pos.le s) (projIcc 0 τ hτ_pos.le t)) :=
          mul_le_mul_of_nonneg_left h1 hρ
      _ ≤ ρ * (M * dist s t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM_nn) hρ
      _ = (ρ * M) * dist s t := by ring
  have hbuild (w : S) := exists_forced_projected_solution_lipschitz hne hclosed hconv
    hG_mono hG_cont (hgOf_lip w) hp hτ_pos.le
  let uOf (w : S) : ℝ → H := (hbuild w).choose
  have huOf_spec (w : S) := (hbuild w).choose_spec
  have hlip_le (w : S) :
      ‖G p - gOf w 0‖ + ((ρ * M).toNNReal : ℝ) * τ ≤ M := by
    have hg0 : gOf w 0 = ρ • p := by
      dsimp only [gOf]
      rw [IccExtend_of_mem hτ_pos.le (fun s ↦ w.1 s) (left_mem_Icc.mpr hτ_pos.le), w.2.1]
    have hdiff : G p - gOf w 0 = F p := by rw [hg0]; dsimp only [G]; abel
    rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hρ hM_nn)]
    dsimp only [M] at hρτ ⊢
    nlinarith [norm_nonneg (F p)]
  let Φ : S → S := fun w ↦
    ⟨⟨fun s ↦ uOf w s.1, (huOf_spec w).2.2.continuousOn.domRestrict⟩,
      (huOf_spec w).1,
      fun s t ↦ by
        have hl := (huOf_spec w).2.2.dist_le_mul s.1 s.2 t.1 t.2
        have hc :
            ((⟨‖G p - gOf w 0‖ + ((ρ * M).toNNReal : ℝ) * τ, by positivity⟩ : NNReal) : ℝ) ≤ M :=
          hlip_le w
        exact hl.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
    change dist (Φ w₁).1 (Φ w₂).1 ≤ (1 / 2) * dist w₁.1 w₂.1
    rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t
    have hs := forced_projected_l1_stability hconv hG_mono hτ_pos.le
      ((hgOf_lip w₁).continuous.intervalIntegrable 0 τ)
      ((hgOf_lip w₂).continuous.intervalIntegrable 0 τ)
      (huOf_spec w₁).2.1 (huOf_spec w₂).2.1 t.1 t.2
    rw [(huOf_spec w₁).1, (huOf_spec w₂).1, sub_self, norm_zero, zero_add] at hs
    have hpt : ∀ r ∈ Icc 0 t.1,
        ‖gOf w₁ r - gOf w₂ r‖ ≤ ρ * dist w₁.1 w₂.1 := fun r hr ↦ by
      have hrI : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans t.2.2⟩
      dsimp only [gOf]
      rw [IccExtend_of_mem hτ_pos.le _ hrI, IccExtend_of_mem hτ_pos.le _ hrI,
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := w₁.1) (g := w₂.1) ⟨r, hrI⟩) hρ
    have hint :
        ∫ r in (0 : ℝ)..t.1, ‖gOf w₁ r - gOf w₂ r‖ ≤ t.1 * (ρ * dist w₁.1 w₂.1) := by
      have hcn : Continuous (fun r ↦ ‖gOf w₁ r - gOf w₂ r‖) :=
        ((hgOf_lip w₁).continuous.sub (hgOf_lip w₂).continuous).norm
      have h1 := intervalIntegral.integral_mono_on t.2.1
        (hcn.intervalIntegrable 0 t.1) (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1
    change dist (uOf w₁ t.1) (uOf w₂ t.1) ≤ (1 / 2) * dist w₁.1 w₂.1
    rw [dist_eq_norm]
    calc ‖uOf w₁ t.1 - uOf w₂ t.1‖
        ≤ t.1 * (ρ * dist w₁.1 w₂.1) := hs.trans hint
      _ ≤ τ * (ρ * dist w₁.1 w₂.1) :=
          mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hρ dist_nonneg)
      _ = (ρ * τ) * dist w₁.1 w₂.1 := by ring
      _ ≤ (1 / 2) * dist w₁.1 w₂.1 := mul_le_mul_of_nonneg_right hρτ dist_nonneg
  obtain ⟨wstar, hwstar, _, _⟩ := hcontract.exists_fixedPoint pConst
    (edist_ne_top pConst (Φ pConst))
  refine ⟨uOf wstar, (huOf_spec wstar).1, ?_, ?_⟩
  · have hsol := (huOf_spec wstar).2.1
    have hcongr_g : ∀ r ∈ Icc 0 τ, gOf wstar r = ρ • uOf wstar r := fun r hr ↦ by
      dsimp only [gOf]
      rw [IccExtend_of_mem hτ_pos.le (fun s ↦ wstar.1 s) hr]
      have hfp : (Φ wstar).1 ⟨r, hr⟩ = wstar.1 ⟨r, hr⟩ :=
        congrArg (fun x : S ↦ x.1 ⟨r, hr⟩) hwstar
      exact congrArg (ρ • ·) hfp.symm
    refine ⟨hsol.1, hsol.2.1, ?_⟩
    filter_upwards [hsol.2.2, ae_restrict_mem measurableSet_Icc] with r hr hrm
    rwa [hcongr_g r hrm] at hr
  · exact (huOf_spec wstar).2.2.weaken (by
      change ‖G p - gOf wstar 0‖ + ((ρ * M).toNNReal : ℝ) * τ ≤ (M.toNNReal : ℝ)
      rw [Real.coe_toNNReal M hM_nn]
      exact hlip_le wstar)

/-- **Global projected dynamical systems for continuous hypomonotone fields on arbitrary real
Hilbert spaces.** For any nonempty closed convex `C ⊆ H`, continuous `ρ`-hypomonotone
`F : H → H` (`ρ ≥ 0`), and initial point `p ∈ C`, there exists a unique global feasible
natively locally absolutely continuous solution `γ : ℝ → H` of `γ' = P_{T_C(γ)}(-F(γ))` a.e.
with `γ 0 = p`, satisfying exponential Grönwall stability
`dist (γ t) (η t) ≤ dist (γ 0) (η 0) * Real.exp (ρ * t)` against any other solution `η`.
Adapted from [brezis1973] (differs from the monotone evolution theorem by treating arbitrary
continuous `ρ`-hypomonotone fields via Banach fixed-point perturbation and concatenation). -/
@[main_result, cite brezis1973 "Strong normal-cone evolution on Hilbert spaces"
  (relation := adapted)]
theorem exists_hilbert_hypomonotone_projected_solution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : IsHypomonotoneOn univ ρ F) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) :
    ∃ γ : ℝ → H, γ 0 = p ∧ IsProjectedSolution C F γ ∧
      ∀ η : ℝ → H, IsProjectedSolution C F η → ∀ t ≥ (0 : ℝ),
        dist (γ t) (η t) ≤ dist p (η 0) * Real.exp (ρ * t) := by
  set τ : ℝ := 1 / (2 * (ρ + 1))
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hstep_ex (q : {x : H // x ∈ C}) :=
    exists_local_hypomonotone_projected_solution hne hclosed hconv hρ hF hcont q.2
  let seg (q : {x : H // x ∈ C}) : ℝ → H := (hstep_ex q).choose
  have hseg_spec (q : {x : H // x ∈ C}) := (hstep_ex q).choose_spec
  have hseg_proj (q : {x : H // x ∈ C}) :=
    isForcedProjectedSolutionOn_iff_projectedOn.mp (hseg_spec q).2.1
  let node : ℕ → {x : H // x ∈ C} :=
    Nat.rec ⟨p, hp⟩ fun _ q ↦ ⟨seg q τ, (hseg_proj q).1 τ (right_mem_Icc.mpr hτ_pos.le)⟩
  let γ : ℝ → H := fun t ↦
    if t ≤ 0 then p else let k := ⌊t / τ⌋₊; seg (node k) (t - (k : ℝ) * τ)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_cell (k : ℕ) {t : ℝ} (h1 : (k : ℝ) * τ ≤ t) (h2 : t ≤ ((k + 1 : ℕ) : ℝ) * τ) :
      γ t = seg (node k) (t - (k : ℝ) * τ) := by
    by_cases ht0 : t ≤ 0
    · have ht_eq : t = 0 := le_antisymm ht0 ((mul_nonneg (Nat.cast_nonneg k) hτ_pos.le).trans h1)
      have hk0 : k = 0 := by
        by_contra hk
        have : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hτ_pos
        linarith
      subst hk0; subst ht_eq
      rw [hγ0, Nat.cast_zero, zero_mul, sub_self]
      have h0 : seg (node 0) 0 = (node 0).1 := (hseg_spec (node 0)).1
      rw [h0]; rfl
    · have hgt : 0 < t := lt_of_not_ge ht0
      dsimp only [γ]; rw [ite_eq_right ht0]
      by_cases hrt : t = ((k + 1 : ℕ) : ℝ) * τ
      · have hfl : ⌊t / τ⌋₊ = k + 1 := by
          rw [hrt, mul_div_cancel_right₀ _ hτ_pos.ne', Nat.floor_natCast]
        have h0 : seg (node (k + 1)) 0 = (node (k + 1)).1 := (hseg_spec (node (k + 1))).1
        rw [hfl, hrt, sub_self, h0]
        have hdiff : ((k + 1 : ℕ) : ℝ) * τ - (k : ℝ) * τ = τ := by push_cast; ring
        rw [hdiff]
      · have hfl : ⌊t / τ⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hgt.le hτ_pos.le)).mpr
          ⟨(le_div_iff₀ hτ_pos).mpr h1,
            (div_lt_iff₀ hτ_pos).mpr (by
              have := h2.lt_of_ne hrt; push_cast at this; linarith)⟩
        rw [hfl]
  have hγ_mem (t : ℝ) (ht : 0 ≤ t) : γ t ∈ C := by
    set k := ⌊t / τ⌋₊
    have h1 : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg ht hτ_pos.le))
    have h2 : t ≤ ((k + 1 : ℕ) : ℝ) * τ :=
      (div_le_iff₀ hτ_pos).mp (by push_cast; exact (Nat.lt_floor_add_one (t / τ)).le)
    rw [hγ_cell k h1 h2]
    exact (hseg_proj (node k)).1 (t - (k : ℝ) * τ) ⟨by linarith, by push_cast at h2; linarith⟩
  have hprefix_lip (m : ℕ) : ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 ((m : ℝ) * τ)) := by
    induction m with
    | zero =>
      exact ⟨0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        simp [le_antisymm (by simpa using ha.2) ha.1, le_antisymm (by simpa using hb.2) hb.1]⟩
    | succ m ih =>
      obtain ⟨K₁, hK₁⟩ := ih
      set K₂ : NNReal := K₁ + (2 * ‖F (node m).1‖).toNNReal
      refine ⟨K₂, ?_⟩
      have hm1 : (m : ℝ) * τ ≤ ((m + 1 : ℕ) : ℝ) * τ := by push_cast; linarith
      have hglue {f : ℝ → H} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
          (hl : LipschitzOnWith K₂ f (Icc a b)) (hr : LipschitzOnWith K₂ f (Icc b c)) :
          LipschitzOnWith K₂ f (Icc a c) :=
        LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
          suffices hh : ∀ {x y : ℝ}, x ∈ Icc a c → y ∈ Icc a c → x ≤ y →
              dist (f x) (f y) ≤ (K₂ : ℝ) * dist x y by
            rcases le_total u v with huv | hvu
            · exact hh hu hv huv
            · rw [dist_comm, dist_comm u v]; exact hh hv hu hvu
          intro x y hx hy hxy
          by_cases hxb : x ≤ b
          · by_cases hyb : y ≤ b
            · exact hl.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
            · have h1 := hl.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
              have h2 := hr.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨le_of_not_ge hyb, hy.2⟩
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxb), neg_sub] at h1
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hyb)), neg_sub] at h2
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
              linarith [dist_triangle (f x) (f b) (f y)]
          · exact hr.dist_le_mul x ⟨le_of_not_ge hxb, hx.2⟩ y ⟨(le_of_not_ge hxb).trans hxy, hy.2⟩
      apply hglue (mul_nonneg (Nat.cast_nonneg m) hτ_pos.le) hm1
      · exact hK₁.weaken (le_add_of_nonneg_right (by positivity))
      · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
        rw [hγ_cell m ha.1 ha.2, hγ_cell m hb.1 hb.2]
        have hL := ((hseg_spec (node m)).2.2.weaken
          (le_add_of_nonneg_left (by positivity) : _ ≤ K₂))
        have hd := hL.dist_le_mul (a - (m : ℝ) * τ)
          ⟨by linarith [ha.1], by push_cast at ha; linarith [ha.2]⟩
          (b - (m : ℝ) * τ)
          ⟨by linarith [hb.1], by push_cast at hb; linarith [hb.2]⟩
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hd
  have hγ_AC (T : ℝ) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval γ 0 T := by
    obtain ⟨m, hm⟩ := exists_nat_ge (T / τ)
    obtain ⟨K, hK⟩ := hprefix_lip m
    have hTm : T ≤ (m : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hm
    exact (by simpa only [uIcc_of_le hT] using hK.mono (Icc_subset_Icc_right hTm) :
      LipschitzOnWith K γ (uIcc 0 T)).absolutelyContinuousOnInterval
  have hcell_der (k : ℕ) :
      ∀ᵐ r ∂volume.restrict (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)),
        HasDerivAt γ (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r := by
    have hmap := measurePreserving_add_right volume (-((k : ℝ) * τ))
    have hpre : (· + (-((k : ℝ) * τ))) ⁻¹' Icc 0 τ =
        Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      ext r; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        exact ⟨by push_cast at *; linarith [h.1], by push_cast at *; linarith [h.2]⟩
    have hres := ((hmap.restrict_preimage measurableSet_Icc).quasiMeasurePreserving.ae
      (hseg_proj (node k)).2.2)
    rw [hpre] at hres
    have hne1 : ∀ᵐ r : ℝ, r ≠ (k : ℝ) * τ := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ r : ℝ, r ≠ ((k + 1 : ℕ) : ℝ) * τ := by simp [ae_iff, measure_singleton]
    filter_upwards [hres, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne1, ae_restrict_of_ae hne2] with r hr hrm hr1 hr2
    have hroo : r ∈ Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) :=
      ⟨hrm.1.lt_of_ne' hr1, hrm.2.lt_of_ne hr2⟩
    have hcomp := hr.scomp r ((hasDerivAt_id r).sub_const ((k : ℝ) * τ))
    simp only [Function.comp_def, one_smul, id_eq] at hcomp
    rw [← sub_eq_add_neg] at hcomp
    change HasDerivAt (fun x ↦ seg (node k) (x - (k : ℝ) * τ))
      (metricProjection (posTangentConeAt C (seg (node k) (r - (k : ℝ) * τ)))
        (-F (seg (node k) (r - (k : ℝ) * τ)))) r at hcomp
    rw [← hγ_cell k hrm.1 hrm.2] at hcomp
    exact hcomp.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hroo.1 hroo.2] with s hs
      exact hγ_cell k hs.1.le hs.2.le)
  have hγ_der : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt γ (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r := by
    let bad : Set ℝ := {r | ¬HasDerivAt γ
      (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r}
    have hsub : bad ∩ Ioi (0 : ℝ) ⊆
        ⋃ k : ℕ, bad ∩ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := fun r ⟨hb, hr⟩ ↦
      mem_iUnion.mpr ⟨⌊r / τ⌋₊, hb,
        (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg hr.le hτ_pos.le)),
        (div_le_iff₀ hτ_pos).mp (by push_cast; exact (Nat.lt_floor_add_one (r / τ)).le)⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    have hk := ae_iff.mp (hcell_der k)
    rwa [Measure.restrict_apply' measurableSet_Icc] at hk
  have hsol : IsProjectedSolution C F γ := ⟨hγ_mem, hγ_AC, hγ_der⟩
  refine ⟨γ, hγ0, hsol, fun η hη t ht ↦ ?_⟩
  have := projected_hypomonotone_stability hconv hρ ht
    (fun x _ y _ ↦ hF x (mem_univ x) y (mem_univ y))
    hsol hη t (right_mem_Icc.mpr ht)
  rwa [hγ0] at this

/-- **Global projected dynamical systems for nonmonotone Lipschitz fields on arbitrary real
Hilbert spaces.** Direct corollary of `exists_hilbert_hypomonotone_projected_solution` with
hypomonotonicity modulus `ρ = L`.
Adapted from [brezis1973] (differs from the monotone evolution theorem by treating arbitrary
globally Lipschitz nonmonotone fields). -/
@[main_result, cite brezis1973 "Strong normal-cone evolution on Hilbert spaces"
  (relation := adapted)]
theorem exists_hilbert_lipschitz_projected_solution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {L : NNReal} (hF : LipschitzWith L F) {p : H} (hp : p ∈ C) :
    ∃ γ : ℝ → H, γ 0 = p ∧ IsProjectedSolution C F γ ∧
      ∀ η : ℝ → H, IsProjectedSolution C F η → ∀ t ≥ (0 : ℝ),
        dist (γ t) (η t) ≤ dist p (η 0) * Real.exp ((L : ℝ) * t) :=
  exists_hilbert_hypomonotone_projected_solution hne hclosed hconv L.coe_nonneg
    (isHypomonotoneOn_of_lipschitzOnWith (hF.lipschitzOnWith)) hF.continuous hp

/-- **Global projected dynamical systems for fields Lipschitz on `C` (and optionally
`ρ`-hypomonotone on `C`).** Extends `F` globally via `F ∘ metricProjection C` (preserving
the Lipschitz constant since metric projection onto a closed convex set is nonexpansive),
yielding existence, uniqueness, feasibility, native absolute continuity, metric-projection
equation a.e., and exponential stability at the sharper hypomonotonicity rate `ρ` on `C`.
Adapted from [brezis1973] (differs from the monotone evolution theorem by treating nonmonotone
fields assumed Lipschitz and `ρ`-hypomonotone only on the constraint set `C`). -/
@[main_result, cite brezis1973 "Strong normal-cone evolution on Hilbert spaces"
  (relation := adapted)]
theorem exists_hilbert_lipschitzOn_projected_solution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {L : NNReal} (hF : LipschitzOnWith L F C)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hhypo : IsHypomonotoneOn C ρ F)
    {p : H} (hp : p ∈ C) :
    ∃ γ : ℝ → H, γ 0 = p ∧ IsProjectedSolution C F γ ∧
      ∀ η : ℝ → H, IsProjectedSolution C F η → ∀ t ≥ (0 : ℝ),
        dist (γ t) (η t) ≤ dist p (η 0) * Real.exp (ρ * t) := by
  let Fext : H → H := fun x ↦ F (metricProjection C x)
  let hP := isMetricProjection_metricProjection hne hclosed.isComplete hconv
  have hP_lip : LipschitzWith 1 (metricProjection C) := hP.lipschitzWith_one
  have hFext_lip : LipschitzWith L Fext :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := hF.dist_le_mul
        (metricProjection C x) (hP.mem x)
        (metricProjection C y) (hP.mem y)
      have h2 := hP_lip.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  obtain ⟨γ, hγ0, hγ_ext, _⟩ := exists_hilbert_lipschitz_projected_solution hne hclosed hconv
    hFext_lip hp
  have hγ_sol : IsProjectedSolution C F γ := by
    refine ⟨hγ_ext.1, hγ_ext.2.1, ?_⟩
    filter_upwards [hγ_ext.2.2, ae_restrict_mem measurableSet_Ioi] with t ht htp
    have heq : Fext (γ t) = F (γ t) := by
      dsimp only [Fext]
      rw [hP.apply_of_mem (hγ_ext.1 t htp.le)]
    rwa [heq] at ht
  refine ⟨γ, hγ0, hγ_sol, fun η hη t ht ↦ ?_⟩
  have := projected_hypomonotone_stability hconv hρ ht hhypo hγ_sol hη t (right_mem_Icc.mpr ht)
  rwa [hγ0] at this

end OptimizationDynamics
