/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected and adapted from PaperLib/Analysis/ODE/NagumoViability.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ah]).
The PaperLib contributors; repository license Apache-2.0.
Changes: existing native tangent-cone sequences and the shared constructed Lipschitz flow;
no separate cone definitions, operator-exponential engine, matrix interface or TauCeti dependency.
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Flow
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone

/-! # Nagumo tangency and actual global-flow invariance

Closed sets in proper real normed spaces are forward invariant for the constructed
Lipschitz flow exactly when its original vector field is tangent at every feasible point.
The tangent cone and flow are the existing native objects.
-/

public section

open Filter Function Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology

namespace ODE

/-- A right-differentiable feasible curve has its initial velocity in the native positive
contingent cone. This differs from [paperlib2026ah] by directly reusing the existing
secant-limit tangent-cone criterion instead of reconstructing its cone sequences. -/
@[cite paperlib2026ah "hasDerivWithinAt_mem_tangentConeAt" (relation := adapted)]
theorem hasDerivWithinAt_mem_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {x v : E}
    (hγ0 : γ 0 = x) (hderiv : HasDerivWithinAt γ v (Ici 0) 0)
    (hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ S) : v ∈ posTangentConeAt S x := by
  apply mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (hmem.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hset] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope_def_module, sub_zero, hγ0]

/-- **Scalar lower-right Dini comparison principle**: if `g : ℝ → ℝ` is continuous on `[0, T]`
and satisfies at every `t ∈ [0, T)` the lower-right Dini nonpositivity condition
`∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h`, then `g t ≤ g 0` for all
`t ∈ Set.Icc 0 T`. This differs from [paperlib2026ah] by isolating the native scalar
comparison from tangent-cone, operator-exponential and matrix developments. -/
@[main_result, cite paperlib2026ah "le_of_lower_dini_nonpos" (relation := adapted)]
theorem le_of_lower_dini_nonpos {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hdini : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ g 0 := by
  intro t₀ ht₀
  suffices hε : ∀ ε > 0, g t₀ ≤ g 0 + ε * t₀ by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    by_cases ht₀0 : t₀ = 0
    · subst ht₀0; linarith
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀0)
      simpa only [div_mul_cancel₀ _ ht₀_pos.ne'] using hε (η / t₀) (div_pos hη ht₀_pos)
  intro ε hε
  set A : Set ℝ := {s ∈ Set.Icc 0 t₀ | g s ≤ g 0 + ε * s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, by simp⟩
  have hA_bdd : BddAbove A := ⟨t₀, fun _ hs ↦ hs.1.2⟩
  set s : ℝ := sSup A
  have hs_Icc : s ∈ Set.Icc 0 t₀ :=
    ⟨le_csSup hA_bdd ⟨⟨le_rfl, ht₀.1⟩, by simp⟩, csSup_le hA_ne fun _ hu ↦ hu.1.2⟩
  have hA_closed : IsClosed A := by
    have hcont : ContinuousOn (fun u ↦ g u - (g 0 + ε * u)) (Set.Icc 0 t₀) :=
      (hg.mono (Set.Icc_subset_Icc_right ht₀.2)).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    have hpre : A = Set.Icc 0 t₀ ∩ (fun u ↦ g u - (g 0 + ε * u)) ⁻¹' Set.Iic 0 := by
      ext u; simp [A]
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs_mem : s ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs_eq : s = t₀ := by
    by_contra hne
    have hs_lt : s < t₀ := lt_of_le_of_ne hs_Icc.2 hne
    rcases hdini s ⟨hs_Icc.1, hs_lt.trans_le ht₀.2⟩ ε hε (t₀ - s) (sub_pos.mpr hs_lt) with
      ⟨h, ⟨hh_pos, hh_lt⟩, hgh⟩
    linarith [le_csSup hA_bdd (show s + h ∈ A from
      ⟨⟨by linarith [hs_Icc.1], by linarith⟩, by linarith [hs_mem.2]⟩)]
  simpa only [hs_eq] using hs_mem.2

/-- **Nonlinear Nagumo viability theorem**: let `E` be a proper real normed space, `S : Set E` a
closed set, and `f : E → E` globally Lipschitz (`LipschitzWith L f`) satisfying
`f x ∈ posTangentConeAt S x` for every `x ∈ S`. Then for any `T : ℝ` and any trajectory
`γ : ℝ → E` with `γ 0 ∈ S` and `HasDerivAt γ (f (γ t)) t` for all `t ∈ Set.Icc 0 T`, one has
`γ t ∈ S` for all `t ∈ Set.Icc 0 T`. This differs from [paperlib2026ah] by reusing
the existing native positive tangent-cone sequence API and omitting separate cone foundations. -/
@[cite paperlib2026ah "nagumo_viability" (relation := adapted)]
theorem nagumo_viability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {L : NNReal} {f : E → E} (hf : LipschitzWith L f)
    (htan : ∀ x ∈ S, f x ∈ posTangentConeAt S x)
    {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 ∈ S)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (f (γ t)) t) :
    ∀ t ∈ Set.Icc 0 T, γ t ∈ S := by
  have hSne : S.Nonempty := ⟨γ 0, hγ0⟩
  set φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * φ t
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn fun t ht ↦
        (hγ t ht).continuousAt.continuousWithinAt)
  have hdini : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h := by
    intro t ht ε hε δ hδ
    rcases hS.exists_infDist_eq_dist hSne (γ t) with ⟨p, hpS, hp_dist⟩
    obtain ⟨h, w, hh_pos, hh0, hw, hqS⟩ :=
      mem_posTangentConeAt_iff_exists_seq_pos.mp (htan p hpS)
    let q := fun k ↦ p + h k • w k
    have hq_lim : Tendsto (fun k ↦ (h k)⁻¹ • (q k - p)) atTop (𝓝 (f p)) := by
      simpa only [q, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos _).ne',
        one_smul] using hw
    have hγ_slope : Tendsto (fun k ↦ (h k)⁻¹ • (γ (t + h k) - γ t)) atTop (𝓝 (f (γ t))) :=
      (hγ t ⟨ht.1, ht.2.le⟩).tendsto_slope_zero_right.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh0 (.of_forall hh_pos))
    set r : ℕ → ℝ := fun k ↦
      ‖(h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)‖ + ‖(h k)⁻¹ • (q k - p) - f p‖
    have hr0 : Tendsto r atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    rcases ((hh0.eventually (gt_mem_nhds hδ)).and (hr0.eventually (gt_mem_nhds hε))).exists with
      ⟨k, hhk_lt, hrk_lt⟩
    refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
    have hhk_pos : 0 < h k := hh_pos k
    have hsplit : γ (t + h k) - q k =
        (γ t - p) + h k • (f (γ t) - f p) +
          h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
            ((h k)⁻¹ • (q k - p) - f p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
    have hφ_le : φ (t + h k) ≤ (1 + (L : ℝ) * h k) * φ t + h k * r k := by
      have h1 : φ (t + h k) ≤ ‖γ (t + h k) - q k‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hqS k)
      have htri2 : ‖h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
          ((h k)⁻¹ • (q k - p) - f p))‖ ≤ h k * r k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (γ t - p) (h k • (f (γ t) - f p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
      have hnorm_p : ‖γ t - p‖ = φ t := by rw [← dist_eq_norm, ← hp_dist]
      have hlip : ‖f (γ t) - f p‖ ≤ (L : ℝ) * φ t := by
        simpa only [dist_eq_norm, φ, hp_dist] using hf.dist_le_mul (γ t) p
      have hmul_lip := mul_le_mul_of_nonneg_left hlip hhk_pos.le
      linarith
    have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
      calc Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)
          ≤ Real.exp (-(L : ℝ) * h k) * Real.exp ((L : ℝ) * h k) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t) ≤ g t := by
      have hsplit_exp : Real.exp (-(L : ℝ) * (t + h k)) =
          Real.exp (-(L : ℝ) * t) * Real.exp (-(L : ℝ) * h k) := by rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t)
          = (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) * g t := by
            rw [hsplit_exp]; dsimp only [g]; ring
        _ ≤ 1 * g t := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
        _ = g t := one_mul _
    have hterm2 : Real.exp (-(L : ℝ) * (t + h k)) * (h k * r k) ≤ ε * h k := by
      have hexp1 : Real.exp (-(L : ℝ) * (t + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, ht.1, hhk_pos])
      calc Real.exp (-(L : ℝ) * (t + h k)) * (h k * r k)
          ≤ 1 * (h k * r k) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhk_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ h k * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hrk_lt.le hhk_pos.le
        _ = ε * h k := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (t + h k))).le
    dsimp only [g] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (t + h k))) ((1 + (L : ℝ) * h k) * φ t) (h k * r k)]
  have hg0 : g 0 = 0 := by simp only [g, φ, mul_zero, Real.exp_zero, Metric.infDist_zero_of_mem hγ0]
  intro t ht
  exact (hS.mem_iff_infDist_zero hSne).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right (hg0 ▸ le_of_lower_dini_nonpos hg_cont hdini t ht) (Real.exp_pos _))
    Metric.infDist_nonneg)

/-- Forward invariance of an actual global Lipschitz flow implies the native tangent
condition, without closedness, compactness, properness or finite dimension of the state space. -/
theorem globalLipschitzFlow_tangent_of_forwardInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set E} {L : NNReal} {f : E → E} (hf : LipschitzWith L f)
    (hinv : IsForwardInvariant (globalLipschitzFlow hf) S) :
    ∀ x ∈ S, f x ∈ posTangentConeAt S x := by
  intro x hx
  apply hasDerivWithinAt_mem_posTangentConeAt
    (γ := fun t ↦ globalLipschitzFlow hf t x) ((globalLipschitzFlow hf).map_zero_apply x)
  · simpa only [(globalLipschitzFlow hf).map_zero_apply x] using
      (globalLipschitzFlow_isIntegralCurve hf x 0).hasDerivWithinAt (s := Ici 0)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hinv ht hx

/-- **Nagumo's exact tangency criterion for the actual constructed global flow.**
On proper real normed spaces, a closed set is forward invariant exactly when the
original globally Lipschitz field is in its native positive contingent cone at each point.
This differs from [paperlib2026ah] by deriving the result for constructed nonlinear flows,
rather than requiring an input curve or restricting the equivalence to linear exponentials. -/
@[main_result, cite paperlib2026ah "nagumo_viability" (relation := adapted)]
theorem globalLipschitzFlow_nagumo_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {L : NNReal} {f : E → E} (hf : LipschitzWith L f) :
    IsForwardInvariant (globalLipschitzFlow hf) S ↔
      ∀ x ∈ S, f x ∈ posTangentConeAt S x := by
  refine ⟨globalLipschitzFlow_tangent_of_forwardInvariant hf, ?_⟩
  intro htan t ht x hx
  apply nagumo_viability hS hf htan (γ := fun r ↦ globalLipschitzFlow hf r x)
    (by simpa only [(globalLipschitzFlow hf).map_zero_apply x] using hx)
    (fun r _ ↦ globalLipschitzFlow_isIntegralCurve hf x r) t ⟨ht, le_rfl⟩

/-- Tangency need only be checked on the frontier of a closed set. -/
theorem forall_mem_posTangentConeAt_iff_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsClosed S) (f : E → E) :
    (∀ x ∈ S, f x ∈ posTangentConeAt S x) ↔
      ∀ x ∈ frontier S, f x ∈ posTangentConeAt S x := by
  refine ⟨fun h x hx ↦ h x (hS.frontier_subset hx), fun h x hx ↦ ?_⟩
  by_cases hxint : x ∈ interior S
  · rw [posTangentConeAt, tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxint)]
    trivial
  · exact h x ⟨subset_closure hx, hxint⟩

/-- The exact actual-flow criterion also admits boundary-only tangent data. -/
theorem globalLipschitzFlow_nagumo_frontier_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {L : NNReal} {f : E → E} (hf : LipschitzWith L f) :
    IsForwardInvariant (globalLipschitzFlow hf) S ↔
      ∀ x ∈ frontier S, f x ∈ posTangentConeAt S x :=
  (globalLipschitzFlow_nagumo_iff hS hf).trans (forall_mem_posTangentConeAt_iff_frontier hS f)

end ODE
