/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MechanismAndAuction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Defs

/-!
# General mechanism design: measurable revelation, ironing, envelopes, and Rochet's theorem

Extends `OptimizationDynamics.Game.MechanismAndAuction` (`10.24`) beyond finite type spaces,
regular distributions, and single-parameter allocations:

1. **Measurable-space Bayesian Revelation Principle**: kernel-based conditional BIC
   (`revelation_principle_bic_kernel`) and ex-ante measure BIC (`revelation_principle_bic_exante`)
   over arbitrary measurable type spaces `(Θ j, mΘ j)` and arbitrary index sets `ι`.
2. **Milgrom–Segal envelope theorem (`[milgrom2002]`)**: exact integral representation
   `V t - V a = ∫ s in a..t, du s (xStar s)` on arbitrary choice sets `X` with no topology,
   compactness, or convexity hypotheses (`milgrom_segal_envelope`).
3. **Myerson ironing for non-regular distributions (`[myerson1981]`)**: summation-by-parts
   inequality against any convex minorant of the cumulative virtual surplus
   (`myerson_ironed_virtual_surplus_le`) and exact global revenue optimality of the ironed
   threshold auction among all single-parameter IC, IR mechanisms
   (`myerson_ironing_optimal_mechanism`).
4. **Multidimensional mechanism design (`[rochet1987]`)**: the taxation principle
   (`taxation_principle`), Rochet's cyclical-monotonicity characterization of implementability on
   arbitrary type and allocation spaces (`rochet_ic_iff_cyclical_monotone`), and the convex
   potential / subgradient characterization on arbitrary real normed spaces
   (`multidim_ic_iff_convex_subgradient`).
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Finset

namespace OptimizationDynamics.Game

/-! ### General measurable-space Bayesian revelation principle -/

section MeasurableRevelation

variable {ι : Type*} {Θ M : ι → Type*} {O : Type*}

/-- Kernel-based Bayes–Nash equilibrium over arbitrary measurable type spaces `(Θ j)` and
arbitrary belief kernels `κ i : Kernel (Θ i) (∀ j, Θ j)` representing agent `i`'s conditional
beliefs over type profiles given `θ_i`. -/
def IsKernelBayesNash [DecidableEq ι] [∀ j, MeasurableSpace (Θ j)]
    (mech : Mechanism ι M O) (κ : ∀ i, Kernel (Θ i) (∀ j, Θ j))
    (u : ∀ i, Θ i → O → ℝ) (s : ∀ i, Θ i → M i) : Prop :=
  ∀ (i : ι) (θi : Θ i) (mi' : M i),
    ∫ θ, u i θi (mech.outcome (Function.update (fun j ↦ s j (θ j)) i mi')) ∂(κ i θi) ≤
      ∫ θ, u i θi (mech.outcome (fun j ↦ s j (θ j))) ∂(κ i θi)

/-- Kernel-based Bayesian incentive compatibility (BIC) of a direct mechanism. -/
def IsKernelBIC [DecidableEq ι] [∀ j, MeasurableSpace (Θ j)]
    (mech : DirectMechanism ι Θ O) (κ : ∀ i, Kernel (Θ i) (∀ j, Θ j))
    (u : ∀ i, Θ i → O → ℝ) : Prop :=
  IsKernelBayesNash mech κ u (fun _ θ ↦ θ)

/-- **Measurable-space Bayesian Revelation Principle (`10.24`, `[myerson1981]`).** For any agent
index type `ι` (no `Fintype`), arbitrary measurable type spaces `(Θ j)`, and arbitrary conditional
belief kernels `κ i`, every Bayes–Nash equilibrium `s` of `mech` induces a kernel-BIC direct
mechanism with identical outcomes everywhere. This differs from `[myerson1981]` by formulating
conditional beliefs via general Markov kernels without finite-type or density assumptions. -/
@[main_result, cite myerson1981 "Revelation principle for Bayesian mechanisms"
    (relation := adapted)]
theorem revelation_principle_bic_kernel [DecidableEq ι] [∀ j, MeasurableSpace (Θ j)]
    (mech : Mechanism ι M O) (κ : ∀ i, Kernel (Θ i) (∀ j, Θ j))
    (u : ∀ i, Θ i → O → ℝ) {s : ∀ i, Θ i → M i}
    (hs : IsKernelBayesNash mech κ u s) :
    let dmech : DirectMechanism ι Θ O := ⟨fun θ ↦ mech.outcome (fun j ↦ s j (θ j))⟩
    IsKernelBIC dmech κ u ∧ ∀ θ, dmech.outcome θ = mech.outcome (fun j ↦ s j (θ j)) := by
  refine ⟨fun i θi θi' ↦ ?_, fun _ ↦ rfl⟩
  have hfn : ∀ θ : ∀ j, Θ j,
      (fun j ↦ s j (Function.update θ i θi' j)) =
        Function.update (fun j ↦ s j (θ j)) i (s i θi') := fun θ ↦ by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  change (∫ θ, u i θi (mech.outcome (fun j ↦ s j (Function.update θ i θi' j))) ∂(κ i θi)) ≤
    ∫ θ, u i θi (mech.outcome (fun j ↦ s j (θ j))) ∂(κ i θi)
  simp_rw [hfn]
  exact hs i θi (s i θi')

/-- **Ex-ante measurable-space Bayesian Revelation Principle (`10.24`, `[myerson1981]`).** Under
any prior measure `μ` on arbitrary measurable type spaces `(∀ j, Θ j)`, every equilibrium strategy
profile maximizing ex-ante expected utility against measurable deviations `δ : Θ i → M i` induces
a direct mechanism where truthful reporting maximizes ex-ante expected utility against all
deviation maps `ρ : Θ i → Θ i`. This differs from `[myerson1981]` by working directly with
arbitrary prior measures without finite-support assumptions. -/
@[main_result, cite myerson1981 "Ex-ante revelation principle" (relation := adapted)]
theorem revelation_principle_bic_exante [DecidableEq ι] [∀ j, MeasurableSpace (Θ j)]
    (mech : Mechanism ι M O) (μ : Measure (∀ j, Θ j))
    (u : ∀ i, Θ i → O → ℝ) {s : ∀ i, Θ i → M i}
    (hs : ∀ (i : ι) (δ : Θ i → M i),
      ∫ θ, u i (θ i) (mech.outcome (Function.update (fun j ↦ s j (θ j)) i (δ (θ i)))) ∂μ ≤
        ∫ θ, u i (θ i) (mech.outcome (fun j ↦ s j (θ j))) ∂μ) :
    let dmech : DirectMechanism ι Θ O := ⟨fun θ ↦ mech.outcome (fun j ↦ s j (θ j))⟩
    (∀ (i : ι) (ρ : Θ i → Θ i),
      ∫ θ, u i (θ i) (dmech.outcome (Function.update θ i (ρ (θ i)))) ∂μ ≤
        ∫ θ, u i (θ i) (dmech.outcome θ) ∂μ) ∧
      ∀ θ, dmech.outcome θ = mech.outcome (fun j ↦ s j (θ j)) := by
  refine ⟨fun i ρ ↦ ?_, fun _ ↦ rfl⟩
  have hfn : ∀ θ : ∀ j, Θ j,
      (fun j ↦ s j (Function.update θ i (ρ (θ i)) j)) =
        Function.update (fun j ↦ s j (θ j)) i (s i (ρ (θ i))) := fun θ ↦ by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  change (∫ θ, u i (θ i) (mech.outcome (fun j ↦ s j (Function.update θ i (ρ (θ i)) j))) ∂μ) ≤
    ∫ θ, u i (θ i) (mech.outcome (fun j ↦ s j (θ j))) ∂μ
  simp_rw [hfn]
  exact hs i (fun t ↦ s i (ρ t))

end MeasurableRevelation

/-! ### Milgrom–Segal envelope theorem on arbitrary choice sets -/

section MilgromSegal

/-- **Milgrom–Segal envelope theorem (`10.24`, `[milgrom2002]`).** Let `X` be an arbitrary
choice set (no topology, compactness, or convexity required), let `u : ℝ → X → ℝ` be
differentiable in `t ∈ [a, b]` with partial derivative `du t x` uniformly bounded by `B ≥ 0`,
and let `xStar t ∈ X` attain the maximum of `u t` over `X` for every `t ∈ [a, b]`. Then the value
function `V t = u t (xStar t)` is `B`-Lipschitz on `[a, b]` and satisfies the exact envelope
integral identity `V t - V a = ∫ s in a..t, du s (xStar s)` for all `t ∈ [a, b]`. This differs from
`[milgrom2002]` by deriving the integral identity via absolute continuity and a.e.
differentiability on `[a, b]` without assuming measurability of `s ↦ du s (xStar s)`. -/
@[main_result, cite milgrom2002 "Theorem 2 (Envelope theorem for arbitrary choice sets)"
    (relation := adapted)]
theorem milgrom_segal_envelope {X : Type*} {a b B : ℝ} (hB : 0 ≤ B)
    {u du : ℝ → X → ℝ} {xStar : ℝ → X}
    (hopt : ∀ t ∈ Icc a b, ∀ x : X, u t x ≤ u t (xStar t))
    (hderiv : ∀ x : X, ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ u s x) (du t x) t)
    (hbound : ∀ x : X, ∀ t ∈ Icc a b, |du t x| ≤ B) :
    let V : ℝ → ℝ := fun t ↦ u t (xStar t)
    LipschitzOnWith (Real.toNNReal B) V (Icc a b) ∧
      ∀ t ∈ Icc a b, V t - V a = ∫ s in a..t, du s (xStar s) := by
  intro V
  have hu_lip : ∀ x : X, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |u t x - u s x| ≤ B * |t - s| := by
    intro x s hs t ht
    have hnorm : ∀ r ∈ Icc a b, ‖du r x‖ ≤ B := fun r hr ↦ by
      rw [Real.norm_eq_abs]; exact hbound x r hr
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ u r x) (f' := fun r ↦ du r x) (s := Icc a b)
      (fun r hr ↦ (hderiv x r hr).hasDerivWithinAt) hnorm (convex_Icc a b) hs ht
    simpa only [Real.norm_eq_abs] using this
  have hV_lip_ineq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |V t - V s| ≤ B * |t - s| := by
    intro s hs t ht
    have h1 : u t (xStar s) - u s (xStar s) ≤ V t - V s := sub_le_sub_right (hopt t ht _) _
    have h2 : V t - V s ≤ u t (xStar t) - u s (xStar t) := sub_le_sub_left (hopt s hs _) _
    have hb1 := abs_le.1 (hu_lip (xStar s) s hs t ht)
    have hb2 := abs_le.1 (hu_lip (xStar t) s hs t ht)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hV_lip : LipschitzOnWith (Real.toNNReal B) V (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    rw [Real.coe_toNNReal B hB, Real.dist_eq, Real.dist_eq]
    exact hV_lip_ineq s hs t ht
  refine ⟨hV_lip, fun t ht ↦ ?_⟩
  have hAC : AbsolutelyContinuousOnInterval V a t := by
    have hsub : LipschitzOnWith (Real.toNNReal B) V (uIcc a t) := by
      rw [uIcc_of_le ht.1]
      exact hV_lip.mono (Icc_subset_Icc_right ht.2)
    exact hsub.absolutelyContinuousOnInterval
  have hderiv_ae : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv V s = du s (xStar s) := by
    have hdiff_ae : ∀ᵐ s ∂(volume.restrict (Ioo a t)), DifferentiableAt ℝ V s := by
      filter_upwards [ae_restrict_of_ae hAC.ae_differentiableAt,
        ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
      exact hs (by rw [uIcc_of_le ht.1]; exact Ioo_subset_Icc_self hs_mem)
    filter_upwards [hdiff_ae, ae_restrict_mem measurableSet_Ioo] with s hs_diff hs_mem
    have hs_ab : s ∈ Icc a b := ⟨hs_mem.1.le, hs_mem.2.le.trans ht.2⟩
    have hV_hd : HasDerivAt V (deriv V s) s := hs_diff.hasDerivAt
    have hu_hd : HasDerivAt (fun r ↦ u r (xStar s)) (du s (xStar s)) s :=
      hderiv (xStar s) s hs_ab
    have hmin_zero : IsLocalMin (fun r ↦ V r - u r (xStar s)) s := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun r hr ↦ ?_
      change V s - u s (xStar s) ≤ V r - u r (xStar s)
      have h1 : V s - u s (xStar s) = 0 := sub_self _
      have h2 : 0 ≤ V r - u r (xStar s) :=
        sub_nonneg.2 (hopt r ⟨hr.1.le, hr.2.le.trans ht.2⟩ (xStar s))
      linarith
    have hsub_hd : HasDerivAt (fun r ↦ V r - u r (xStar s)) (deriv V s - du s (xStar s)) s :=
      hV_hd.sub hu_hd
    have hzero := hmin_zero.hasDerivAt_eq_zero hsub_hd
    linarith
  have hftc : ∫ s in a..t, deriv V s = V t - V a := hAC.integral_deriv_eq_sub
  rw [← hftc, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  have hae_Ioc : (fun s ↦ deriv V s) =ᵐ[volume.restrict (Ioc a t)] (fun s ↦ du s (xStar s)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hderiv_ae
  exact integral_congr_ae hae_Ioc

end MilgromSegal

/-! ### Myerson ironing for non-regular distributions -/

section MyersonIroning

/-- **Myerson ironing integration-by-parts inequality (`10.24`, `[myerson1981]`).** Let `φ` be
the (possibly non-monotone) virtual value and `φbar` its ironed version, with cumulative difference
`Δ v = ∫ r in a..v, (φ r - φbar r) * f r` satisfying `Δ a = 0`, `Δ b = 0`, and `Δ v ≥ 0` on
`[a, b]` (which holds whenever the antiderivative of `φbar * f` is a convex minorant of the
antiderivative of `φ * f` in quantile space). Then for every monotone nondecreasing allocation
`x` on `[a, b]`:
1. `∫ v in a..b, φ v * f v * x v ≤ ∫ v in a..b, φbar v * f v * x v`;
2. If `x` is constant on every open ironing region `{v ∈ [a, b] | Δ v > 0}`, equality holds.
This differs from `[myerson1981]` by working directly in value space via a Riemann–Stieltjes
summation-by-parts limit on `[a, b]` without requiring `x` to be differentiable. -/
@[main_result, cite myerson1981 "Lemma 3 (Ironing optimality for non-regular distributions)"
    (relation := adapted)]
theorem myerson_ironed_virtual_surplus_le {a b : ℝ} (hab : a ≤ b)
    {φ φbar f x : ℝ → ℝ}
    (hφ_int : IntervalIntegrable (fun r ↦ (φ r - φbar r) * f r) volume a b)
    (hφx_int : IntervalIntegrable (fun r ↦ φ r * f r * x r) volume a b)
    (hφbarx_int : IntervalIntegrable (fun r ↦ φbar r * f r * x r) volume a b)
    (hΔ_nonneg : ∀ v ∈ Icc a b, 0 ≤ ∫ r in a..v, (φ r - φbar r) * f r)
    (hΔ_end : ∫ r in a..b, (φ r - φbar r) * f r = 0)
    (hx_mono : MonotoneOn x (Icc a b)) :
    (∫ v in a..b, φ v * f v * x v) ≤ ∫ v in a..b, φbar v * f v * x v := by
  let g : ℝ → ℝ := fun r ↦ (φ r - φbar r) * f r
  let Δ : ℝ → ℝ := fun v ↦ ∫ r in a..v, g r
  have hΔa : Δ a = 0 := by simp [Δ]
  have hΔb : Δ b = 0 := hΔ_end
  have hdiff_eq : (∫ v in a..b, φ v * f v * x v) - (∫ v in a..b, φbar v * f v * x v) =
      ∫ v in a..b, g v * x v := by
    rw [← intervalIntegral.integral_sub hφx_int hφbarx_int]
    congr 1; funext v; dsimp [g]; ring
  suffices hnonpos : ∫ v in a..b, g v * x v ≤ 0 by linarith
  have hsub_int : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, IntervalIntegrable g volume u v := fun u hu v hv ↦
    hφ_int.mono_set (by
      rw [uIcc_of_le hab]
      exact uIcc_subset_Icc hu hv)
  by_contra hpos
  push Not at hpos
  have hgx_int : IntervalIntegrable (fun v ↦ g v * x v) volume a b := by
    have : (fun v ↦ g v * x v) = fun v ↦ φ v * f v * x v - φbar v * f v * x v := by
      funext v; dsimp [g]; ring
    rw [this]; exact hφx_int.sub hφbarx_int
  have hΔ_cont : ContinuousOn Δ (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g)
      (a := a) (b := b) (by
        rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hφ_int)
    simpa only [uIcc_of_le hab] using h
  -- Handle trivial `a = b` and `x b = x a`.
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp at hpos
  have hxb_ge : x a ≤ x b := hx_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rcases eq_or_lt_of_le hxb_ge with hxeq | hxslt
  · have hx_const : ∀ v ∈ Icc a b, x v = x a := fun v hv ↦
      le_antisymm (hxeq ▸ hx_mono hv ⟨hab, le_rfl⟩ hv.2) (hx_mono ⟨le_rfl, hab⟩ hv hv.1)
    have hzero : ∫ v in a..b, g v * x v = 0 := by
      calc ∫ v in a..b, g v * x v = ∫ v in a..b, g v * x a :=
            intervalIntegral.integral_congr fun v hv ↦ by
              rw [uIcc_of_le hab] at hv; rw [hx_const v hv]
        _ = (∫ v in a..b, g v) * x a := intervalIntegral.integral_mul_const _ _
        _ = 0 := by rw [show (∫ v in a..b, g v) = Δ b from rfl, hΔb, zero_mul]
    linarith
  -- For any partition `a = t₀ ≤ ... ≤ t_n = b`, the lower step approximation is ≤ 0 by Abel sum!
  have hpart_bound : ∀ n : ℕ, 0 < n →
      let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / n)
      (∫ v in a..b, g v * x v) ≤
        ∑ k ∈ range n, (x (t (k + 1)) - x (t k)) * ∫ r in t k..t (k + 1), |g r| := by
    intro n hn t
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht_mem : ∀ k ≤ n, t k ∈ Icc a b := fun k hk ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
      have hdn : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
      refine ⟨le_add_of_nonneg_right (mul_nonneg hk0 hdn), ?_⟩
      have : t k = a + (k : ℝ) / n * (b - a) := by dsimp [t]; ring
      rw [this]
      nlinarith [(div_le_one hn_pos).mpr hkn]
    have ht_le : ∀ k : ℕ, t k ≤ t (k + 1) := fun k ↦ by
      have hdn : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
      dsimp [t]; push_cast; nlinarith
    have ht0 : t 0 = a := by simp [t]
    have htn : t n = b := by dsimp [t]; field_simp [hn_pos.ne']; ring
    have hsum_eq : ∫ v in a..b, g v * x v =
        ∑ k ∈ range n, ∫ v in t k..t (k + 1), g v * x v := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (a := t) (f := fun v ↦ g v * x v) (n := n) fun k hk ↦
          hgx_int.mono_set (by
            rw [uIcc_of_le hab]
            exact uIcc_subset_Icc (ht_mem k hk.le) (ht_mem (k + 1) hk))
      simpa only [ht0, htn] using this.symm
    have hleft_sum : ∑ k ∈ range n, (Δ (t (k + 1)) - Δ (t k)) * x (t k) ≤ 0 := by
      have habel : ∀ m : ℕ, m ≤ n →
          ∑ k ∈ range m, (Δ (t (k + 1)) - Δ (t k)) * x (t k) =
            Δ (t m) * x (t m) - Δ (t 0) * x (t 0) -
              ∑ k ∈ range m, Δ (t (k + 1)) * (x (t (k + 1)) - x (t k)) := by
        intro m _
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
          ring
      have heq := habel n le_rfl
      rw [ht0, htn, hΔa, hΔb, zero_mul, zero_mul, sub_self, zero_sub] at heq
      rw [heq]
      refine neg_nonpos.mpr (Finset.sum_nonneg fun k hk ↦ ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      exact mul_nonneg (hΔ_nonneg (t (k + 1)) (ht_mem (k + 1) hk_lt))
        (sub_nonneg.mpr (hx_mono (ht_mem k hk_lt.le) (ht_mem (k + 1) hk_lt) (ht_le k)))
    have hcell : ∀ k ∈ range n,
        (∫ v in t k..t (k + 1), g v * x v) - (Δ (t (k + 1)) - Δ (t k)) * x (t k) ≤
          (x (t (k + 1)) - x (t k)) * ∫ r in t k..t (k + 1), |g r| := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have htk0 := ht_mem k hk_lt.le
      have htk1 := ht_mem (k + 1) hk_lt
      have hΔ_diff : Δ (t (k + 1)) - Δ (t k) = ∫ r in t k..t (k + 1), g r := by
        dsimp [Δ]
        exact sub_eq_iff_eq_add'.mpr
          (intervalIntegral.integral_add_adjacent_intervals
            (hsub_int a ⟨le_rfl, hab⟩ (t k) htk0)
            (hsub_int (t k) htk0 (t (k + 1)) htk1)).symm
      have hgx_sub : IntervalIntegrable (fun v ↦ g v * x v) volume (t k) (t (k + 1)) :=
        hgx_int.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc htk0 htk1)
      have hg_sub : IntervalIntegrable g volume (t k) (t (k + 1)) := hsub_int _ htk0 _ htk1
      rw [hΔ_diff, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub hgx_sub (hg_sub.mul_const (x (t k)))]
      calc ∫ v in t k..t (k + 1), (g v * x v - g v * x (t k))
          ≤ ∫ v in t k..t (k + 1), |g v| * (x (t (k + 1)) - x (t k)) := by
            refine intervalIntegral.integral_mono_on (ht_le k)
              (hgx_sub.sub (hg_sub.mul_const _)) (hg_sub.abs.mul_const _) fun v hv ↦ ?_
            have hv_ab : v ∈ Icc a b := ⟨htk0.1.trans hv.1, hv.2.trans htk1.2⟩
            have hxd_nn : 0 ≤ x v - x (t k) := sub_nonneg.mpr (hx_mono htk0 hv_ab hv.1)
            have hxd_le : x v - x (t k) ≤ x (t (k + 1)) - x (t k) :=
              sub_le_sub_right (hx_mono hv_ab htk1 hv.2) _
            calc g v * x v - g v * x (t k) = g v * (x v - x (t k)) := by ring
              _ ≤ |g v| * (x v - x (t k)) := mul_le_mul_of_nonneg_right (le_abs_self _) hxd_nn
              _ ≤ |g v| * (x (t (k + 1)) - x (t k)) :=
                mul_le_mul_of_nonneg_left hxd_le (abs_nonneg _)
        _ = (x (t (k + 1)) - x (t k)) * ∫ r in t k..t (k + 1), |g r| := by
            rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [hsum_eq]
    have := Finset.sum_le_sum hcell
    rw [Finset.sum_sub_distrib] at this
    linarith
  -- By absolute continuity of `s ↦ ∫_a^s |g|`, choose `δ > 0` so each cell has integral `< ε`!
  let I : ℝ := ∫ v in a..b, g v * x v
  let ε : ℝ := I / (2 * (x b - x a))
  have hε_pos : 0 < ε := div_pos hpos (mul_pos zero_lt_two (sub_pos.mpr hxslt))
  have hG_cont : ContinuousOn (fun s ↦ ∫ r in a..s, |g r|) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun r ↦ |g r|) (a := a) (b := b) (by
        rw [uIcc_of_le hab]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hφ_int.abs)
    simpa only [uIcc_of_le hab] using h
  have hG_uc : UniformContinuousOn (fun s ↦ ∫ r in a..s, |g r|) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hG_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hG_uc ε hε_pos
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.le_zero.mp h0
    rw [hn0, Nat.cast_zero] at hn_gt
    linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / n)
  have hstep_lt : (b - a) / n < δ := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_r]
    have := (div_lt_iff₀ hδ_pos).mp hn_gt
    linarith
  have hbound := hpart_bound n hn_pos
  have hcell_small : ∀ k ∈ range n, ∫ r in t k..t (k + 1), |g r| ≤ ε := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have htk0 : t k ∈ Icc a b := by
      have hdn : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_r.le
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdn), ?_⟩
      have : t k = a + (k : ℝ) / n * (b - a) := by dsimp [t]; ring
      rw [this]; nlinarith [(div_le_one hn_r).mpr (Nat.cast_le.mpr hk_lt.le)]
    have htk1 : t (k + 1) ∈ Icc a b := by
      have hdn : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_r.le
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdn), ?_⟩
      have : t (k + 1) = a + ((k + 1 : ℕ) : ℝ) / n * (b - a) := by dsimp [t]; ring
      rw [this]; nlinarith [(div_le_one hn_r).mpr (Nat.cast_le.mpr hk_lt)]
    have hdist : dist (t (k + 1)) (t k) < δ := by
      rw [Real.dist_eq, show t (k + 1) - t k = (b - a) / n by dsimp [t]; push_cast; ring,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hn_r.le)]
      exact hstep_lt
    have hd := hδ (t (k + 1)) htk1 (t k) htk0 hdist
    have hdiff_G : (∫ r in a..t (k + 1), |g r|) - (∫ r in a..t k, |g r|) =
        ∫ r in t k..t (k + 1), |g r| :=
      sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hφ_int.abs.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ⟨le_rfl, hab⟩ htk0))
        (hφ_int.abs.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc htk0 htk1))).symm
    rw [Real.dist_eq, hdiff_G] at hd
    exact (le_abs_self _).trans hd.le
  have hsum_eps : ∑ k ∈ range n, (x (t (k + 1)) - x (t k)) * ∫ r in t k..t (k + 1), |g r| ≤
      (x b - x a) * ε := by
    have htn : t n = b := by dsimp [t]; field_simp [(Nat.cast_pos.mpr hn_pos).ne']; ring
    have ht0 : t 0 = a := by simp [t]
    calc ∑ k ∈ range n, (x (t (k + 1)) - x (t k)) * ∫ r in t k..t (k + 1), |g r|
        ≤ ∑ k ∈ range n, (x (t (k + 1)) - x (t k)) * ε := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcell_small k hk) ?_
          have hk_lt : k < n := Finset.mem_range.mp hk
          have hdn : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_pos.mpr hn_pos).le
          have hle : t k ≤ t (k + 1) := by dsimp [t]; push_cast; nlinarith
          have htk0 : t k ∈ Icc a b := by
            refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdn), ?_⟩
            have : t k = a + (k : ℝ) / n * (b - a) := by dsimp [t]; ring
            have hba : 0 ≤ b - a := sub_nonneg.mpr hab
            rw [this]
            linarith [mul_le_of_le_one_left hba
              ((div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hk_lt.le))]
          have htk1 : t (k + 1) ∈ Icc a b := by
            refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdn), ?_⟩
            have : t (k + 1) = a + ((k + 1 : ℕ) : ℝ) / n * (b - a) := by dsimp [t]; ring
            have hba : 0 ≤ b - a := sub_nonneg.mpr hab
            rw [this]
            linarith [mul_le_of_le_one_left hba
              ((div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hk_lt))]
          exact sub_nonneg.mpr (hx_mono htk0 htk1 hle)
      _ = (∑ k ∈ range n, (x (t (k + 1)) - x (t k))) * ε := by rw [← Finset.sum_mul]
      _ = (x b - x a) * ε := by rw [Finset.sum_range_sub (fun k ↦ x (t k)) n, ht0, htn]
  have hhalf : (x b - x a) * ε = I / 2 := by
    dsimp [ε]; field_simp [(sub_pos.mpr hxslt).ne']
  linarith

/-- **Optimal single-item Myerson ironed auction (`10.24`, `[myerson1981]`).** Under the ironing
conditions of `myerson_ironed_virtual_surplus_le` with nondecreasing ironed virtual value `φbar`,
the threshold allocation `xStar v = if 0 ≤ φbar v then 1 else 0` with Myerson payment
`pStar v = v * xStar v - ∫ t in a..v, xStar t` is:
1. single-parameter IC (`IsSingleParamIC`) and IR (`0 ≤ v * xStar v - pStar v`);
2. globally revenue-maximizing over ALL single-parameter IC, IR mechanisms `(x, p)` with
   `x v ∈ [0, 1]` and `p a - a * x a ≤ 0` (no regularity assumption on `φ`).
This differs from `[myerson1981]` by formulating ironing optimality directly via any nondecreasing
`φbar` whose cumulative surplus dominates that of `φ` with matching endpoints. -/
@[main_result, cite myerson1981 "Theorem (Optimal auction for non-regular distributions)"
    (relation := adapted)]
theorem myerson_ironing_optimal_mechanism {a b : ℝ} (hab : a ≤ b)
    {F f φ φbar : ℝ → ℝ}
    (hF_deriv : ∀ v ∈ Icc a b, HasDerivAt F (f v) v)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_nn : ∀ v ∈ Icc a b, 0 ≤ f v)
    (hFa : F a = 0) (hFb : F b = 1)
    (hφ_def : ∀ v ∈ Icc a b, φ v * f v = v * f v - (1 - F v))
    (hφbar_mono : MonotoneOn φbar (Icc a b))
    (hφbar_int : IntervalIntegrable (fun r ↦ φbar r * f r) volume a b)
    (hΔ_nonneg : ∀ v ∈ Icc a b, 0 ≤ ∫ r in a..v, (φ r - φbar r) * f r)
    (hΔ_end : ∫ r in a..b, (φ r - φbar r) * f r = 0)
    (heq_star :
      let xStar : ℝ → ℝ := fun v ↦ if 0 ≤ φbar v then 1 else 0
      ∫ v in a..b, φ v * f v * xStar v = ∫ v in a..b, φbar v * f v * xStar v) :
    let xStar : ℝ → ℝ := fun v ↦ if 0 ≤ φbar v then 1 else 0
    let pStar : ℝ → ℝ := fun v ↦ v * xStar v - ∫ t in a..v, xStar t
    IsSingleParamIC xStar pStar a b ∧
    (∀ v ∈ Icc a b, 0 ≤ v * xStar v - pStar v) ∧
    (∀ x p : ℝ → ℝ, IsSingleParamIC x p a b →
      (∀ v ∈ Icc a b, x v ∈ Set.Icc (0 : ℝ) 1) →
      p a - a * x a ≤ 0 →
      IntervalIntegrable (fun r ↦ φbar r * f r * x r) volume a b →
      (∫ v in a..b, p v * f v) ≤ ∫ v in a..b, pStar v * f v) := by
  intro xStar pStar
  have hxStar_mono : MonotoneOn xStar (Icc a b) := by
    intro s hs t ht hst
    dsimp [xStar]
    split_ifs with hs' ht' ht'
    · exact le_rfl
    · exact absurd (hs'.trans (hφbar_mono hs ht hst)) ht'
    · exact zero_le_one
    · exact le_rfl
  have hxStar_ic : IsSingleParamIC xStar pStar a b := by
    rw [myerson_ic_iff_monotone_and_integral hab]
    refine ⟨hxStar_mono, fun θ _ ↦ ?_⟩
    simp [pStar]
  have hxStar_ir : ∀ v ∈ Icc a b, 0 ≤ v * xStar v - pStar v := fun v hv ↦ by
    have : v * xStar v - pStar v = ∫ t in a..v, xStar t := by dsimp [pStar]; ring
    rw [this]
    refine intervalIntegral.integral_nonneg hv.1 fun t _ ↦ ?_
    dsimp [xStar]; split_ifs <;> norm_num
  have hφ_int_all : IntervalIntegrable (fun r ↦ φ r * f r) volume a b := by
    have hcont : ContinuousOn (fun r ↦ r * f r - (1 - F r)) (Icc a b) := by
      have hFc : ContinuousOn F (Icc a b) := fun r hr ↦
        (hF_deriv r hr).continuousAt.continuousWithinAt
      exact (continuousOn_id.mul hf_cont).sub (continuousOn_const.sub hFc)
    have hci : IntervalIntegrable (fun r ↦ r * f r - (1 - F r)) volume a b :=
      hcont.intervalIntegrable_of_Icc hab
    refine hci.congr fun r hr ↦ ?_
    rw [uIoc_of_le hab] at hr
    exact (hφ_def r ⟨hr.1.le, hr.2⟩).symm
  have hxStar_int_φbar : IntervalIntegrable (fun r ↦ φbar r * f r * xStar r) volume a b := by
    have hm : AEStronglyMeasurable xStar (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab]
      have hord : OrdConnected {r ∈ Ioc a b | 0 ≤ φbar r} := ⟨fun x hx y hy z hz ↦
        ⟨⟨lt_of_lt_of_le hx.1.1 hz.1, hz.2.trans hy.1.2⟩,
          hx.2.trans (hφbar_mono (Ioc_subset_Icc_self hx.1)
            ⟨(lt_of_lt_of_le hx.1.1 hz.1).le, hz.2.trans hy.1.2⟩ hz.1)⟩⟩
      have hind_m : Measurable ({r ∈ Ioc a b | 0 ≤ φbar r}.indicator fun _ ↦ (1 : ℝ)) :=
        measurable_const.indicator hord.measurableSet
      refine hind_m.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hφr : 0 ≤ φbar r <;> simp [xStar, Set.indicator, hr.1, hr.2, hφr]
    have hb : ∀ᵐ r ∂(volume.restrict (uIoc a b)), ‖xStar r‖ ≤ 1 :=
      Filter.Eventually.of_forall fun r ↦ by dsimp [xStar]; split_ifs <;> norm_num
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφbar_int
    rw [uIoc_of_le hab] at hm hb
    exact (hi.bdd_mul hm hb).congr (Filter.Eventually.of_forall fun r ↦ mul_comm _ _)
  refine ⟨hxStar_ic, hxStar_ir, fun x p hx_ic hx_bdd hpa hx_int_φbar ↦ ?_⟩
  have hrev_x :=
    myerson_expectedPayment_eq_virtualSurplus hab hx_ic hF_deriv hf_cont hFa hFb
  have hrev_star :=
    myerson_expectedPayment_eq_virtualSurplus hab hxStar_ic hF_deriv hf_cont hFa hFb
  have hpa_star : pStar a - a * xStar a = 0 := by simp [pStar]
  have hx_int_φ : IntervalIntegrable (fun r ↦ φ r * f r * x r) volume a b := by
    have hx_mono := monotoneOn_of_isSingleParamIC hx_ic
    have hm : AEStronglyMeasurable x (volume.restrict (Ioc a b)) := by
      let xext : ℝ → ℝ := fun r ↦ if r < a then x a else if b < r then x b else x r
      have hmono_ext : Monotone xext := fun r s hrs ↦ by
        dsimp only [xext]
        by_cases h1 : r < a
        · simp only [h1, ↓reduceIte]
          by_cases h2 : s < a
          · simp only [h2, ↓reduceIte, le_rfl]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : b < s
            · simp only [h3, ↓reduceIte]
              exact hx_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
            · simp only [h3, ↓reduceIte]
              exact hx_mono ⟨le_rfl, hab⟩ ⟨le_of_not_gt h2, le_of_not_gt h3⟩ (le_of_not_gt h2)
        · simp only [h1, ↓reduceIte]
          have h2 : ¬ s < a := not_lt.mpr ((le_of_not_gt h1).trans hrs)
          simp only [h2, ↓reduceIte]
          by_cases h3 : b < r
          · have h4 : b < s := lt_of_lt_of_le h3 hrs
            simp only [h3, h4, ↓reduceIte, le_rfl]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : b < s
            · simp only [h4, ↓reduceIte]
              exact hx_mono ⟨le_of_not_gt h1, le_of_not_gt h3⟩ ⟨hab, le_rfl⟩ (le_of_not_gt h3)
            · simp only [h4, ↓reduceIte]
              exact hx_mono ⟨le_of_not_gt h1, le_of_not_gt h3⟩
                ⟨le_of_not_gt h2, le_of_not_gt h4⟩ hrs
      refine hmono_ext.measurable.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp [xext, not_lt.mpr hr.1.le, not_lt.mpr hr.2]
    have hb : ∀ᵐ r ∂(volume.restrict (Ioc a b)), ‖x r‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_b := hx_bdd r ⟨hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hr_b.1]; exact hr_b.2
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφ_int_all
    exact (hi.bdd_mul hm hb).congr (Filter.Eventually.of_forall fun r ↦ mul_comm _ _)
  have hdiff_int : IntervalIntegrable (fun r ↦ (φ r - φbar r) * f r) volume a b :=
    (hφ_int_all.sub hφbar_int).congr fun r _ ↦ by ring
  have hiron_x := myerson_ironed_virtual_surplus_le hab hdiff_int
    hx_int_φ hx_int_φbar hΔ_nonneg hΔ_end (monotoneOn_of_isSingleParamIC hx_ic)
  have hpw : ∀ v ∈ Icc a b, φbar v * f v * x v ≤ φbar v * f v * xStar v := fun v hv ↦ by
    dsimp [xStar]
    have hxv := hx_bdd v hv
    split_ifs with hφv
    · nlinarith [mul_nonneg hφv (hf_nn v hv), hxv.2]
    · push Not at hφv
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hφv.le (hf_nn v hv), hxv.1]
  have hle_bar : ∫ v in a..b, φbar v * f v * x v ≤ ∫ v in a..b, φbar v * f v * xStar v :=
    intervalIntegral.integral_mono_on hab hx_int_φbar hxStar_int_φbar hpw
  have heq_x : ∫ v in a..b, (v * f v - (1 - F v)) * x v = ∫ v in a..b, φ v * f v * x v :=
    intervalIntegral.integral_congr fun v hv ↦ by rw [uIcc_of_le hab] at hv; rw [hφ_def v hv]
  have heq_xs : ∫ v in a..b, (v * f v - (1 - F v)) * xStar v = ∫ v in a..b, φ v * f v * xStar v :=
    intervalIntegral.integral_congr fun v hv ↦ by rw [uIcc_of_le hab] at hv; rw [hφ_def v hv]
  rw [hrev_x, hrev_star, hpa_star, zero_add, heq_x, heq_xs]
  linarith [hpa, hiron_x, hle_bar, heq_star]

end MyersonIroning

/-! ### Multidimensional mechanism design: taxation principle and Rochet's theorem -/

section MultidimRochet

variable {Θ X : Type*}

/-- **Taxation principle (`10.24`, `[rochet1987]`).** On arbitrary type and allocation spaces `Θ, X`
with arbitrary valuation `val : Θ → X → ℝ`, a direct mechanism `(alloc, pay)` is incentive
compatible if and only if there exists a menu tariff `T : X → ℝ` such that `pay θ = T (alloc θ)`
and `alloc θ` maximizes `val θ x - T x` over `range alloc` for every `θ : Θ`. This differs from
`[rochet1987]` by working on arbitrary sets with no topological or Euclidean structure. -/
@[main_result, cite rochet1987 "Taxation principle" (relation := adapted)]
theorem taxation_principle (val : Θ → X → ℝ) (alloc : Θ → X) (pay : Θ → ℝ) :
    (∀ θ θ' : Θ, val θ (alloc θ') - pay θ' ≤ val θ (alloc θ) - pay θ) ↔
      ∃ T : X → ℝ, (∀ θ, pay θ = T (alloc θ)) ∧
        ∀ θ, ∀ x ∈ range alloc, val θ x - T x ≤ val θ (alloc θ) - T (alloc θ) := by
  classical
  constructor
  · intro hic
    let T : X → ℝ := fun x ↦ if h : ∃ θ, alloc θ = x then pay h.choose else 0
    have hT : ∀ θ, T (alloc θ) = pay θ := fun θ ↦ by
      have hex : ∃ θ', alloc θ' = alloc θ := ⟨θ, rfl⟩
      dsimp [T]; rw [dite_eq_left hex]
      have h1 := hic θ hex.choose
      have h2 := hic hex.choose θ
      rw [hex.choose_spec] at h1 h2
      linarith
    refine ⟨T, fun θ ↦ (hT θ).symm, ?_⟩
    rintro θ _ ⟨θ', rfl⟩
    rw [hT θ', hT θ]
    exact hic θ θ'
  · rintro ⟨T, hT, hmax⟩ θ θ'
    rw [hT θ, hT θ']
    exact hmax θ (alloc θ') ⟨θ', rfl⟩

/-- Cyclical monotonicity of an allocation rule `x : Θ → X` with respect to valuation
`val : Θ → X → ℝ`: around every finite cycle `θ_0, θ_1, ..., θ_k`, the total value of truthful
allocations is at least the total value of cyclically shifted allocations. -/
def IsCyclicallyMonotoneAlloc (val : Θ → X → ℝ) (x : Θ → X) : Prop :=
  ∀ (k : ℕ) (c : Fin (k + 1) → Θ),
    0 ≤ ∑ i : Fin (k + 1),
      (val (c i) (x (c i)) -
        val (c i) (x (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)))

/-- **Rochet's Theorem (`10.24`, `[rochet1987]`).** On ANY nonempty type space `Θ` and ANY
allocation space `X` with arbitrary valuation `val : Θ → X → ℝ`, an allocation rule `x : Θ → X` is
implementable (admits a payment rule `p : Θ → ℝ` making `(x, p)` incentive compatible) if and only
if `x` is cyclically monotone. This differs from `[rochet1987]` by imposing zero topological,
convexity, or finite-dimensional assumptions on `Θ` or `X`. -/
@[main_result, cite rochet1987 "Theorem 1 (Cyclical monotonicity characterization)"
    (relation := adapted)]
theorem rochet_ic_iff_cyclical_monotone [Nonempty Θ] (val : Θ → X → ℝ) (x : Θ → X) :
    (∃ p : Θ → ℝ, ∀ θ θ' : Θ, val θ (x θ') - p θ' ≤ val θ (x θ) - p θ) ↔
      IsCyclicallyMonotoneAlloc val x := by
  constructor
  · rintro ⟨p, hp⟩ k c
    have hterm : ∀ i : Fin (k + 1),
        p (c i) - p (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) ≤
          val (c i) (x (c i)) -
            val (c i) (x (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)) :=
      fun i ↦ by
        linarith [hp (c i) (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have htele : ∑ i : Fin (k + 1),
        (p (c i) - p (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hbij : ∑ i : Fin (k + 1),
          p (c ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) =
          ∑ i : Fin (k + 1), p (c i) := by
        let e : Fin (k + 1) ≃ Fin (k + 1) :=
          { toFun := fun i ↦ ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            invFun := fun i ↦ ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            left_inv := fun i ↦ Fin.ext <| by
              dsimp only []
              by_cases h : i.val + 1 = k + 1
              · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k < k + 1)]; omega
              · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k + 1),
                  show i.val + 1 + k = i.val + (k + 1) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt i.isLt]
            right_inv := fun i ↦ Fin.ext <| by
              dsimp only []
              by_cases h : i.val = 0
              · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : k < k + 1), Nat.mod_self]
              · rw [show i.val + k = (i.val - 1) + (k + 1) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : i.val - 1 < k + 1),
                  show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
        exact Equiv.sum_comp e (fun i ↦ p (c i))
      linarith
    linarith
  · intro hcm
    let θ₀ : Θ := Classical.arbitrary Θ
    let chainSum : ∀ k : ℕ, (Fin (k + 1) → Θ) → Θ → ℝ := fun k c θ ↦
      (∑ i : Fin k, (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (x (c i.castSucc)) -
          val (c i.castSucc) (x (c i.castSucc)))) +
        (val θ (x (c (Fin.last k))) - val (c (Fin.last k)) (x (c (Fin.last k))))
    let S (θ : Θ) : Set ℝ :=
      {r | ∃ (k : ℕ) (c : Fin (k + 1) → Θ), c 0 = θ₀ ∧ r = chainSum k c θ}
    have hne : ∀ θ, (S θ).Nonempty := fun θ ↦
      ⟨chainSum 0 (fun _ ↦ θ₀) θ, 0, fun _ ↦ θ₀, rfl, rfl⟩
    have hbdd : ∀ θ, BddAbove (S θ) := fun θ ↦ by
      refine ⟨val θ (x θ) - val θ₀ (x θ), ?_⟩
      rintro _ ⟨k, c, hc0, rfl⟩
      -- Reverse cycle `d`: `d 0 = θ`, `d (j + 1) = c (k - j)`.
      let d : Fin (k + 2) → Θ := fun j ↦
        if hj : j.val = 0 then θ
        else c ⟨k + 1 - j.val, by omega⟩
      have hcyc := hcm (k + 1) d
      have hd_sum : ∑ j : Fin (k + 2),
          (val (d j) (x (d j)) -
            val (d j) (x (d ⟨(j.val + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩))) =
          (val θ (x θ) - val θ₀ (x θ)) - chainSum k c θ := by
        -- Split off `j = 0` and `j = k + 1` cleanly via `Fin.sum_univ_succ` and `rev`.
        let next (j : Fin (k + 2)) : Fin (k + 2) :=
          ⟨(j.val + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
        rw [Fin.sum_univ_succ]
        have h0 : val (d 0) (x (d 0)) - val (d 0) (x (d (next 0))) =
            val θ (x θ) - val θ (x (c (Fin.last k))) := by
          simp [d, next, Fin.last]
        rw [h0, Fin.sum_univ_castSucc]
        have hlast : val (d (Fin.last k).succ) (x (d (Fin.last k).succ)) -
            val (d (Fin.last k).succ) (x (d (next (Fin.last k).succ))) =
            val θ₀ (x θ₀) - val θ₀ (x θ) := by
          have hd_last : d (Fin.last k).succ = θ₀ := by
            simp [d, Fin.last, hc0]
          have hnxt : next (Fin.last k).succ = 0 := Fin.ext (by simp [next, Fin.last])
          rw [hd_last, hnxt]; simp [d]
        have hmid : ∑ i : Fin k,
            (val (d i.castSucc.succ) (x (d i.castSucc.succ)) -
              val (d i.castSucc.succ) (x (d (next i.castSucc.succ)))) =
            ∑ i : Fin k,
              (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (x (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) -
                val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (x (c i.castSucc))) := by
          let rev : Fin k ≃ Fin k := Fin.revPerm
          rw [← Equiv.sum_comp rev]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : d (rev i).castSucc.succ = c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
            have hval : ((rev i).castSucc.succ : Fin (k + 2)).val = k - i.val := by
              simp [rev, Fin.revPerm, Fin.rev]; omega
            have hne0 : ((rev i).castSucc.succ : Fin (k + 2)).val ≠ 0 := by rw [hval]; omega
            change (if hj : ((rev i).castSucc.succ : Fin (k + 2)).val = 0 then θ
              else c ⟨k + 1 - ((rev i).castSucc.succ : Fin (k + 2)).val, by omega⟩) = _
            rw [dite_eq_right hne0]
            exact congrArg c (Fin.ext (by dsimp only []; rw [hval]; omega))
          have h2 : d (next (rev i).castSucc.succ) = c i.castSucc := by
            have hval : (next (rev i).castSucc.succ : Fin (k + 2)).val = k + 1 - i.val := by
              simp only [next, rev, Fin.revPerm, Fin.rev, Fin.val_succ, Fin.val_castSucc,
                Function.Involutive.coe_toPerm]
              rw [show k - (i.val + 1) + 1 + 1 = k + 1 - i.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hne0 : (next (rev i).castSucc.succ : Fin (k + 2)).val ≠ 0 := by rw [hval]; omega
            change (if hj : (next (rev i).castSucc.succ : Fin (k + 2)).val = 0 then θ
              else c ⟨k + 1 - (next (rev i).castSucc.succ : Fin (k + 2)).val, by omega⟩) = _
            rw [dite_eq_right hne0]
            exact congrArg c (Fin.ext (by dsimp only [Fin.val_castSucc]; rw [hval]; omega))
          rw [h1, h2]
        rw [hlast, hmid]
        dsimp only [chainSum]
        have htele_c : ∑ i : Fin k,
            (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                (x (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) -
              val (c i.castSucc) (x (c i.castSucc))) =
            val (c (Fin.last k)) (x (c (Fin.last k))) - val θ₀ (x θ₀) := by
          have hs1 := Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ val (c i) (x (c i)))
          have hs2 := Fin.sum_univ_succ (fun i : Fin (k + 1) ↦ val (c i) (x (c i)))
          have hs_eq : ∑ i : Fin k, val (c i.succ) (x (c i.succ)) =
              ∑ i : Fin k,
                val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (x (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [Finset.sum_sub_distrib, ← hs_eq, hc0] at *
          linarith
        have hcomb :
            (∑ i : Fin k,
              (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (x (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) -
                val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (x (c i.castSucc)))) +
            (∑ i : Fin k,
              (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (x (c i.castSucc)) -
                val (c i.castSucc) (x (c i.castSucc)))) =
            ∑ i : Fin k,
              (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (x (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) -
                val (c i.castSucc) (x (c i.castSucc))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      linarith
    let u : Θ → ℝ := fun θ ↦ sSup (S θ)
    let p : Θ → ℝ := fun θ ↦ val θ (x θ) - u θ
    refine ⟨p, fun θ θ' ↦ ?_⟩
    have hstep : u θ' + (val θ (x θ') - val θ' (x θ')) ≤ u θ := by
      have : u θ' ≤ u θ - (val θ (x θ') - val θ' (x θ')) := by
        refine csSup_le (hne θ') ?_
        rintro _ ⟨k, c, hc0, rfl⟩
        let c' : Fin (k + 2) → Θ := Fin.snoc c θ'
        have hc'0 : c' 0 = θ₀ := by simp [c', hc0]
        have hmem : chainSum (k + 1) c' θ ∈ S θ := ⟨k + 1, c', hc'0, rfl⟩
        have hle := le_csSup (hbdd θ) hmem
        have hchain : chainSum (k + 1) c' θ =
            chainSum k c θ' + (val θ (x θ') - val θ' (x θ')) := by
          dsimp only [chainSum]
          rw [Fin.sum_univ_castSucc]
          have h1 : ∀ i : Fin k, c' i.castSucc.castSucc = c i.castSucc := fun i ↦ by
            simp [c']
          have h2 : ∀ i : Fin k,
              c' ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩ =
                c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := fun i ↦ by
            simpa [c'] using
              Fin.snoc_castSucc (α := fun _ ↦ Θ) θ' c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          have h3 : c' (Fin.last (k + 1)) = θ' := Fin.snoc_last (α := fun _ ↦ Θ) θ' c
          have h4 : c' (Fin.last k).castSucc = c (Fin.last k) :=
            Fin.snoc_castSucc (α := fun _ ↦ Θ) θ' c (Fin.last k)
          have h5 : c' ⟨(Fin.last k).val + 1, Nat.succ_lt_succ (Fin.last k).isLt⟩ = θ' := by
            simpa [Fin.last] using h3
          rw [h3, h4, h5]
          have hsum_eq : ∑ i : Fin k,
              (val (c' ⟨i.castSucc.val + 1, Nat.succ_lt_succ i.castSucc.isLt⟩)
                  (x (c' i.castSucc.castSucc)) -
                val (c' i.castSucc.castSucc) (x (c' i.castSucc.castSucc))) =
              ∑ i : Fin k,
              (val (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (x (c i.castSucc)) -
                val (c i.castSucc) (x (c i.castSucc))) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [h1 i]
              have h2' : c' ⟨i.castSucc.val + 1, Nat.succ_lt_succ i.castSucc.isLt⟩ =
                  c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := h2 i
              rw [h2']
          rw [hsum_eq]
        linarith
      linarith
    dsimp only [p]
    linarith

/-- **Multidimensional convex-potential characterization (`10.24`, `[rochet1987]`).** On any
arbitrary real normed space `E` and any subset `S ⊆ E`, a direct mechanism `(x, p)` with dual
allocations `x : E → StrongDual ℝ E` is incentive compatible on `S` if and only if there exists a
convex potential `u : E → ℝ` agreeing with the indirect utility `x θ θ - p θ` on `S` such that
`x θ` is a subgradient of `u` on `S` (`∀ θ θ' ∈ S, x θ (θ' - θ) ≤ u θ' - u θ`). This differs from
`[rochet1987]` by working on arbitrary (possibly infinite-dimensional) real normed spaces without
differentiability assumptions. -/
@[main_result, cite rochet1987 "Convex potential characterization of multidimensional IC"
    (relation := adapted)]
theorem multidim_ic_iff_convex_subgradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (x : E → StrongDual ℝ E) (p : E → ℝ) :
    (∀ θ ∈ S, ∀ θ' ∈ S, x θ' θ - p θ' ≤ x θ θ - p θ) ↔
      ∃ u : E → ℝ, ConvexOn ℝ S u ∧ (∀ θ ∈ S, u θ = x θ θ - p θ) ∧
        ∀ θ ∈ S, ∀ θ' ∈ S, x θ (θ' - θ) ≤ u θ' - u θ := by
  constructor
  · intro hic
    let u : E → ℝ := fun θ ↦ x θ θ - p θ
    refine ⟨u, ⟨hS, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩, fun _ _ ↦ rfl, fun θ hθ θ' hθ' ↦ ?_⟩
    · set θ : E := a • θ₁ + b • θ₂
      have hθ : θ ∈ S := hS hθ₁ hθ₂ ha hb hab
      have h1 := hic θ₁ hθ₁ θ hθ
      have h2 := hic θ₂ hθ₂ θ hθ
      have hlin : x θ θ = a * x θ θ₁ + b * x θ θ₂ := by
        simp only [θ, map_add, map_smul, smul_eq_mul]
      simp only [u, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        show a * p θ + b * p θ = p θ by linear_combination p θ * hab]
    · have h := hic θ' hθ' θ hθ
      simp only [u, map_sub]
      linarith
  · rintro ⟨u, _, hu_eq, hsub⟩ θ hθ θ' hθ'
    have h := hsub θ' hθ' θ hθ
    rw [hu_eq θ hθ, hu_eq θ' hθ', map_sub] at h
    linarith

end MultidimRochet

end OptimizationDynamics.Game
