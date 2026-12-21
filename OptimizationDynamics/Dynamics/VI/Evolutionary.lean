/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MonotoneFlow.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Operator.NormalCone
import OptimizationDynamics.Operator.MaximalSum

/-!
# Maximal monotone evolutionary variational inequalities (`7.08`)

Connects the library's `SetValuedOperator.normalCone`, `IsMaximallyMonotone.add_normalCone`,
`IsMaximallyMonotone.add_of_continuous`, and Crandall–Liggett mild/strong monotone flow theory
(`Dynamics/MonotoneFlow/`) to **evolutionary variational inequalities** on **arbitrary complete
real Hilbert spaces `H`** (zero `FiniteDimensional` or `EuclideanSpace` restrictions):

* **`evolutionary_vi_maximal_monotone_well_posedness` (`[brezis1973]`, `[bauschke2017]`):**
  Qualified maximal monotone operator `A` plus `normalCone C` (`(A.domain ∩ interior C).Nonempty`):
  unique nonexpansive Crandall–Liggett integral solution remaining in `C`, and strong evolutionary
  VI `HasDerivAt u d t ∧ u t ∈ C ∧ ∃ v ∈ A (u t), ∀ y ∈ C, ⟪d + v, y - u t⟫_ℝ ≥ 0` a.e. on `(0, ∞)`
  from every `x₀ ∈ A.domain ∩ C`.
* **`evolutionary_vi_continuous_monotone_strong_solution` (`[brezis1973]`):**
  Single-valued continuous monotone field `F : H → H` on ANY nonempty closed convex `C ⊆ H` (no
  interior qualification needed!): unique nonexpansive mild/integral evolution and strong
  evolutionary VI a.e. on `(0, ∞)` from every `x₀ ∈ C`.
* **`evolutionary_vi_strong_monotone_exponential_decay` (`[brezis1973]`, `[bauschke2017]`):**
  Exact Crandall–Liggett exponential contraction `‖u t - v t‖ ≤ exp (-κ t) * ‖u 0 - v 0‖` for any
  `κ`-strongly monotone evolutionary VI (proved directly from `(1 + κ h)⁻¹`-contractivity of the
  resolvent and `nonlinearExponentialFormula`, holding for ALL `p, q ∈ closure A.domain`!), and
  exponential convergence to any static VI solution `x⋆`.
* **`evolutionary_vi_steady_state_iff_static_vi` (`[bauschke2017]`):**
  A constant trajectory `u t ≡ x⋆` solves the integral (or strong) evolutionary VI if and only if
  `x⋆` solves the static VI `0 ∈ A x⋆ + N_C x⋆` (and `IsVISolution (fun y ↦ innerSL ℝ (F y)) C x⋆`
  in the single-valued case).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

open SetValuedOperator

section EvolutionaryVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Well-posedness of maximal monotone evolutionary VIs (`7.08`, [brezis1973], [bauschke2017]).**
On an arbitrary complete real Hilbert space `H`, let `C` be closed convex and let `A` be maximally
monotone with a qualification point `x_q ∈ A.domain ∩ interior C`. Then `S := A + normalCone C` is
maximally monotone with domain `A.domain ∩ C`, generates a unique nonexpansive Crandall–Liggett
integral solution semiflow `u t := hS.mildEvolution t x₀` staying in `C` for all `t ≥ 0` from every
`x₀ ∈ closure (A.domain ∩ C)`, and for every `x₀ ∈ A.domain ∩ C` satisfies the strong evolutionary
VI `HasDerivAt u d t ∧ u t ∈ C ∧ ∃ v ∈ A (u t), ∀ y ∈ C, ⟪d + v, y - u t⟫_ℝ ≥ 0` a.e. on `(0, ∞)`.
This differs from [brezis1973] by exposing the native VI formulation directly via
`IsMaximallyMonotone.add_normalCone` and `mildEvolution_hilbert_strong_equation`. -/
@[main_result, cite brezis1973 "Chapter 3, maximal monotone evolutionary variational inequality"
  (relation := adapted)]
theorem evolutionary_vi_maximal_monotone_well_posedness {A : SetValuedOperator H} {C : Set H}
    {x_q : H} (hA : A.IsMaximallyMonotone) (hC : Convex ℝ C) (hcl : IsClosed C)
    (hqA : (A x_q).Nonempty) (hqC : x_q ∈ interior C) :
    let S := A.add (SetValuedOperator.normalCone C)
    ∃ hS : S.IsMaximallyMonotone,
      S.domain = A.domain ∩ C ∧
      (∀ p ∈ closure (A.domain ∩ C),
        IsMonotoneIntegralSolution S (fun t ↦ hS.mildEvolution t p) ∧
        hS.mildEvolution 0 p = p ∧
        (∀ t : ℝ, 0 ≤ t → hS.mildEvolution t p ∈ C)) ∧
      (∀ p ∈ closure (A.domain ∩ C), ∀ q ∈ closure (A.domain ∩ C), ∀ t : ℝ, 0 ≤ t →
        ‖hS.mildEvolution t p - hS.mildEvolution t q‖ ≤ ‖p - q‖) ∧
      (∀ p ∈ A.domain ∩ C,
        ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∃ d : H,
          HasDerivAt (fun s ↦ hS.mildEvolution s p) d t ∧
          hS.mildEvolution t p ∈ C ∧
          ∃ v ∈ A (hS.mildEvolution t p), ∀ y ∈ C, 0 ≤ ⟪d + v, y - hS.mildEvolution t p⟫_ℝ) := by
  intro S
  have hS : S.IsMaximallyMonotone := hA.add_normalCone hC hcl hqA hqC
  have hdom : S.domain = A.domain ∩ C := by
    ext x; constructor
    · rintro ⟨w, v, hv, n, ⟨hxC, _⟩, _⟩; exact ⟨⟨v, hv⟩, hxC⟩
    · rintro ⟨⟨v, hv⟩, hxC⟩
      exact ⟨v, v, hv, 0, ⟨hxC, by simp [OptimizationDynamics.normalCone]⟩, add_zero v⟩
  have hsub : closure S.domain ⊆ C := by
    rw [hdom]
    exact (closure_mono inter_subset_right).trans hcl.closure_eq.le
  refine ⟨hS, hdom, fun p hp ↦ ?_, fun p hp q hq t ht ↦ ?_, fun p hp ↦ ?_⟩
  · have hpS : p ∈ closure S.domain := hdom.symm ▸ hp
    exact ⟨hS.mildEvolution_isIntegralSolution hpS, hS.mildEvolution_zero hpS,
      fun t ht ↦ hsub (hS.mildEvolution_mem_closure_domain hpS ht)⟩
  · have hpS : p ∈ closure S.domain := hdom.symm ▸ hp
    have hqS : q ∈ closure S.domain := hdom.symm ▸ hq
    simpa only [dist_eq_norm] using hS.dist_mildEvolution_le hpS hqS t
  · have hpS : p ∈ S.domain := hdom.symm ▸ hp
    filter_upwards [hS.mildEvolution_hilbert_strong_equation hpS] with t ⟨d, hd, hmem⟩
    rcases hmem with ⟨v, hv, n, ⟨hxC, hnc⟩, heq⟩
    have hn : n = -(d + v) := by
      have : v + n = -d := heq
      have := eq_sub_of_add_eq' this
      rw [this]; abel
    refine ⟨d, hd, hxC, v, hv, fun y hy ↦ ?_⟩
    have h := hnc hy
    rw [hn, map_neg, neg_apply, innerSL_apply_apply] at h
    linarith

/-- **Strong evolutionary VI for continuous monotone fields without interior qualification (`7.08`,
[brezis1973], [bauschke2017]).** On an arbitrary complete real Hilbert space `H`, for ANY nonempty
closed convex set `C ⊆ H` (possibly with empty interior!) and ANY continuous monotone field
`F : H → H`, the sum `S := normalCone C + ofFunction F` is maximally monotone with domain `C`,
generates a unique nonexpansive integral semiflow on `C`, and satisfies the strong evolutionary VI
`HasDerivAt u d t ∧ u t ∈ C ∧ ∀ y ∈ C, ⟪d + F (u t), y - u t⟫_ℝ ≥ 0` a.e. on `(0, ∞)` from every
`x₀ ∈ C`. This differs from [brezis1973] by applying `IsMaximallyMonotone.add_of_continuous`
directly to `normalCone C` with no interior qualification. -/
@[main_result, cite brezis1973 "Chapter 3, continuous monotone evolutionary VI"
  (relation := adapted)]
theorem evolutionary_vi_continuous_monotone_strong_solution {C : Set H} {F : H → H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hC : Convex ℝ C)
    (hm : (ofFunction F).IsMonotone) (hc : Continuous F) :
    let S := (SetValuedOperator.normalCone C).add (ofFunction F)
    ∃ hS : S.IsMaximallyMonotone,
      S.domain = C ∧
      (∀ p ∈ C,
        IsMonotoneIntegralSolution S (fun t ↦ hS.mildEvolution t p) ∧
        hS.mildEvolution 0 p = p ∧
        (∀ t : ℝ, 0 ≤ t → hS.mildEvolution t p ∈ C)) ∧
      (∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, 0 ≤ t →
        ‖hS.mildEvolution t p - hS.mildEvolution t q‖ ≤ ‖p - q‖) ∧
      (∀ p ∈ C,
        ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∃ d : H,
          HasDerivAt (fun s ↦ hS.mildEvolution s p) d t ∧
          hS.mildEvolution t p ∈ C ∧
          ∀ y ∈ C, 0 ≤ ⟪d + F (hS.mildEvolution t p), y - hS.mildEvolution t p⟫_ℝ) := by
  intro S
  have hS : S.IsMaximallyMonotone :=
    (isMaximallyMonotone_normalCone hne hcl hC).add_of_continuous hm hc
  have hdom : S.domain = C := by
    ext x; constructor
    · rintro ⟨w, n, ⟨hxC, _⟩, _, _, _⟩; exact hxC
    · intro hxC
      exact ⟨F x, 0, ⟨hxC, by simp [OptimizationDynamics.normalCone]⟩, F x, rfl, zero_add _⟩
  refine ⟨hS, hdom, fun p hp ↦ ?_, fun p hp q hq t ht ↦ ?_, fun p hp ↦ ?_⟩
  · have hpS : p ∈ closure S.domain := subset_closure (hdom.symm ▸ hp)
    refine ⟨hS.mildEvolution_isIntegralSolution hpS, hS.mildEvolution_zero hpS, fun t ht ↦ ?_⟩
    have := hS.mildEvolution_mem_closure_domain hpS ht
    rwa [hdom, hcl.closure_eq] at this
  · have hpS : p ∈ closure S.domain := subset_closure (hdom.symm ▸ hp)
    have hqS : q ∈ closure S.domain := subset_closure (hdom.symm ▸ hq)
    simpa only [dist_eq_norm] using hS.dist_mildEvolution_le hpS hqS t
  · have hpS : p ∈ S.domain := hdom.symm ▸ hp
    filter_upwards [hS.mildEvolution_hilbert_strong_equation hpS] with t ⟨d, hd, hmem⟩
    rcases hmem with ⟨n, ⟨hxC, hnc⟩, v, hv, heq⟩
    change v = F (hS.mildEvolution t p) at hv
    subst v
    have hn : n = -(d + F (hS.mildEvolution t p)) := by
      have : n + F (hS.mildEvolution t p) = -d := heq
      have := eq_sub_of_add_eq this
      rw [this]; abel
    refine ⟨d, hd, hxC, fun y hy ↦ ?_⟩
    have h := hnc hy
    rw [hn, map_neg, neg_apply, innerSL_apply_apply] at h
    linarith

/-- **Exponential contraction of strongly monotone evolutionary VIs (`7.08`, [brezis1973],
[bauschke2017]).** On an arbitrary complete real Hilbert space `H`, if `S` is maximally monotone
and `κ`-strongly monotone (`κ > 0`), then its Crandall–Liggett mild evolution satisfies the exact
exponential decay bound `‖hS.mildEvolution t p - hS.mildEvolution t q‖ ≤ exp (-κ * t) * ‖p - q‖`
for all `p, q ∈ closure S.domain` and all `t ≥ 0` (proved directly from `(1 + κ h)⁻¹`-contractivity
of the resolvent and the Crandall–Liggett exponential formula). In particular, every trajectory
converges exponentially to any equilibrium `xStar ∈ S.zeros`. This differs from [brezis1973] by
deriving the decay directly from the nonlinear exponential formula without finite-dimensionality. -/
@[main_result, cite brezis1973 "Chapter 3, exponential contraction of strongly monotone semigroups"
  (relation := adapted)]
theorem evolutionary_vi_strong_monotone_exponential_decay {S : SetValuedOperator H} {κ : ℝ}
    (hS : S.IsMaximallyMonotone) (hκ : 0 < κ)
    (hstrong : ∀ x y u v, u ∈ S x → v ∈ S y → κ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) :
    (∀ p ∈ closure S.domain, ∀ q ∈ closure S.domain, ∀ t : ℝ, 0 ≤ t →
      ‖hS.mildEvolution t p - hS.mildEvolution t q‖ ≤ Real.exp (-κ * t) * ‖p - q‖) ∧
    (∀ p ∈ closure S.domain, ∀ xStar ∈ S.zeros, ∀ t : ℝ, 0 ≤ t →
      ‖hS.mildEvolution t p - xStar‖ ≤ Real.exp (-κ * t) * ‖p - xStar‖) := by
  have hres_contr : ∀ h : ℝ, 0 < h → ∀ x y : H,
      ‖hS.eulerStep h x - hS.eulerStep h y‖ ≤ (1 + κ * h)⁻¹ * ‖x - y‖ := fun h hh x y ↦ by
    have hres := hS.isResolvent_eulerStep hh
    have hx := (mem_resolvent_iff hh.ne').mp (hres x)
    have hy := (mem_resolvent_iff hh.ne').mp (hres y)
    have hsm := hstrong _ _ _ _ hx hy
    set a := hS.eulerStep h x
    set b := hS.eulerStep h y
    have hdiff : h⁻¹ • (x - a) - h⁻¹ • (y - b) = h⁻¹ • ((x - y) - (a - b)) := by module
    rw [hdiff, inner_smul_left, RCLike.conj_to_real] at hsm
    have hmul : h * (κ * ‖a - b‖ ^ 2) ≤ ⟪(x - y) - (a - b), a - b⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hsm hh.le
      rw [← mul_assoc h h⁻¹, mul_inv_cancel₀ hh.ne', one_mul] at this
      linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hmul
    have hsq : (1 + κ * h) * ‖a - b‖ ^ 2 ≤ ‖x - y‖ * ‖a - b‖ := by
      calc (1 + κ * h) * ‖a - b‖ ^ 2
          = ‖a - b‖ ^ 2 + h * (κ * ‖a - b‖ ^ 2) := by ring
        _ ≤ ⟪x - y, a - b⟫_ℝ := by linarith
        _ ≤ ‖x - y‖ * ‖a - b‖ := real_inner_le_norm _ _
    have hpos : 0 < 1 + κ * h := by positivity
    by_cases hz : ‖a - b‖ = 0
    · rw [hz]; positivity
    · have hnorm_pos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hlin : (1 + κ * h) * ‖a - b‖ ≤ ‖x - y‖ := by nlinarith
      exact (le_inv_mul_iff₀ hpos).mpr hlin
  have hiter : ∀ (h : ℝ), 0 < h → ∀ (n : ℕ) (p q : H),
      ‖(hS.eulerStep h)^[n] p - (hS.eulerStep h)^[n] q‖ ≤
        ((1 + κ * h)⁻¹) ^ n * ‖p - q‖ := fun h hh n p q ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      calc ‖hS.eulerStep h ((hS.eulerStep h)^[n] p) - hS.eulerStep h ((hS.eulerStep h)^[n] q)‖
          ≤ (1 + κ * h)⁻¹ * ‖(hS.eulerStep h)^[n] p - (hS.eulerStep h)^[n] q‖ :=
            hres_contr h hh _ _
        _ ≤ (1 + κ * h)⁻¹ * (((1 + κ * h)⁻¹) ^ n * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((1 + κ * h)⁻¹) ^ (n + 1) * ‖p - q‖ := by rw [pow_succ']; ring
  have hdecay : ∀ p ∈ closure S.domain, ∀ q ∈ closure S.domain, ∀ t : ℝ, 0 ≤ t →
      ‖hS.mildEvolution t p - hS.mildEvolution t q‖ ≤ Real.exp (-κ * t) * ‖p - q‖ :=
    fun p hp q hq t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [hS.mildEvolution_zero hp, hS.mildEvolution_zero hq]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have htp := hS.nonlinearExponentialFormula hp t
        have htq := hS.nonlinearExponentialFormula hq t
        have hlhs : Tendsto (fun n : ℕ ↦
            ‖(hS.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] p -
              (hS.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] q‖)
            atTop (𝓝 ‖hS.mildEvolution t p - hS.mildEvolution t q‖) :=
          (htp.sub htq).norm
        have hexp_lim : Tendsto (fun n : ℕ ↦ (1 + κ * t / ((n : ℝ) + 1)) ^ (n + 1))
            atTop (𝓝 (Real.exp (κ * t))) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            (Real.tendsto_one_add_div_pow_exp (κ * t)).comp (tendsto_add_atTop_nat 1)
        have hrhs : Tendsto (fun n : ℕ ↦
            ((1 + κ * (t / ((n : ℝ) + 1)))⁻¹) ^ (n + 1) * ‖p - q‖)
            atTop (𝓝 (Real.exp (-κ * t) * ‖p - q‖)) := by
          have hinv := (hexp_lim.inv₀ (Real.exp_ne_zero (κ * t))).mul_const ‖p - q‖
          have heq_lim : (Real.exp (κ * t))⁻¹ * ‖p - q‖ = Real.exp (-κ * t) * ‖p - q‖ := by
            rw [← Real.exp_neg, neg_mul]
          rw [heq_lim] at hinv
          refine hinv.congr fun n ↦ ?_
          rw [inv_pow, mul_div_assoc]
        exact le_of_tendsto_of_tendsto hlhs hrhs
          (Eventually.of_forall fun n ↦ hiter (t / ((n : ℝ) + 1))
            (div_pos ht_pos (by positivity)) (n + 1) p q)
  refine ⟨hdecay, fun p hp xStar hxStar t ht ↦ ?_⟩
  have hmem_dom : xStar ∈ closure S.domain := subset_closure ⟨0, hxStar⟩
  have hconst : IsMonotoneIntegralSolution S (fun _ ↦ xStar) :=
    ⟨continuousOn_const, fun a b _ha hab z v hv ↦ by
      rw [sub_self, zero_div, intervalIntegral.integral_const, smul_eq_mul]
      have hm : 0 ≤ ⟪(0 : H) - v, xStar - z⟫_ℝ := hS.isMonotone hxStar hv
      rw [zero_sub, inner_neg_left] at hm
      exact mul_nonneg (sub_nonneg.mpr hab) hm⟩
  have hfix : hS.mildEvolution t xStar = xStar :=
    (hconst.eq_mildEvolution hS hmem_dom ht).symm
  simpa only [hfix] using hdecay p hp xStar hmem_dom t ht

/-- **Steady states of evolutionary VIs coincide with static VI solutions (`7.08`,
[bauschke2017]).** On an arbitrary real Hilbert space `H`, a constant trajectory `u t ≡ xStar`
solves the monotone integral evolutionary VI for `S = ofFunction F + normalCone C` if and only if
`xStar` solves the static variational inequality `IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar`.
This differs from [bauschke2017] by proving the equivalence directly against
`IsMonotoneIntegralSolution` on arbitrary complete real Hilbert spaces. -/
@[main_result, cite bauschke2017 "Equilibrium points of maximal monotone evolutions and VI"
  (relation := adapted)]
theorem evolutionary_vi_steady_state_iff_static_vi {C : Set H} {F : H → H} {xStar : H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hC : Convex ℝ C)
    (hm : (ofFunction F).IsMonotone) (hc : Continuous F) :
    let S := (ofFunction F).add (SetValuedOperator.normalCone C)
    IsVISolution (fun y ↦ innerSL ℝ (F y)) C xStar ↔
      IsMonotoneIntegralSolution S (fun _ ↦ xStar) := by
  intro S
  have hS : S.IsMaximallyMonotone := by
    have hcomm : S = (SetValuedOperator.normalCone C).add (ofFunction F) := by
      funext x; ext w; constructor
      · rintro ⟨u, hu, v, hv, h⟩; exact ⟨v, hv, u, hu, by rw [add_comm, h]⟩
      · rintro ⟨v, hv, u, hu, h⟩; exact ⟨u, hu, v, hv, by rw [add_comm, h]⟩
    rw [hcomm]
    exact (isMaximallyMonotone_normalCone hne hcl hC).add_of_continuous hm hc
  rw [isVISolution_iff_mem_zeros_add_normalCone]
  constructor
  · intro hz
    refine ⟨continuousOn_const, fun a b _ha hab z v hv ↦ ?_⟩
    rw [sub_self, zero_div, intervalIntegral.integral_const, smul_eq_mul]
    have hm : 0 ≤ ⟪(0 : H) - v, xStar - z⟫_ℝ := hS.isMonotone hz hv
    rw [zero_sub, inner_neg_left] at hm
    exact mul_nonneg (sub_nonneg.mpr hab) hm
  · intro hint
    have hneg : -(0 : H) ∈ S xStar :=
      hint.neg_mem_of_hasDerivAt hS (t := 1) one_pos (hasDerivAt_const 1 xStar)
    exact ⟨F xStar, rfl, -F xStar,
      (by
        rcases hneg with ⟨u, hu, v, hv, e⟩
        change u = F xStar at hu; subst u
        have hv' : v = -F xStar := eq_neg_of_add_eq_zero_right (by simpa only [neg_zero] using e)
        rwa [hv'] at hv),
      add_neg_cancel _⟩

end EvolutionaryVI

end OptimizationDynamics.VI
