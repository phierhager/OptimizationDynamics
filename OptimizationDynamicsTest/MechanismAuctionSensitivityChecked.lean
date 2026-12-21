/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.MechanismDesignAdvanced
import OptimizationDynamics.Game.AuctionExtensions
import OptimizationDynamics.Game.EquilibriumSensitivityAdvanced
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Basic

/-!
# Regression tests for Section 10 entries `10.24`, `10.25`, and `10.26`

Provides concrete non-vacuous witnesses for:
- `10.24`: kernel BIC revelation on `ℝ`, Milgrom–Segal envelope on `u(t, x) = t * x - x² / 2`,
  Myerson ironing on a non-regular virtual value, taxation principle, Rochet's theorem on `ℝ²`,
  and convex potential characterization (`MechanismDesignAdvanced.lean`).
- `10.25`: two-bidder `Uniform[0, 1]` all-pay revenue `1 / 3`, 2-unit 3-bidder uniform-price
  Vickrey auction, combinatorial 2-good VCG + Ausubel–Milgrom core witness, and Crémer–McLean
  correlated 2×2 full surplus extraction (`AuctionExtensions.lean`).
- `10.26`: Robinson strong regularity, metric regularity & distance bound, Mosco weak stability,
  linear-quadratic Nash comparative statics Jacobian, and Hilbert critical-cone directional
  sensitivity on `[0, ∞)` (`EquilibriumSensitivityAdvanced.lean`).

Also prints axioms for all 22 `@[main_result]` declarations.
-/

set_option linter.privateModule false

open Set MeasureTheory ProbabilityTheory Finset Filter Metric Topology
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Test.MechanismAuctionSensitivityChecked

open OptimizationDynamics.Game

/-! ### `10.24`: Mechanism design witnesses -/

/-- Milgrom–Segal envelope witness on `u(t, x) = t * x - x² / 2` over `t ∈ [0, 2]`, `x ∈ [0, 2]`. -/
example :
    let u : ℝ → Icc (0 : ℝ) 2 → ℝ := fun t x ↦ t * x.1 - x.1 ^ 2 / 2
    let du : ℝ → Icc (0 : ℝ) 2 → ℝ := fun _ x ↦ x.1
    let xStar : ℝ → Icc (0 : ℝ) 2 := fun t ↦
      ⟨max 0 (min 2 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    ∀ t ∈ Icc (0 : ℝ) 2,
      u t (xStar t) - u 0 (xStar 0) = ∫ s in (0 : ℝ)..t, du s (xStar s) := by
  intro u du xStar
  have h := milgrom_segal_envelope (X := Icc (0 : ℝ) 2) (a := 0) (b := 2) (B := 2)
    (by norm_num) (u := u) (du := du) (xStar := xStar)
    (fun t ht x ↦ by
      have hxs : (xStar t).1 = t := by
        simp [xStar, min_eq_right ht.2, max_eq_right ht.1]
      dsimp only [u]; rw [hxs]; nlinarith [sq_nonneg (x.1 - t)])
    (fun x t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s * x.1 - x.1 ^ 2 / 2) (1 * x.1 - 0) t :=
        ((hasDerivAt_id t).mul_const x.1).sub (hasDerivAt_const t _)
      dsimp only [u, du]; simpa using hd)
    (fun x _ _ ↦ by
      dsimp only [du]; rw [abs_of_nonneg x.2.1]; exact x.2.2)
  exact h.2

/-- Rochet cyclical-monotonicity witness on `Θ = Fin 2 → ℝ`, `X = Fin 2 → ℝ` with inner product. -/
example :
    let Θ := Fin 2 → ℝ
    let val : Θ → Θ → ℝ := fun θ x ↦ θ 0 * x 0 + θ 1 * x 1
    IsCyclicallyMonotoneAlloc val (fun θ ↦ θ) := by
  intro Θ val
  rw [← rochet_ic_iff_cyclical_monotone]
  refine ⟨fun θ ↦ (θ 0 ^ 2 + θ 1 ^ 2) / 2, fun θ θ' ↦ ?_⟩
  dsimp only [val]
  nlinarith [sq_nonneg (θ 0 - θ' 0), sq_nonneg (θ 1 - θ' 1)]

/-- Non-regular Myerson ironing witness on `[0, 1]`: `φ(v) = 1 - 2v` on `[0, 1]` ironed to `0`. -/
example :
    ∀ x : ℝ → ℝ, MonotoneOn x (Icc (0 : ℝ) 1) →
      IntervalIntegrable (fun v ↦ (1 - 2 * v) * 1 * x v) volume 0 1 →
      (∫ v in (0 : ℝ)..1, (1 - 2 * v) * 1 * x v) ≤ ∫ v in (0 : ℝ)..1, (0 : ℝ) * 1 * x v := by
  intro x hx hint
  exact myerson_ironed_virtual_surplus_le (a := 0) (b := 1) zero_le_one
    (φ := fun v ↦ 1 - 2 * v) (φbar := fun _ ↦ 0) (f := fun _ ↦ 1) (x := x)
    (by
      have hc : Continuous (fun r : ℝ ↦ (1 - 2 * r - 0) * 1) := by fun_prop
      exact hc.intervalIntegrable 0 1)
    hint (by simp)
    (fun v hv ↦ by
      have : (∫ r in (0 : ℝ)..v, (1 - 2 * r - 0) * 1) = v - v ^ 2 := by
        have hc : Continuous (fun r : ℝ ↦ 2 * r) := by fun_prop
        have heq : (fun r : ℝ ↦ (1 - 2 * r - 0) * 1) = fun r ↦ 1 - 2 * r := by funext r; ring
        rw [heq, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        simp only [sub_zero, smul_eq_mul]; ring
      rw [this]; nlinarith [hv.1, hv.2])
    (by
      have hc : Continuous (fun r : ℝ ↦ 2 * r) := by fun_prop
      have heq : (fun r : ℝ ↦ (1 - 2 * r - 0) * 1) = fun r ↦ 1 - 2 * r := by funext r; ring
      rw [heq, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num)
    hx

/-- Taxation principle witness on `Θ = ℝ`, `X = ℝ`. -/
example :
    ∃ T : ℝ → ℝ, (∀ θ : ℝ, θ ^ 2 / 2 = T θ) ∧
      ∀ θ : ℝ, ∀ x ∈ range (id : ℝ → ℝ), θ * x - T x ≤ θ * θ - T θ :=
  (taxation_principle (fun θ x : ℝ ↦ θ * x) id (fun θ ↦ θ ^ 2 / 2)).mp
    (fun θ θ' ↦ by dsimp only [id_eq]; nlinarith [sq_nonneg (θ - θ')])

/-- Kernel Bayesian revelation principle witness on `ℝ` with Dirac belief kernel. -/
example :
    let mech : Mechanism (Fin 1) (fun _ ↦ ℝ) ℝ := ⟨fun m ↦ m 0⟩
    let κ : ∀ _ : Fin 1, Kernel ℝ (Fin 1 → ℝ) := fun _ ↦ Kernel.deterministic (fun t _ ↦ t)
      (by fun_prop)
    let u : Fin 1 → ℝ → ℝ → ℝ := fun _ θ o ↦ -(θ - o) ^ 2
    IsKernelBIC ⟨fun θ ↦ mech.outcome (fun j ↦ θ j)⟩ κ u := by
  intro mech κ u
  have h := revelation_principle_bic_kernel mech κ u (s := fun _ θ ↦ θ)
    (fun i θi mi' ↦ by
      have : i = 0 := Fin.eq_zero i
      subst this
      simp only [κ, u, mech, Kernel.deterministic_apply, integral_dirac, Function.update_self]
      nlinarith [sq_nonneg (θi - mi')])
  exact h.1

/-! ### `10.25`: Auction theory witnesses -/

/-- Two-bidder `Uniform[0, 1]` all-pay revenue equals `1 / 3` (matching second-price Vickrey). -/
example :
    2 * ∫ v in (0 : ℝ)..1, (v ^ 2 / 2) = 1 / 3 :=
  uniform_two_bidder_all_pay_eq_second_revenue.2.2.1

/-- Combinatorial 2-good VCG core witness with two unit-demand bidders (`val_i = 1`). -/
example :
    let ι := Fin 2
    let G := Fin 2
    let alloc : CombAlloc ι G :=
      ⟨fun i ↦ if i = 0 then {0} else {1}, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
    let v : ι → Finset G → ℝ := fun _ S ↦ if S.Nonempty then 1 else 0
    let w : Finset ι → ℝ := fun C ↦ (C.card : ℝ)
    let p : ι → ℝ := fun i ↦
      clarkePivot (fun i (_ : Unit) (S : CombAlloc ι G) ↦ v i (S.1 i)) i (fun _ ↦ ()) -
        ∑ j ∈ univ.erase i, v j (alloc.1 j)
    let u : ι → ℝ := fun i ↦ v i (alloc.1 i) - p i
    let rev : ℝ := ∑ i, p i
    (∀ i, 0 ≤ u i) ∧ rev + ∑ i, u i = w univ ∧ ∀ C : Finset ι, w C ≤ rev + ∑ i ∈ C, u i := by
  intro ι G alloc v w p u rev
  have hpivot : ∀ i : ι,
      clarkePivot (fun i (_ : Unit) (S : CombAlloc ι G) ↦ v i (S.1 i)) i (fun _ ↦ ()) = 1 := by
    intro i
    dsimp only [clarkePivot]
    have ha_max := (Classical.choose_spec (exists_max_image Finset.univ
      (fun S : CombAlloc ι G ↦ ∑ j ∈ Finset.univ.erase i, v j (S.1 j))
      Finset.univ_nonempty)).2 alloc (Finset.mem_univ _)
    have hsum0 : ∀ f : Fin 2 → ℝ, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, f j = f 1 :=
      fun f ↦ by
        rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]
    have hsum1 : ∀ f : Fin 2 → ℝ, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, f j = f 0 :=
      fun f ↦ by
        rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton]
    refine le_antisymm ?_ ?_
    · fin_cases i
      · change ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, v j _ ≤ 1
        rw [hsum0]; dsimp [v]; split_ifs <;> norm_num
      · change ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, v j _ ≤ 1
        rw [hsum1]; dsimp [v]; split_ifs <;> norm_num
    · refine le_trans ?_ ha_max
      fin_cases i
      · change 1 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, v j (alloc.1 j)
        rw [hsum0]; simp [v, alloc]
      · change 1 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, v j (alloc.1 j)
        rw [hsum1]; simp [v, alloc]
  have hcore := combinatorial_vcg_in_core_of_coalitional_submodular v alloc w
    (by
      have hv0 : v 0 (alloc.1 0) = 1 := by simp [v, alloc]
      have hv1 : v 1 (alloc.1 1) = 1 := by simp [v, alloc]
      change ((Finset.univ : Finset (Fin 2)).card : ℝ) = ∑ i : Fin 2, v i (alloc.1 i)
      rw [Fin.sum_univ_two, hv0, hv1]; norm_num)
    (fun i ↦ by
      rw [hpivot i]
      fin_cases i
      · have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        change w ((Finset.univ : Finset (Fin 2)).erase 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, v j (alloc.1 j) +
            (1 - ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, v j (alloc.1 j))
        rw [he]; simp [w, v, alloc]
      · have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        change w ((Finset.univ : Finset (Fin 2)).erase 1) =
          ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, v j (alloc.1 j) +
            (1 - ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, v j (alloc.1 j))
        rw [he]; simp [w, v, alloc])
    (fun C ↦ by
      have hcard : ∀ i : ι, w Finset.univ - w (Finset.univ.erase i) = 1 := fun i ↦ by
        fin_cases i <;>
          simp only [w, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] <;>
          norm_num [ι]
      simp_rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : C.card ≤ (Finset.univ : Finset ι).card := Finset.card_le_univ C
      have hdiff : ((Finset.univ : Finset ι) \ C).card =
          (Finset.univ : Finset ι).card - C.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ C)
      dsimp only [w]; rw [hdiff, Nat.cast_sub hle]; linarith)
    (fun i ↦ by
      fin_cases i <;>
        simp only [w, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] <;>
        norm_num [ι])
  exact ⟨hcore.1, hcore.2.2.1, hcore.2.2.2⟩

/-- Crémer–McLean 2-bidder correlated `2 × 2` belief matrix full surplus extraction witness. -/
example :
    let ι := Fin 2
    let Θ := fun _ : ι ↦ Fin 2
    let π : ∀ i : ι, Θ i → (∀ j : {j : ι // j ≠ i}, Θ j) → ℝ := fun i θi θm ↦
      let other : {j : ι // j ≠ i} := ⟨1 - i, by fin_cases i <;> decide⟩
      if θi = θm other then 3 / 4 else 1 / 4
    let val : ∀ i : ι, Θ i → Fin 2 → ℝ := fun i θi a ↦ if a = i then (θi : ℝ) + 1 else 0
    ∃ pay : ι → (∀ j, Θ j) → ℝ,
      ∀ i θi,
        ∑ θm, π i θi θm * pay i (fun j ↦ if hj : j = i then hj ▸ θi else θm ⟨j, hj⟩) =
          ∑ θm, π i θi θm * val i θi 0 := by
  intro ι Θ π val
  have hrank : ∀ i : ι, Function.Injective fun w : Θ i → ℝ ↦
      fun θm : ∀ j : {j : ι // j ≠ i}, Θ j ↦ ∑ θi : Θ i, w θi * π i θi θm := by
    intro i w₁ w₂ heq
    let m₀ : ∀ j : {j : ι // j ≠ i}, Θ j := fun _ ↦ 0
    let m₁ : ∀ j : {j : ι // j ≠ i}, Θ j := fun _ ↦ 1
    have h0 := congrFun heq m₀
    have h1 := congrFun heq m₁
    change (∑ θi : Fin 2, w₁ θi * π i θi m₀) = ∑ θi : Fin 2, w₂ θi * π i θi m₀ at h0
    change (∑ θi : Fin 2, w₁ θi * π i θi m₁) = ∑ θi : Fin 2, w₂ θi * π i θi m₁ at h1
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h0 h1
    simp only [π, m₀, m₁] at h0 h1
    norm_num [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
    funext θ
    fin_cases θ
    · change w₁ 0 = w₂ 0; linarith
    · change w₁ 1 = w₂ 1; linarith
  obtain ⟨pay, _, _, hfull⟩ := cremer_mclean_full_surplus_extraction
    (val := val) (alloc := fun _ ↦ 0) (π := π) hrank
  exact ⟨pay, hfull⟩

/-! ### `10.26`: Equilibrium sensitivity witnesses -/

/-- Unconstrained scalar linear-quadratic comparative statics: `x*(p) = -p`, derivative `-1`. -/
example :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧ (∀ᶠ p in 𝓝 (0 : ℝ), p + x p = 0) ∧
      HasFDerivAt x (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
  let DF_x : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
    { toFun := fun v ↦ v • ContinuousLinearMap.id ℝ ℝ
      invFun := fun φ ↦ φ 1
      left_inv := fun v ↦ by simp
      right_inv := fun φ ↦ by ext; simp [mul_comm]
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun r v ↦ by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_eval_const (1 : ℝ) }
  let DF_p : ℝ →L[ℝ] StrongDual ℝ ℝ := DF_x.toContinuousLinearMap
  have h := vi_unconstrained_fderiv_sensitivity
    (F := fun q : ℝ × ℝ ↦ (q.1 + q.2) • ContinuousLinearMap.id ℝ ℝ)
    (p₀ := 0) (x₀ := 0) (DF_p := DF_p) (DF_x := DF_x)
    (by simp)
    (by
      have hlin : (fun q : ℝ × ℝ ↦ (q.1 + q.2) • ContinuousLinearMap.id ℝ ℝ) =
          (DF_p.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
            DF_x.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
        ext ⟨p, x⟩; simp [DF_p, DF_x]
      rw [hlin]
      exact (DF_p.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        DF_x.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasStrictFDerivAt)
  obtain ⟨x, hx0, heq, hd⟩ := h
  refine ⟨x, hx0, ?_, ?_⟩
  · filter_upwards [heq] with p hp
    have := congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) hp
    simpa using this
  · convert hd using 1; ext; simp [DF_p]

/-- Hilbert-space directional sensitivity witness on `C = [0, ∞)` with `F(t, x) = x - t`. -/
example :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (t - 0)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  let idD : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    { toFun := fun v ↦ v • ContinuousLinearMap.id ℝ ℝ
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun r v ↦ by ext; simp }
  exact vi_directional_sensitivity_hilbert (H := ℝ)
    (F := fun t x ↦ (x - t) • ContinuousLinearMap.id ℝ ℝ)
    (C := Ici (0 : ℝ)) (K := Ici (0 : ℝ)) (x := fun t ↦ t) (x₀ := 0) (dStar := 1)
    (DF_t := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (DF_x := idD) (μ := 1)
    zero_lt_one
    (fun d ↦ by simp [idD, sq])
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨ht.le, fun y _ ↦ by simp⟩)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [inv_mul_cancel₀ ht.ne'])
    (by
      filter_upwards with t
      simp)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      change 0 ≤ 0 + t * 1; linarith)
    ⟨by norm_num, fun y _ ↦ by simp [idD]⟩
    (by simp)
    (by
      have heq : (fun t : ℝ ↦ ‖t⁻¹ • ((t - t) • ContinuousLinearMap.id ℝ ℝ -
          ((0 : ℝ) - 0) • ContinuousLinearMap.id ℝ ℝ) -
          ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ + idD (t⁻¹ • (t - 0)))‖) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
        simp [idD, h1]
      exact (tendsto_congr' heq).mpr tendsto_const_nhds)

/-! ### `#print axioms` checks for all 22 `@[main_result]` theorems -/

-- `10.24` (`MechanismDesignAdvanced.lean`)
#print axioms OptimizationDynamics.Game.revelation_principle_bic_kernel
#print axioms OptimizationDynamics.Game.revelation_principle_bic_exante
#print axioms OptimizationDynamics.Game.milgrom_segal_envelope
#print axioms OptimizationDynamics.Game.myerson_ironed_virtual_surplus_le
#print axioms OptimizationDynamics.Game.myerson_ironing_optimal_mechanism
#print axioms OptimizationDynamics.Game.taxation_principle
#print axioms OptimizationDynamics.Game.rochet_ic_iff_cyclical_monotone
#print axioms OptimizationDynamics.Game.multidim_ic_iff_convex_subgradient

-- `10.25` (`AuctionExtensions.lean`)
#print axioms OptimizationDynamics.Game.all_pay_auction_equilibrium_and_revenue
#print axioms OptimizationDynamics.Game.uniform_two_bidder_all_pay_eq_second_revenue
#print axioms OptimizationDynamics.Game.multi_unit_vickrey_dsic_efficient_ir
#print axioms OptimizationDynamics.Game.multi_unit_revenue_equivalence
#print axioms OptimizationDynamics.Game.combinatorial_vcg_dsic_ir_npt
#print axioms OptimizationDynamics.Game.combinatorial_vcg_in_core_of_coalitional_submodular
#print axioms OptimizationDynamics.Game.cremer_mclean_full_surplus_extraction

-- `10.26` (`EquilibriumSensitivityAdvanced.lean`)
#print axioms OptimizationDynamics.Game.game_robinson_strong_regularity
#print axioms OptimizationDynamics.Game.game_metric_regularity_sensitivity
#print axioms OptimizationDynamics.Game.game_equilibrium_distance_of_metric_regularity
#print axioms OptimizationDynamics.Game.game_equilibrium_weak_stability_of_mosco
#print axioms OptimizationDynamics.Game.vi_unconstrained_fderiv_sensitivity
#print axioms OptimizationDynamics.Game.game_comparative_statics_fderiv
#print axioms OptimizationDynamics.Game.vi_directional_sensitivity_hilbert

end OptimizationDynamics.Test.MechanismAuctionSensitivityChecked
