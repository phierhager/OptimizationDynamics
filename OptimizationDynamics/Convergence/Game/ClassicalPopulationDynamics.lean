/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.ClassicalPopulationDynamics
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.ProjectedFlow

/-!
# Convergence of Classical Population Game Dynamics (`11.13`–`11.16`)

This file proves equilibrium characterizations, Lyapunov descent, and convergence rates for:
* `11.13` Best-response dynamics in finite exact potential games (`[hofbauer2009]`).
* `11.14` Brown–von Neumann–Nash (BNN) excess-payoff dynamics in stable games (`[hofbauer2009]`).
* `11.15` Smith pairwise-comparison dynamics in stable games (`[smith1984]`).
* `11.16` Euclidean projection dynamics on the simplex (`[brezis1973]`, `[hofbauer2009]`).
-/

@[expose] public section

open Finset Set Filter MeasureTheory Topology Matrix

namespace OptimizationDynamics.Game

section SharedCalculusHelpers

private lemma antitoneOn_Ici_of_hasDerivWithinAt {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf' : ∀ t > 0, f' t ≤ 0) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
  · intro t ht
    exact (hf t ht).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hf t ht.le).mono interior_subset
  · intro t ht
    rw [interior_Ici] at ht
    exact hf' t ht

private lemma exists_neg_deriv_le_average {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T, -f' t ≤ (f 0 - f T) / T := by
  let C := (f 0 - f T) / T
  let k : ℝ → ℝ := fun t ↦ f t + C * t
  have hcont : ContinuousOn k (Icc 0 T) := by
    have hfcont : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
    exact (hfcont.mono Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id)
  have heq : k 0 = k T := by
    simp only [k, C, mul_zero, add_zero]
    rw [div_mul_cancel₀ _ hT.ne']
    ring
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt k (f' t + C) t := by
    intro t ht
    have h1 : HasDerivAt f (f' t) t := (hf t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
    have h2 : HasDerivAt (fun s : ℝ ↦ C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    exact h1.add h2
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero hT hcont heq hd
  exact ⟨t, Ioo_subset_Icc_self ht, le_of_eq (by linarith)⟩

private lemma hasDerivWithinAt_half_posPart_sq {g : ℝ → ℝ} {g' : ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ (max (g u) 0) ^ 2 / 2) (max (g t) 0 * g') s t := by
  rcases lt_trichotomy (g t) 0 with hlt | heq | hgt
  · have hev : ∀ᶠ u in 𝓝[s] t, (max (g u) 0) ^ 2 / 2 = 0 := by
      have hlt_ev : ∀ᶠ u in 𝓝[s] t, g u < 0 := hg.continuousWithinAt.eventually (gt_mem_nhds hlt)
      filter_upwards [hlt_ev] with u hu
      simp [max_eq_right hu.le]
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 s t := hasDerivWithinAt_const t s 0
    have hcongr := h0.congr_of_eventuallyEq hev (by simp [max_eq_right hlt.le])
    simpa [max_eq_right hlt.le] using hcongr
  · rw [hasDerivWithinAt_iff_tendsto]
    simp only [heq, max_self, zero_mul, sub_zero, smul_eq_mul, mul_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim := hasDerivWithinAt_iff_tendsto.mp hg
    rw [heq] at hlim
    simp only [sub_zero] at hlim
    have hbound : ∃ δ₁ > 0, ∀ u ∈ s, dist u t < δ₁ → ‖g u‖ ≤ (|g'| + 1) * ‖u - t‖ := by
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ₁, hδ₁, hu⟩ := hlim 1 zero_lt_one
      refine ⟨δ₁, hδ₁, fun u hus hud ↦ ?_⟩
      by_cases hut : u = t
      · simp [hut, heq]
      · have hdist := hu hus hud
        have hpos : 0 < |u - t| := abs_pos.mpr (sub_ne_zero.mpr hut)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
          Real.norm_eq_abs, Real.norm_eq_abs, ← div_eq_inv_mul, div_lt_one hpos,
          smul_eq_mul] at hdist
        have htri : |g u| ≤ |(u - t) * g'| + |u - t| := by
          calc |g u| ≤ |(u - t) * g'| + |g u - (u - t) * g'| := by
                have := abs_add_le ((u - t) * g') (g u - (u - t) * g')
                simpa [add_sub_cancel] using this
            _ ≤ |(u - t) * g'| + |u - t| := add_le_add le_rfl hdist.le
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hab : |(u - t) * g'| = |g'| * |u - t| := by rw [abs_mul, mul_comm]
        linarith
    obtain ⟨δ₁, hδ₁, hgu⟩ := hbound
    let M := |g'| + 1
    have hMpos : 0 < M := by positivity
    refine ⟨min δ₁ (ε / (M ^ 2 / 2 + 1)), lt_min hδ₁ (by positivity), fun u hus hud ↦ ?_⟩
    have hu1 : dist u t < δ₁ := lt_of_lt_of_le hud (min_le_left _ _)
    have hu2 : dist u t < ε / (M ^ 2 / 2 + 1) := lt_of_lt_of_le hud (min_le_right _ _)
    have hgn : |g u| ≤ M * |u - t| := by simpa [Real.norm_eq_abs] using hgu u hus hu1
    have hpos_le : (max (g u) 0) ^ 2 ≤ (g u) ^ 2 := by
      rcases le_total (g u) 0 with h | h <;> simp [h, sq_nonneg]
    have hsq_le : (max (g u) 0) ^ 2 / 2 ≤ M ^ 2 * |u - t| ^ 2 / 2 := by
      have hsq : (g u) ^ 2 ≤ (M * |u - t|) ^ 2 := by
        rw [← sq_abs (g u)]
        exact pow_le_pow_left₀ (abs_nonneg _) hgn 2
      linarith [show (M * |u - t|) ^ 2 = M ^ 2 * |u - t| ^ 2 by ring]
    rw [Real.dist_eq, sub_zero]
    simp only [zero_pow two_ne_zero, zero_div, sub_zero, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_abs, abs_of_nonneg (by positivity : 0 ≤ max (g u) 0 ^ 2 / 2)]
    by_cases hut : u = t
    · simp [hut, heq, hε]
    · have hne : |u - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hut)
      have hpos : 0 < |u - t| := abs_pos.mpr (sub_ne_zero.mpr hut)
      calc |u - t|⁻¹ * (max (g u) 0 ^ 2 / 2)
          ≤ |u - t|⁻¹ * (M ^ 2 * |u - t| ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hpos.le)
        _ = (M ^ 2 / 2) * |u - t| := by field_simp
        _ ≤ (M ^ 2 / 2 + 1) * dist u t := by
            rw [Real.dist_eq]
            nlinarith
        _ < (M ^ 2 / 2 + 1) * (ε / (M ^ 2 / 2 + 1)) :=
            mul_lt_mul_of_pos_left hu2 (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  · have hev : ∀ᶠ u in 𝓝[s] t, (max (g u) 0) ^ 2 / 2 = g u ^ 2 / 2 := by
      have hgt_ev : ∀ᶠ u in 𝓝[s] t, 0 < g u := hg.continuousWithinAt.eventually (lt_mem_nhds hgt)
      filter_upwards [hgt_ev] with u hu
      simp [max_eq_left hu.le]
    have hsq : HasDerivWithinAt (fun u ↦ g u ^ 2 / 2) (g t * g') s t := by
      have := (hg.pow 2).div_const 2
      simpa [mul_comm, mul_div_assoc] using this.congr_deriv (by ring)
    have hcongr := hsq.congr_of_eventuallyEq hev (by simp [max_eq_left hgt.le])
    simpa [max_eq_left hgt.le] using hcongr

end SharedCalculusHelpers

section PotentialBestResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
private lemma hasDerivWithinAt_prod_profile {x : ℝ → ∀ i, A i → ℝ}
    {x' : ∀ i, A i → ℝ} {t : ℝ}
    (hx : ∀ i c, HasDerivWithinAt (fun s ↦ x s i c) (x' i c) (Ici 0) t) (a : ∀ j, A j) :
    HasDerivWithinAt (fun s ↦ ∏ j, x s j (a j))
      (∑ i, x' i (a i) * ∏ j ∈ univ.erase i, x t j (a j)) (Ici 0) t := by
  classical
  have hprod := HasDerivWithinAt.finsetProd (u := (univ : Finset ι))
    (f := fun j s ↦ x s j (a j)) (f' := fun j ↦ x' j (a j)) fun j _ ↦ hx j (a j)
  have hrew : (fun s ↦ ∏ j, x s j (a j)) = ∏ j, fun s ↦ x s j (a j) := by
    ext s; simp
  rw [hrew]
  exact hprod.congr_deriv (by apply sum_congr rfl; intro i _; rw [smul_eq_mul, mul_comm])

omit [∀ i, Nonempty (A i)] in
private lemma sum_erase_prod_deviate_eq_lossVector {ℓ : ι → (∀ j, A j) → ℝ}
    {x : ∀ i, A i → ℝ} (i : ι) (y : A i → ℝ) :
    ∑ a : ∀ j, A j, (y (a i) - x i (a i)) * (∏ j ∈ univ.erase i, x j (a j)) * ℓ i a =
      expectedLoss ℓ i (deviate x i y) - expectedLoss ℓ i x := by
  classical
  have hexp (z : A i → ℝ) :
      ∑ a : ∀ j, A j, z (a i) * (∏ j ∈ univ.erase i, x j (a j)) * ℓ i a =
        expectedLoss ℓ i (deviate x i z) := by
    rw [expectedLoss]
    apply sum_congr rfl
    intro a _
    have hprod : ∏ j, deviate x i z j (a j) = z (a i) * ∏ j ∈ univ.erase i, x j (a j) := by
      rw [← mul_prod_erase univ (fun j ↦ deviate x i z j (a j)) (mem_univ i), deviate_same]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [mem_erase] at hj
      rw [deviate_of_ne _ hj.1]
    rw [hprod]
  have hself : deviate x i (x i) = x := by
    ext j b
    by_cases hji : j = i
    · subst hji; simp [deviate]
    · simp [deviate, hji]
  have h1 := hexp y
  have h2 := hexp (x i)
  rw [hself] at h2
  have hsplit : ∑ a : ∀ j, A j,
      (y (a i) - x i (a i)) * (∏ j ∈ univ.erase i, x j (a j)) * ℓ i a =
      (∑ a, y (a i) * (∏ j ∈ univ.erase i, x j (a j)) * ℓ i a) -
      (∑ a, x i (a i) * (∏ j ∈ univ.erase i, x j (a j)) * ℓ i a) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    ring
  rw [hsplit, h1, h2]

private lemma sum_erase_prod_const_eq_zero {x : ∀ i, A i → ℝ}
    (i : ι) {y : A i → ℝ} (hy_sum : ∑ c, y c = 1) (hx_sum : ∑ c, x i c = 1)
    (g : (∀ j, A j) → ℝ) (hg : ∀ a c, g (deviate a i c) = g a) :
    ∑ a : ∀ j, A j, (y (a i) - x i (a i)) * (∏ j ∈ univ.erase i, x j (a j)) * g a = 0 := by
  let c₀ : A i := Classical.arbitrary (A i)
  rw [← Equiv.sum_comp (Equiv.piSplitAt i A).symm]
  rw [Fintype.sum_prod_type]
  have hfactor (c : A i) (r : ∀ j : {j // j ≠ i}, A j) :
      let a := (Equiv.piSplitAt i A).symm (c, r)
      (y (a i) - x i (a i)) * (∏ j ∈ univ.erase i, x j (a j)) * g a =
        (y c - x i c) *
          ((∏ j : {j // j ≠ i}, x j.1 (r j)) * g ((Equiv.piSplitAt i A).symm (c₀, r))) := by
    intro a
    have hai : a i = c := piSplitAt_symm_apply_self i c r
    have hga : g a = g ((Equiv.piSplitAt i A).symm (c₀, r)) := by
      have hdev : deviate a i c₀ = (Equiv.piSplitAt i A).symm (c₀, r) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [deviate]
        · simp [deviate, hji, a]
      rw [← hdev, hg]
    have hprod : (∏ j ∈ univ.erase i, x j (a j)) = ∏ j : {j // j ≠ i}, x j.1 (r j) := by
      symm
      refine Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ mem_erase.mpr ⟨j.2, mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (mem_erase.mp hj).1⟩, mem_univ _, rfl⟩)
        (fun j _ ↦ ?_)
      simp [a, j.2]
    rw [hai, hga, hprod]
    ring
  simp_rw [hfactor]
  simp only [← sum_mul, ← mul_sum]
  have hzero : ∑ c : A i, (y c - x i c) = 0 := by
    rw [sum_sub_distrib, hy_sum, hx_sum, sub_self]
  rw [hzero, zero_mul]

private lemma hasDerivWithinAt_multilinearPotential {ℓ : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    {x b : ℝ → ∀ i, A i → ℝ} (hflow : IsPotentialBestResponseFlow ℓ x b)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ multilinearPotential Φ (x s))
      (-nashGapProfile ℓ (x t) (b t)) (Ici 0) t := by
  have hterm (a : ∀ j, A j) :
      HasDerivWithinAt (fun s ↦ (∏ j, x s j (a j)) * Φ a)
        ((∑ i, (b t i (a i) - x t i (a i)) * ∏ j ∈ univ.erase i, x t j (a j)) * Φ a)
        (Ici 0) t :=
    (hasDerivWithinAt_prod_profile (hflow.hasDeriv t ht) a).mul_const (Φ a)
  have hsum := HasDerivWithinAt.fun_sum (u := (univ : Finset (∀ j, A j))) fun a _ ↦ hterm a
  refine hsum.congr_deriv ?_
  have heq : ∑ a : ∀ j, A j,
      (∑ i, (b t i (a i) - x t i (a i)) * ∏ j ∈ univ.erase i, x t j (a j)) * Φ a =
      ∑ i, ∑ a : ∀ j, A j,
        (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * Φ a := by
    simp only [sum_mul]
    rw [sum_comm]
  rw [heq]
  have hper (i : ι) :
      ∑ a : ∀ j, A j, (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * Φ a =
        expectedLoss ℓ i (deviate (x t) i (b t i)) - expectedLoss ℓ i (x t) := by
    let c₀ : A i := Classical.arbitrary (A i)
    let constPart : (∀ j, A j) → ℝ := fun a ↦ Φ (deviate a i c₀) - ℓ i (deviate a i c₀)
    have hsplit : ∀ a : ∀ j, A j,
        (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * Φ a =
        (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * ℓ i a +
        (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * constPart a := by
      intro a
      have hp := isPotential_sub_loss_const hΦ i c₀ a
      dsimp only [constPart]
      rw [hp]
      ring
    simp_rw [hsplit, sum_add_distrib]
    have h1 := sum_erase_prod_deviate_eq_lossVector (ℓ := ℓ) (x := x t) i (b t i)
    have h2 : ∑ a : ∀ j, A j,
        (b t i (a i) - x t i (a i)) * (∏ j ∈ univ.erase i, x t j (a j)) * constPart a = 0 := by
      apply sum_erase_prod_const_eq_zero i (hflow.br_mem_simplex t ht i).2
        (hflow.mem_simplex t ht i).2 constPart
      intro a c
      have hdev : deviate (deviate a i c) i c₀ = deviate a i c₀ := by
        ext j; by_cases hji : j = i <;> simp [deviate, hji]
      simp [constPart, hdev]
    rw [h1, h2, add_zero]
  simp only [hper, nashGapProfile, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- **Lyapunov descent of continuous best-response dynamics in finite potential games (`11.13`).**
Along any solution of `x'(t) = b(t) - x(t)` with `b(t) i` minimizing `expectedLoss ℓ i` on the
simplex, the multilinear potential `multilinearPotential Φ (x t)` is nonincreasing on `[0, ∞)`.

This differs from [hofbauer2009] by establishing monotone dissipation of the exact multilinear
potential along multi-player best-response trajectories. -/
@[main_result, cite hofbauer2009 "Section 5 (Best-response Lyapunov in potential games)"
    (relation := adapted),
  convergence (problem := potential) (algorithm := bestResponse) (mode := flowTracking)]
theorem bestResponse_potential_lyapunov_nonincreasing {ℓ : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    {x b : ℝ → ∀ i, A i → ℝ} (hflow : IsPotentialBestResponseFlow ℓ x b) :
    AntitoneOn (fun t ↦ multilinearPotential Φ (x t)) (Ici 0) := by
  refine antitoneOn_Ici_of_hasDerivWithinAt
    (fun t ht ↦ hasDerivWithinAt_multilinearPotential hΦ hflow ht) fun t ht ↦ ?_
  have hnonneg : 0 ≤ nashGapProfile ℓ (x t) (b t) := by
    apply sum_nonneg
    intro i _
    have hmin := hflow.is_br t ht.le i (x t i) (hflow.mem_simplex t ht.le i)
    have hself : deviate (x t) i (x t i) = x t := by
      ext j c; by_cases h : j = i <;> simp [deviate, h]
    rw [hself] at hmin
    linarith
  linarith

/-- **Ergodic `O(1/T)` Nash-gap rate for best-response dynamics in potential games (`11.13`).**
On any horizon `0 < T`, there exists `t ∈ [0, T]` whose total best-response Nash gap is at most
`(Φ(x 0) - Φ(x T)) / T`.

This differs from [hofbauer2009] by extracting an explicit `O(1/T)` time-minimum Nash-gap
estimate from Rolle's theorem on the dissipated multilinear potential. -/
@[main_result, cite hofbauer2009 "Section 5 (Best-response dynamics convergence rate)"
    (relation := adapted),
  convergence (problem := potential) (algorithm := bestResponse) (mode := ergodic)]
theorem bestResponse_potential_nash_gap_rate {ℓ : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    {x b : ℝ → ∀ i, A i → ℝ} (hflow : IsPotentialBestResponseFlow ℓ x b)
    {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      nashGapProfile ℓ (x t) (b t) ≤
        (multilinearPotential Φ (x 0) - multilinearPotential Φ (x T)) / T := by
  simpa using exists_neg_deriv_le_average
    (fun t ht ↦ hasDerivWithinAt_multilinearPotential hΦ hflow ht) hT

end PotentialBestResponse

section BNNDynamics

variable {ι : Type*} [Fintype ι]

/-- **Brown–von Neumann–Nash rest-point characterization (`11.14`).** On the probability simplex,
`bnnField v p = 0` holds if and only if `p` is a population Nash equilibrium of `v`
([hofbauer2009], Section 4). -/
@[main_result, cite hofbauer2009 "Section 4 (BNN rest-point equivalence)"
    (relation := specializes),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem bnn_rest_iff_is_population_nash (v : (ι → ℝ) → ι → ℝ) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    bnnField v p = 0 ↔ IsPopulationNash v p := by
  constructor
  · intro h0
    refine ⟨hp, fun q hq ↦ ?_⟩
    set avg := ∑ j, p j * v p j
    set tot := ∑ j, bnnExcess v p j
    have heq_excess : ∀ i, bnnExcess v p i = p i * tot := fun i ↦ by
      have hi := congr_fun h0 i
      change bnnExcess v p i - p i * tot = 0 at hi
      linarith
    have hsum_zero : ∑ i, (v p i - avg) * bnnExcess v p i = 0 := by
      calc ∑ i, (v p i - avg) * bnnExcess v p i
          = ∑ i, (v p i - avg) * (p i * tot) := sum_congr rfl fun i _ ↦ by rw [heq_excess i]
        _ = tot * (∑ i, p i * v p i - avg * ∑ i, p i) := by
            simp only [mul_sub, mul_sum, ← sum_sub_distrib]
            apply sum_congr rfl
            intro i _
            ring
        _ = 0 := by simp [avg, hp.2]
    have hsq_zero : ∑ i, bnnExcess v p i ^ 2 = 0 := by
      have heq_sq : ∀ i, bnnExcess v p i ^ 2 = (v p i - avg) * bnnExcess v p i := fun i ↦ by
        dsimp only [bnnExcess, avg]
        rcases le_or_gt (v p i - ∑ j, p j * v p j) 0 with hle | hgt
        · simp [max_eq_right hle]
        · simp [max_eq_left hgt.le, sq]
      simp_rw [heq_sq]
      exact hsum_zero
    have he_zero : ∀ i, bnnExcess v p i = 0 := fun i ↦ by
      have hnonneg : ∀ j ∈ (univ : Finset ι), 0 ≤ bnnExcess v p j ^ 2 := fun j _ ↦ sq_nonneg _
      have hi := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsq_zero i (mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hle_avg : ∀ i, v p i ≤ avg := fun i ↦ by
      have hi := he_zero i
      dsimp only [bnnExcess] at hi
      linarith [le_max_left (v p i - avg) 0]
    calc ∑ i, q i * v p i
        ≤ ∑ i, q i * avg := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle_avg i) (hq.1 i)
      _ = avg := by rw [← sum_mul, hq.2, one_mul]
  · intro hnash
    classical
    ext i
    have hi_le : v p i ≤ ∑ j, p j * v p j := by
      have := hnash.2 (single_mem_simplex i)
      simpa [Pi.single_apply] using this
    have hall_zero : ∀ j, bnnExcess v p j = 0 := fun j ↦ by
      have hj_le : v p j ≤ ∑ k, p k * v p k := by
        have := hnash.2 (single_mem_simplex j)
        simpa [Pi.single_apply] using this
      exact max_eq_right (sub_nonpos.mpr hj_le)
    simp [bnnField, hall_zero]

private lemma hasDerivWithinAt_bnnLyapunov {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (bnnField v) vDeriv x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bnnLyapunov v (x s))
      ((∑ i, bnnField v (x t) i * vDeriv t i) -
        (∑ i, bnnExcess v (x t) i) * (∑ j, bnnExcess v (x t) j ^ 2)) (Ici 0) t := by
  let avg : ℝ → ℝ := fun s ↦ ∑ j, x s j * v (x s) j
  let avg' : ℝ := ∑ j, bnnField v (x t) j * v (x t) j + ∑ j, x t j * vDeriv t j
  have havg : HasDerivWithinAt avg avg' (Ici 0) t := by
    have hprod : ∀ j, HasDerivWithinAt (fun s ↦ x s j * v (x s) j)
        (bnnField v (x t) j * v (x t) j + x t j * vDeriv t j) (Ici 0) t := fun j ↦
      (hst.hasDeriv t ht j).mul (hst.v_hasDeriv t ht j)
    simpa [avg, avg', sum_add_distrib] using
      HasDerivWithinAt.fun_sum (u := (univ : Finset ι)) fun j _ ↦ hprod j
  have hterm (i : ι) :
      HasDerivWithinAt (fun s ↦ bnnExcess v (x s) i ^ 2 / 2)
        (bnnExcess v (x t) i * (vDeriv t i - avg')) (Ici 0) t :=
    hasDerivWithinAt_half_posPart_sq ((hst.v_hasDeriv t ht i).sub havg)
  have hsum := HasDerivWithinAt.fun_sum (u := (univ : Finset ι)) fun i _ ↦ hterm i
  have hrewrite : (fun s ↦ ∑ i, bnnExcess v (x s) i ^ 2 / 2) = fun s ↦ bnnLyapunov v (x s) := by
    ext s; simp only [bnnLyapunov, ← sum_div, one_div, inv_mul_eq_div]
  rw [hrewrite] at hsum
  refine hsum.congr_deriv ?_
  set e := fun i ↦ bnnExcess v (x t) i
  set tot := ∑ i, e i
  have h1 : ∑ i, e i * (vDeriv t i - avg') =
      (∑ i, e i * vDeriv t i) - tot * avg' := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, tot]
  have h2 : ∑ j, bnnField v (x t) j * v (x t) j = ∑ j, e j ^ 2 := by
    have hx_sum : (∑ j, x t j) = 1 := (hst.mem_simplex t ht).2
    calc ∑ j, bnnField v (x t) j * v (x t) j
        = ∑ j, (e j - x t j * tot) * v (x t) j := rfl
      _ = ∑ j, e j * v (x t) j - tot * avg t := by
          simp only [sub_mul, sum_sub_distrib]
          congr 1
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
      _ = ∑ j, e j * (v (x t) j - avg t) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, tot]
      _ = ∑ j, e j ^ 2 := by
          apply sum_congr rfl
          intro j _
          dsimp only [e, bnnExcess, avg]
          rcases le_or_gt (v (x t) j - ∑ k, x t k * v (x t) k) 0 with hle | hgt
          · simp [max_eq_right hle]
          · simp [max_eq_left hgt.le, sq]
  have h3 : (∑ i, e i * vDeriv t i) - tot * ∑ j, x t j * vDeriv t j =
      ∑ i, bnnField v (x t) i * vDeriv t i := by
    simp only [bnnField, sub_mul, sum_sub_distrib]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [h1]
  dsimp only [avg']
  rw [h2]
  linarith [h3]

/-- **Lyapunov descent of BNN dynamics in stable population games (`11.14`).** Along any
BNN trajectory with a differentiably stable payoff field `v`, `bnnLyapunov v (x t)` is
nonincreasing on `[0, ∞)`.

This differs from [hofbauer2009] by formulating the derivative stability criterion along the
tangent velocity directly via `IsPopulationODEDerivStable`. -/
@[main_result, cite hofbauer2009 "Section 4 (BNN Lyapunov descent in stable games)"
    (relation := adapted),
  convergence (problem := monotone) (algorithm := betterResponse) (mode := flowTracking)]
theorem bnn_lyapunov_nonincreasing {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (bnnField v) vDeriv x) :
    AntitoneOn (fun t ↦ bnnLyapunov v (x t)) (Ici 0) := by
  refine antitoneOn_Ici_of_hasDerivWithinAt
    (fun t ht ↦ hasDerivWithinAt_bnnLyapunov hst ht) fun t ht ↦ ?_
  have h1 : ∑ i, bnnField v (x t) i * vDeriv t i ≤ 0 := hst.stable t ht.le
  have h2 : 0 ≤ (∑ i, bnnExcess v (x t) i) * (∑ j, bnnExcess v (x t) j ^ 2) :=
    mul_nonneg (sum_nonneg fun i _ ↦ le_max_right _ _) (sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- **Excess-payoff convergence rate for BNN dynamics (`11.14`).** On any horizon `0 < T`,
there exists `t ∈ [0, T]` where the BNN dissipation `(∑ e_i)(∑ e_i^2)` is at most
`bnnLyapunov v (x 0) / T` (yielding `O(T^{-1/3})` excess payoff).

This differs from [hofbauer2009] by deriving an explicit `O(T^{-1/3})` excess-payoff rate from
Rolle's theorem on the BNN Lyapunov function. -/
@[main_result, cite hofbauer2009 "Section 4 (BNN excess-payoff rate)" (relation := adapted),
  convergence (problem := monotone) (algorithm := betterResponse) (mode := ergodic)]
theorem bnn_excess_payoff_rate {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (bnnField v) vDeriv x) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      (∑ i, bnnExcess v (x t) i) * (∑ j, bnnExcess v (x t) j ^ 2) ≤
        bnnLyapunov v (x 0) / T := by
  obtain ⟨t, ht, hle⟩ := exists_neg_deriv_le_average
    (fun s hs ↦ hasDerivWithinAt_bnnLyapunov hst hs) hT
  have h1 : ∑ i, bnnField v (x t) i * vDeriv t i ≤ 0 := hst.stable t ht.1
  have hnonneg : 0 ≤ bnnLyapunov v (x T) := by
    unfold bnnLyapunov
    positivity
  have hdiv : (bnnLyapunov v (x 0) - bnnLyapunov v (x T)) / T ≤ bnnLyapunov v (x 0) / T :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  exact ⟨t, ht, by linarith⟩

end BNNDynamics

section SmithDynamics

variable {ι : Type*} [Fintype ι]

/-- **Smith dynamics rest-point characterization (`11.15`).** On the probability simplex,
`smithField v p = 0` holds if and only if `p` is a population Nash equilibrium of `v`
([smith1984], Proposition 1). -/
@[main_result, cite smith1984 "Proposition 1 (Smith equilibrium equivalence)"
    (relation := specializes),
  convergence (problem := general) (algorithm := betterResponse) (mode := lastIterate)]
theorem smith_rest_iff_is_population_nash (v : (ι → ℝ) → ι → ℝ) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    smithField v p = 0 ↔ IsPopulationNash v p := by
  constructor
  · intro h0
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hsum_zero : ∑ i, v p i * smithField v p i = 0 := by
      have hi : ∀ i, v p i * smithField v p i = 0 := fun i ↦ by
        rw [congr_fun h0 i, Pi.zero_apply, mul_zero]
      exact sum_eq_zero fun i _ ↦ hi i
    have hid : ∑ i, v p i * smithField v p i =
        ∑ i, ∑ j, p j * max (v p i - v p j) 0 ^ 2 := by
      simp only [smithField, mul_sub, sum_sub_distrib, mul_sum]
      have hswap : ∑ x, ∑ x_1, v p x * (p x * max (v p x_1 - v p x) 0) =
          ∑ x, ∑ x_1, p x_1 * max (v p x - v p x_1) 0 * v p x_1 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      rw [hswap, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rcases le_or_gt (v p i - v p j) 0 with hle | hgt
      · simp [max_eq_right hle]
      · simp [max_eq_left hgt.le]
        ring
    rw [hid] at hsum_zero
    have hall : ∀ i j, p j * max (v p i - v p j) 0 ^ 2 = 0 := fun i j ↦ by
      have hnn : ∀ a ∈ (univ : Finset ι), 0 ≤ ∑ b, p b * max (v p a - v p b) 0 ^ 2 := fun a _ ↦
        sum_nonneg fun b _ ↦ mul_nonneg (hp.1 b) (sq_nonneg _)
      have hi := (sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero i (mem_univ i)
      have hnn2 : ∀ b ∈ (univ : Finset ι), 0 ≤ p b * max (v p i - v p b) 0 ^ 2 := fun b _ ↦
        mul_nonneg (hp.1 b) (sq_nonneg _)
      exact (sum_eq_zero_iff_of_nonneg hnn2).mp hi j (mem_univ j)
    have havg : ∀ i, (∑ j, q j * v p i) ≤ ∑ j, p j * v p j := fun i ↦ by
      have hle_j : ∀ j, p j * v p i ≤ p j * v p j := fun j ↦ by
        rcases eq_or_lt_of_le (hp.1 j) with hj0 | hjpos
        · simp [← hj0]
        · have hij := hall i j
          have hsq : max (v p i - v p j) 0 ^ 2 = 0 := (mul_eq_zero.mp hij).resolve_left hjpos.ne'
          have hle : v p i ≤ v p j := by
            have := sq_eq_zero_iff.mp hsq
            linarith [le_max_left (v p i - v p j) 0]
          exact mul_le_mul_of_nonneg_left hle hjpos.le
      calc ∑ j, q j * v p i = v p i * ∑ j, q j := by simp [mul_comm, mul_sum]
        _ = v p i := by rw [hq.2, mul_one]
        _ = ∑ j, p j * v p i := by rw [← sum_mul, hp.2, one_mul]
        _ ≤ ∑ j, p j * v p j := sum_le_sum fun j _ ↦ hle_j j
    calc ∑ i, q i * v p i
        ≤ ∑ i, q i * (∑ j, p j * v p j) := by
          apply sum_le_sum
          intro i _
          have := havg i
          have havg_le : v p i ≤ ∑ j, p j * v p j := by
            calc v p i = (∑ j, q j) * v p i := by rw [hq.2, one_mul]
              _ = ∑ j, q j * v p i := sum_mul _ _ _
              _ ≤ ∑ j, p j * v p j := this
          exact mul_le_mul_of_nonneg_left havg_le (hq.1 i)
      _ = ∑ j, p j * v p j := by rw [← sum_mul, hq.2, one_mul]
  · intro hnash
    classical
    ext i
    have hle_max : ∀ a b, p b * max (v p a - v p b) 0 = 0 := fun a b ↦ by
      rcases eq_or_lt_of_le (hp.1 b) with hb0 | hbpos
      · simp [← hb0]
      · have hv_avg : v p a ≤ ∑ k, p k * v p k := by
          have := hnash.2 (single_mem_simplex a)
          simpa [Pi.single_apply] using this
        have hsum_le : ∑ k, p k * v p k ≤ ∑ k, p k * (∑ m, p m * v p m) := by
          rw [← sum_mul, hp.2, one_mul]
        have hle_b : ∑ k, p k * v p k ≤ v p b := by
          by_contra hlt
          push Not at hlt
          have hlt2 : ∑ k, p k * v p k < ∑ k, p k * (∑ m, p m * v p m) := by
            apply sum_lt_sum
            · intro k _
              have hk := hnash.2 (single_mem_simplex k)
              have hkv : v p k ≤ ∑ m, p m * v p m := by simpa [Pi.single_apply] using hk
              exact mul_le_mul_of_nonneg_left hkv (hp.1 k)
            · exact ⟨b, mem_univ b, mul_lt_mul_of_pos_left hlt hbpos⟩
          rw [← sum_mul, hp.2, one_mul] at hlt2
          exact lt_irrefl _ hlt2
        have hle : v p a - v p b ≤ 0 := by linarith
        simp [max_eq_right hle]
    have hterm1 : ∑ j, p j * max (v p i - v p j) 0 = 0 :=
      sum_eq_zero fun j _ ↦ hle_max i j
    have hterm2 : p i * ∑ j, max (v p j - v p i) 0 = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun j _ ↦ hle_max j i
    simp [smithField, hterm1, hterm2]

private lemma smith_first_term_bound (v : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ i, ((∑ k, p k * max (v i - v k) 0) - p i * ∑ k, max (v k - v i) 0) *
        ((1 / 2 : ℝ) * ∑ j, max (v j - v i) 0 ^ 2) ≤
      -(1 / 2 : ℝ) * ∑ i, ∑ k, p k * max (v i - v k) 0 ^ 3 := by
  let g : ι → ℝ := fun i ↦ (1 / 2 : ℝ) * ∑ j, max (v j - v i) 0 ^ 2
  change ∑ i, ((∑ k, p k * max (v i - v k) 0) - p i * ∑ k, max (v k - v i) 0) * g i ≤ _
  have hid : ∑ i, ((∑ k, p k * max (v i - v k) 0) - p i * ∑ k, max (v k - v i) 0) * g i =
      ∑ i, ∑ k, p k * max (v i - v k) 0 * (g i - g k) := by
    simp only [sub_mul, sum_sub_distrib, sum_mul, mul_sum]
    have hswap : ∑ x, ∑ x_1, p x * max (v x_1 - v x) 0 * g x =
        ∑ x, ∑ x_1, p x_1 * max (v x - v x_1) 0 * g x_1 := by
      rw [sum_comm]
    rw [hswap, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have hrhs : -(1 / 2 : ℝ) * ∑ i, ∑ k, p k * max (v i - v k) 0 ^ 3 =
      ∑ i, ∑ k, p k * max (v i - v k) 0 * (-(1 / 2 : ℝ) * max (v i - v k) 0 ^ 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hid, hrhs]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro k _
  rcases le_or_gt (v i - v k) 0 with hle | hgt
  · simp [max_eq_right hle]
  · classical
    have hg_diff : g i - g k ≤ -(1 / 2 : ℝ) * max (v i - v k) 0 ^ 2 := by
      have hterm : ∀ j, max (v j - v i) 0 ^ 2 - max (v j - v k) 0 ^ 2 ≤
          if j = i then -(v i - v k) ^ 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, sub_self, max_self, zero_pow two_ne_zero, zero_sub,
            max_eq_left hgt.le, le_refl]
        · simp only [hji, ↓reduceIte, sub_nonpos]
          have hsub : v j - v i ≤ v j - v k := by linarith
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hsub) 2
      calc g i - g k = (1 / 2 : ℝ) * ∑ j, (max (v j - v i) 0 ^ 2 - max (v j - v k) 0 ^ 2) := by
            simp only [g, ← mul_sub, sum_sub_distrib]
        _ ≤ (1 / 2 : ℝ) * ∑ j, (if j = i then -(v i - v k) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hterm j) (by norm_num)
        _ = -(1 / 2 : ℝ) * (v i - v k) ^ 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            ring
        _ = -(1 / 2 : ℝ) * max (v i - v k) 0 ^ 2 := by rw [max_eq_left hgt.le]
    exact mul_le_mul_of_nonneg_left hg_diff (mul_nonneg (hp k) (le_max_right _ _))

private lemma hasDerivWithinAt_smithLyapunov {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (smithField v) vDeriv x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ smithLyapunov v (x s))
      ((∑ i, smithField v (x t) i * ((1 / 2 : ℝ) * ∑ j, max (v (x t) j - v (x t) i) 0 ^ 2)) +
        ∑ i, smithField v (x t) i * vDeriv t i) (Ici 0) t := by
  have hinner (i j : ι) :
      HasDerivWithinAt (fun s ↦ max (v (x s) j - v (x s) i) 0 ^ 2 / 2)
        (max (v (x t) j - v (x t) i) 0 * (vDeriv t j - vDeriv t i)) (Ici 0) t :=
    hasDerivWithinAt_half_posPart_sq ((hst.v_hasDeriv t ht j).sub (hst.v_hasDeriv t ht i))
  have hsum_j (i : ι) :
      HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∑ j, max (v (x s) j - v (x s) i) 0 ^ 2)
        (∑ j, max (v (x t) j - v (x t) i) 0 * (vDeriv t j - vDeriv t i)) (Ici 0) t := by
    have heq : (fun s ↦ (1 / 2 : ℝ) * ∑ j, max (v (x s) j - v (x s) i) 0 ^ 2) =
        fun s ↦ ∑ j, max (v (x s) j - v (x s) i) 0 ^ 2 / 2 := by
      ext s; simp only [← sum_div, one_div, inv_mul_eq_div]
    rw [heq]
    exact HasDerivWithinAt.fun_sum (u := (univ : Finset ι)) fun j _ ↦ hinner i j
  have hprod (i : ι) :
      HasDerivWithinAt (fun s ↦ x s i * ((1 / 2 : ℝ) * ∑ j, max (v (x s) j - v (x s) i) 0 ^ 2))
        (smithField v (x t) i * ((1 / 2 : ℝ) * ∑ j, max (v (x t) j - v (x t) i) 0 ^ 2) +
          x t i * ∑ j, max (v (x t) j - v (x t) i) 0 * (vDeriv t j - vDeriv t i)) (Ici 0) t :=
    (hst.hasDeriv t ht i).mul (hsum_j i)
  have htot := HasDerivWithinAt.fun_sum (u := (univ : Finset ι)) fun i _ ↦ hprod i
  have hrew : (fun s ↦ ∑ i, x s i * ((1 / 2 : ℝ) * ∑ j, max (v (x s) j - v (x s) i) 0 ^ 2)) =
      fun s ↦ smithLyapunov v (x s) := by
    ext s; simp [smithLyapunov, mul_sum, mul_left_comm]
  rw [hrew] at htot
  refine htot.congr_deriv ?_
  rw [sum_add_distrib]
  congr 1
  have h2 : ∑ i, x t i * ∑ j, max (v (x t) j - v (x t) i) 0 * (vDeriv t j - vDeriv t i) =
      ∑ i, smithField v (x t) i * vDeriv t i := by
    simp only [smithField, sub_mul, mul_sub, mul_sum, sum_mul, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  exact h2

/-- **Lyapunov descent of Smith pairwise-comparison dynamics (`11.15`).** Along any Smith
solution with a differentiably stable payoff field `v`, `smithLyapunov v (x t)` is nonincreasing
on `[0, ∞)`.

This differs from [smith1984] by establishing monotone dissipation of the quadratic pairwise
Lyapunov function for any payoff field satisfying tangent derivative stability. -/
@[main_result, cite smith1984 "Theorem 2 (Smith Lyapunov stability)" (relation := adapted),
  convergence (problem := monotone) (algorithm := betterResponse) (mode := flowTracking)]
theorem smith_lyapunov_nonincreasing {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (smithField v) vDeriv x) :
    AntitoneOn (fun t ↦ smithLyapunov v (x t)) (Ici 0) := by
  refine antitoneOn_Ici_of_hasDerivWithinAt
    (fun t ht ↦ hasDerivWithinAt_smithLyapunov hst ht) fun t ht ↦ ?_
  have h1 : (∑ i, smithField v (x t) i *
      ((1 / 2 : ℝ) * ∑ j, max (v (x t) j - v (x t) i) 0 ^ 2)) ≤
      -(1 / 2 : ℝ) * ∑ i, ∑ k, x t k * max (v (x t) i - v (x t) k) 0 ^ 3 :=
    smith_first_term_bound (v (x t)) (hst.mem_simplex t ht.le).1
  have h2 := hst.stable t ht.le
  have h3 : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ k, x t k * max (v (x t) i - v (x t) k) 0 ^ 3 := by
    refine mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg ((hst.mem_simplex t ht.le).1 k) (pow_nonneg (le_max_right _ _) 3)
  linarith

/-- **Pairwise-comparison dissipation rate for Smith dynamics (`11.15`).** On any horizon
`0 < T`, there exists `t ∈ [0, T]` with
`1/2 ∑_{i,k} x_k [v_i - v_k]_+^3 ≤ smithLyapunov v (x 0) / T`.

This differs from [smith1984] by providing an explicit `O(T^{-1/3})` pairwise-regret rate via
Rolle's theorem on the Smith Lyapunov function. -/
@[main_result, cite smith1984 "Theorem 2 (Smith pairwise-comparison rate)" (relation := adapted),
  convergence (problem := monotone) (algorithm := betterResponse) (mode := ergodic)]
theorem smith_pairwise_gap_rate {v : (ι → ℝ) → ι → ℝ} {vDeriv x : ℝ → ι → ℝ}
    (hst : IsPopulationODEDerivStable v (smithField v) vDeriv x) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * ∑ i, ∑ k, x t k * max (v (x t) i - v (x t) k) 0 ^ 3 ≤
        smithLyapunov v (x 0) / T := by
  obtain ⟨t, ht, hle⟩ := exists_neg_deriv_le_average
    (fun s hs ↦ hasDerivWithinAt_smithLyapunov hst hs) hT
  have h1 : (∑ i, smithField v (x t) i *
      ((1 / 2 : ℝ) * ∑ j, max (v (x t) j - v (x t) i) 0 ^ 2)) ≤
      -(1 / 2 : ℝ) * ∑ i, ∑ k, x t k * max (v (x t) i - v (x t) k) 0 ^ 3 :=
    smith_first_term_bound (v (x t)) (hst.mem_simplex t ht.1).1
  have h2 := hst.stable t ht.1
  have hnonneg : 0 ≤ smithLyapunov v (x T) := by
    refine mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg ((hst.mem_simplex T hT.le).1 i) (sum_nonneg fun j _ ↦ sq_nonneg _)
  have hdiv : (smithLyapunov v (x 0) - smithLyapunov v (x T)) / T ≤
      smithLyapunov v (x 0) / T :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  exact ⟨t, ht, by linarith⟩

end SmithDynamics

section ProjectionDynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Constructed projection dynamics solution on the simplex (`11.16`).** For any continuous
payoff field `v` whose negated Euclidean lifting `simplexNegField v` is globally monotone,
`exists_projected_dynamical_solution` constructs a global feasible `IsProjectedSolution` staying
in `euclideanSimplex ι` for all `t ≥ 0` ([brezis1973]). -/
@[main_result,
  cite brezis1973 "Maximal-monotone evolution on the simplex" (relation := specializes),
  convergence (problem := monotone) (algorithm := mirrorFlow) (mode := flowTracking)]
theorem projectionDynamics_exists_of_monotone (v : (ι → ℝ) → ι → ℝ)
    (hmono : (SetValuedOperator.ofFunction (simplexNegField v)).IsMonotone)
    (hv : Continuous v) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ∃ γ : ℝ → EuclideanSpace ℝ ι,
      γ 0 = toEuclidean p ∧
      IsProjectedSolution (euclideanSimplex ι) (simplexNegField v) γ ∧
      LipschitzOnWith ‖simplexNegField v (toEuclidean p)‖₊ γ (Ici 0) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hcont : Continuous (simplexNegField v) :=
    e.symm.continuous.comp ((hv.comp e.continuous).neg)
  exact exists_projected_dynamical_solution nonempty_euclideanSimplex
    isClosed_euclideanSimplex convex_euclideanSimplex hmono hcont ⟨p, hp, rfl⟩

/-- **Rest-point equivalence for simplex projection dynamics (`11.16`).** For a globally
monotone continuous payoff field `v` and `p ∈ simplex ι`, `toEuclidean p` is a fixed point of
the projected semigroup if and only if `p` is a population Nash equilibrium of `v`
([hofbauer2009], Section 3). -/
@[main_result, cite hofbauer2009 "Section 3 (Projection dynamics rest points)"
    (relation := specializes),
  convergence (problem := monotone) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem projectionDynamics_rest_iff_is_population_nash (v : (ι → ℝ) → ι → ℝ)
    (hmono : (SetValuedOperator.ofFunction (simplexNegField v)).IsMonotone)
    (hv : Continuous v) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    (∀ t ≥ 0,
      projectedEvolution nonempty_euclideanSimplex isClosed_euclideanSimplex
        convex_euclideanSimplex hmono
        (by
          let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
          exact e.symm.continuous.comp ((hv.comp e.continuous).neg))
        t (toEuclidean p) = toEuclidean p) ↔
      IsPopulationNash v p := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hcont : Continuous (simplexNegField v) :=
    e.symm.continuous.comp ((hv.comp e.continuous).neg)
  let Φ := projectedEvolution nonempty_euclideanSimplex isClosed_euclideanSimplex
    convex_euclideanSimplex hmono hcont
  have hvi_iff :
      (∀ y ∈ euclideanSimplex ι, 0 ≤ inner ℝ (simplexNegField v (toEuclidean p))
        (y - toEuclidean p)) ↔
        IsPopulationNash v p := by
    have heq : ∀ q : ι → ℝ,
        inner ℝ (simplexNegField v (toEuclidean p)) (toEuclidean q - toEuclidean p) =
          (∑ i, p i * v p i) - ∑ i, q i * v p i := by
      intro q
      rw [PiLp.inner_apply]
      simp only [simplexNegField, toEuclidean, PiLp.sub_apply, Pi.neg_apply,
        RCLike.inner_apply, conj_trivial]
      have h1 : ∑ i, -(q i * v p i) = -(∑ i, q i * v p i) := by rw [← sum_neg_distrib]
      have h2 : ∑ i, -(-(p i) * v p i) = ∑ i, p i * v p i := by
        apply sum_congr rfl; intro i _; ring
      calc ∑ i, (q i - p i) * (-v p i)
          = ∑ i, (p i * v p i - q i * v p i) := by
            apply sum_congr rfl; intro i _; ring
        _ = (∑ i, p i * v p i) - ∑ i, q i * v p i := sum_sub_distrib _ _
    constructor
    · intro h
      refine ⟨hp, fun q hq ↦ ?_⟩
      have hq' := h (toEuclidean q) ⟨q, hq, rfl⟩
      rw [heq q] at hq'
      linarith
    · intro hn y hy
      obtain ⟨q, hq, rfl⟩ := hy
      rw [heq q]
      linarith [hn.2 hq]
  constructor
  · intro hfix
    rw [← hvi_iff]
    intro y hy
    have hspec := projectedEvolution_spec nonempty_euclideanSimplex
      isClosed_euclideanSimplex convex_euclideanSimplex hmono hcont ⟨p, hp, rfl⟩
    have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun _ : ℝ ↦ toEuclidean p)
          (metricProjection (posTangentConeAt (euclideanSimplex ι) (toEuclidean p))
            (-simplexNegField v (toEuclidean p))) t := by
      filter_upwards [hspec.2.1.2.2, ae_restrict_mem measurableSet_Ioi] with t ht_deriv ht_pos
      have hev : (fun s ↦ Φ s (toEuclidean p)) =ᶠ[𝓝 t] fun _ ↦ toEuclidean p := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact hfix s hs.le
      rw [hev.hasDerivAt_iff] at ht_deriv
      simpa only [hfix t ht_pos.le] using ht_deriv
    have hae_ne : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
      rw [Filter.neBot_iff, ne_eq, MeasureTheory.ae_eq_bot]
      simp [Measure.restrict_eq_zero]
    obtain ⟨t, ht_deriv⟩ := hae.exists
    have hzero : metricProjection (posTangentConeAt (euclideanSimplex ι) (toEuclidean p))
        (-simplexNegField v (toEuclidean p)) = 0 :=
      (hasDerivAt_const t (toEuclidean p)).unique ht_deriv |>.symm
    have htan : y - toEuclidean p ∈ posTangentConeAt (euclideanSimplex ι) (toEuclidean p) := by
      refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
        (ξ := fun r ↦ (1 - r) • toEuclidean p + r • y) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
        exact convex_euclideanSimplex ⟨p, hp, rfl⟩ hy (sub_nonneg.mpr hr.2.le) hr.1.le (by ring)
      · have heq : (fun r : ℝ ↦ r⁻¹ • ((1 - r) • toEuclidean p + r • y - toEuclidean p)) =ᶠ[𝓝[>] 0]
            fun _ ↦ y - toEuclidean p := by
          filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          have hlin : (1 - r) • toEuclidean p + r • y - toEuclidean p =
              r • (y - toEuclidean p) := by module
          rw [hlin, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        exact tendsto_const_nhds.congr' heq.symm
    have hconv : Convex ℝ (posTangentConeAt (euclideanSimplex ι) (toEuclidean p)) := by
      rw [← VariationalAnalysis.distClarkeTangentCone_eq_posTangentConeAt_of_convex
        convex_euclideanSimplex ((mem_euclideanSimplex_iff (toEuclidean p)).mpr hp)]
      exact VariationalAnalysis.convex_distClarkeTangentCone (euclideanSimplex ι) (toEuclidean p)
    have hP := isMetricProjection_metricProjection
      ⟨(0 : EuclideanSpace ℝ ι), VariationalAnalysis.zero_mem_posTangentConeAt_of_mem
        ((mem_euclideanSimplex_iff (toEuclidean p)).mpr hp)⟩
      (VariationalAnalysis.isClosed_posTangentConeAt (euclideanSimplex ι)
        (toEuclidean p)).isComplete
      hconv
    have hle := (hP (-simplexNegField v (toEuclidean p))).2 htan
    rw [hzero, sub_zero, sub_zero, inner_neg_left, neg_nonpos] at hle
    exact hle
  · intro hn t ht
    refine projectedEvolution_fixed_of_vi nonempty_euclideanSimplex isClosed_euclideanSimplex
      convex_euclideanSimplex hmono hcont ⟨⟨p, hp, rfl⟩, fun y hy ↦ ?_⟩ ht
    exact (hvi_iff.mpr hn) y hy

/-- **Nonexpansiveness of simplex projection dynamics (`11.16`).** Along the constructed
projected evolution, distance between trajectories—and in particular Euclidean distance to any
population Nash equilibrium `p`—is nonincreasing in time.

This differs from [hofbauer2009] by obtaining global contractivity directly from the
maximal-monotone Crandall–Liggett semigroup `projectedEvolution`. -/
@[main_result, cite hofbauer2009 "Section 3 (Projection dynamics contraction)"
    (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorFlow) (mode := flowTracking)]
theorem projectionDynamics_stable_contraction (v : (ι → ℝ) → ι → ℝ)
    (hmono : (SetValuedOperator.ofFunction (simplexNegField v)).IsMonotone)
    (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t) {x₀ p : ι → ℝ}
    (hx₀ : x₀ ∈ simplex ι) (hp : IsPopulationNash v p) :
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
    let hcont : Continuous (simplexNegField v) :=
      e.symm.continuous.comp ((hv.comp e.continuous).neg)
    let Φ := projectedEvolution nonempty_euclideanSimplex isClosed_euclideanSimplex
      convex_euclideanSimplex hmono hcont
    dist (Φ t (toEuclidean x₀)) (toEuclidean p) ≤ dist (toEuclidean x₀) (toEuclidean p) := by
  intro e hcont Φ
  have hvi : ∀ y ∈ euclideanSimplex ι,
      0 ≤ inner ℝ (simplexNegField v (toEuclidean p)) (y - toEuclidean p) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [PiLp.inner_apply]
    simp only [simplexNegField, toEuclidean, PiLp.sub_apply, Pi.neg_apply,
      RCLike.inner_apply, conj_trivial]
    have heq : ∑ i, (q i - p i) * (-v p i) = (∑ i, p i * v p i) - ∑ i, q i * v p i := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    rw [heq]
    linarith [hp.2 hq]
  have hfix : Φ t (toEuclidean p) = toEuclidean p :=
    projectedEvolution_fixed_of_vi nonempty_euclideanSimplex isClosed_euclideanSimplex
      convex_euclideanSimplex hmono hcont ⟨⟨p, hp.1, rfl⟩, fun y hy ↦ hvi y hy⟩ ht
  have hcontr := projectedEvolution_contraction nonempty_euclideanSimplex
    isClosed_euclideanSimplex convex_euclideanSimplex hmono hcont
    ⟨x₀, hx₀, rfl⟩ ⟨p, hp.1, rfl⟩ t
  simpa [Φ, hfix] using hcontr

end ProjectionDynamics

end OptimizationDynamics.Game
