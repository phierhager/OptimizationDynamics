/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Finite-time analysis of UCB algorithms for stochastic multi-armed bandits

This module proves finite-time probability-space pseudo-regret bounds for the Upper Confidence
Bound (`UCB`) algorithm on arbitrary finite arm sets `ι` with sub-Gaussian (and in particular
`[0, 1]`-bounded Hoeffding) stochastic rewards:

* **Reward-tape model:** `X : ι → ℕ → Ω → ℝ` records the reward on the `s`-th pull of arm `i`,
  with true arm mean `μ_arm i`, optimal arm `i⋆`, and suboptimality gaps `Δ i = μ_arm i⋆ - μ_arm i`.
* **Sub-Gaussian tail hypothesis:** `HasArmSubgaussianTails` records the one-sided concentration
  inequality `μ.real {ω | X̄_{i, s} ω - μ_arm i ≥ ε} ≤ exp(-s ε² / (2 σ²))` and its lower-tail
  counterpart for each arm `i` and pull count `1 ≤ s ≤ T`.
* **Helper lemma from `HasSubgaussianMGF`:** `hasArmSubgaussianTails_of_iIndep_Icc` derives the
  exact `σ = 1 / 2` tails from `[0, 1]`-bounded independent rewards via Hoeffding's lemma
  (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`).

Main results:

* `ucb_suboptimal_pull_expectation_le`: for any `α ≥ 4` and suboptimal arm `i` (`Δ i > 0`),
  `E[N_i(T)] ≤ 4 + 4 α σ² log T / Δ_i²`.
* `ucb_pseudo_regret_gap_dependent_le`: gap-dependent pseudo-regret bound
  `∑_i Δ_i E[N_i(T)] ≤ ∑_{i : Δ_i > 0} (4 α σ² log T / Δ_i + 4 Δ_i)`.
* `ucb_pseudo_regret_gap_independent_le`: problem-independent bound
  `∑_i Δ_i E[N_i(T)] ≤ 4 σ √(α K T log T) + 4 ∑_i Δ_i`.
* `ucb1_bounded_pseudo_regret_le`: exact `UCB1` (`α = 8`, `σ = 1 / 2`, radius `√(2 log T / s)`)
  gap-dependent and `O(√(K T log T))` regret bounds for `[0, 1]`-bounded independent rewards.

## References

* [auer2002ucb], Theorem 1, for finite-time analysis of `UCB1`.
* [hoeffding1963] for Hoeffding's concentration inequality on bounded rewards.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace OptimizationDynamics.OnlineLearning

section UCBDefinitions

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Empirical mean `X̄_{i, s}(ω) = s⁻¹ ∑_{k < s} X i k ω` after `s` pulls of arm `i`. -/
noncomputable def armEmpMean (X : ι → ℕ → Ω → ℝ) (i : ι) (s : ℕ) (ω : Ω) : ℝ :=
  (s : ℝ)⁻¹ * ∑ k ∈ range s, X i k ω

/-- Exploration bonus `√(α * σ² * log T / s)` for `s` pulls of an arm (`UCB1` takes `α = 8`,
`σ = 1 / 2`, giving `√(2 log T / s)`). -/
noncomputable def ucbBonus (α σ : ℝ) (T s : ℕ) : ℝ :=
  Real.sqrt (α * σ ^ 2 * Real.log (T : ℝ) / (s : ℝ))

/-- Upper confidence index `X̄_{i, s}(ω) + √(α * σ² * log T / s)`. -/
noncomputable def ucbIndex (X : ι → ℕ → Ω → ℝ) (α σ : ℝ) (T : ℕ) (i : ι) (s : ℕ) (ω : Ω) : ℝ :=
  armEmpMean X i s ω + ucbBonus α σ T s

/-- A pull sequence `arm : ℕ → Ω → ι` with pull counts `pullCount arm t ω i` follows the `UCB`
policy over horizon `T` if every round `t < T` either pulls an unpulled arm (initialization) or
pulls an arm maximizing `ucbIndex` among the currently pulled arms. -/
def pullCount (arm : ℕ → Ω → ι) (t : ℕ) (ω : Ω) (i : ι) : ℕ :=
  ((range t).filter fun s ↦ arm s ω = i).card

/-- Predicate specifying that `arm` follows the `UCB(α, σ, T)` selection rule on horizon `T`. -/
structure IsUCBPolicy (X : ι → ℕ → Ω → ℝ) (α σ : ℝ) (T : ℕ) (arm : ℕ → Ω → ι) : Prop where
  /-- Each arm is pulled at least once before index maximization begins: if an arm is pulled
  at round `t` with `pullCount ≥ 1`, then every arm has already been pulled at least once and
  the chosen arm maximizes `ucbIndex`. -/
  maximize : ∀ t < T, ∀ ω i,
    0 < pullCount arm t ω i → arm t ω = i →
      ∀ j, 0 < pullCount arm t ω j ∧
        ucbIndex X α σ T j (pullCount arm t ω j) ω ≤
          ucbIndex X α σ T i (pullCount arm t ω i) ω

attribute [nolint provenance taxonomy] IsUCBPolicy.maximize

/-- One-sided sub-Gaussian concentration bounds on empirical means of every arm up to horizon `T`.
-/
structure HasArmSubgaussianTails {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ι → ℕ → Ω → ℝ) (μ_arm : ι → ℝ) (σ : ℝ) (T : ℕ) : Prop where
  /-- Upper-tail concentration for every arm and pull count `1 ≤ s ≤ T`. -/
  upper : ∀ i, ∀ s, 1 ≤ s → s ≤ T → ∀ ε, 0 ≤ ε →
    μ.real {ω | armEmpMean X i s ω - μ_arm i ≥ ε} ≤ Real.exp (-((s : ℝ) * ε ^ 2) / (2 * σ ^ 2))
  /-- Lower-tail concentration for every arm and pull count `1 ≤ s ≤ T`. -/
  lower : ∀ i, ∀ s, 1 ≤ s → s ≤ T → ∀ ε, 0 ≤ ε →
    μ.real {ω | μ_arm i - armEmpMean X i s ω ≥ ε} ≤ Real.exp (-((s : ℝ) * ε ^ 2) / (2 * σ ^ 2))

attribute [nolint provenance taxonomy]
  HasArmSubgaussianTails.upper
  HasArmSubgaussianTails.lower

omit [Fintype ι] in
private theorem pullCount_succ (arm : ℕ → Ω → ι) (t : ℕ) (ω : Ω) (i : ι) :
    pullCount arm (t + 1) ω i = pullCount arm t ω i + if arm t ω = i then 1 else 0 := by
  simp only [pullCount, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

omit [Fintype ι] in
private theorem pullCount_mono (arm : ℕ → Ω → ι) (ω : Ω) (i : ι) {s t : ℕ} (h : s ≤ t) :
    pullCount arm s ω i ≤ pullCount arm t ω i :=
  card_le_card (filter_subset_filter _ (range_mono h))

omit [Fintype ι] in
private theorem pullCount_le (arm : ℕ → Ω → ι) (t : ℕ) (ω : Ω) (i : ι) :
    pullCount arm t ω i ≤ t :=
  (card_filter_le _ _).trans_eq (card_range t)

private theorem sum_pullCount_eq (arm : ℕ → Ω → ι) (T : ℕ) (ω : Ω) :
    ∑ i : ι, pullCount arm T ω i = T := by
  induction T with
  | zero => simp [pullCount]
  | succ T ih =>
    simp_rw [pullCount_succ, sum_add_distrib, ih]
    simp

omit [Fintype ι] [DecidableEq ι] in
/-- **Derivation of `HasArmSubgaussianTails` from `[0, 1]`-bounded independent rewards.** Uses
Mathlib's Hoeffding lemma (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) with exact variance
proxy `σ = 1 / 2`. -/
@[folklore, nolint taxonomy]
theorem hasArmSubgaussianTails_of_iIndep_Icc {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → ℕ → Ω → ℝ} {μ_arm : ι → ℝ} {T : ℕ}
    (hIcc : ∀ i k ω, X i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ i k, AEMeasurable (X i k) μ)
    (hmean : ∀ i k, ∫ ω, X i k ω ∂μ = μ_arm i)
    (hindep : ∀ i, iIndepFun (fun k ω ↦ X i k ω - μ_arm i) μ) :
    HasArmSubgaussianTails μ X μ_arm (1 / 2) T := by
  have hsubG : ∀ i k, HasSubgaussianMGF (fun ω ↦ X i k ω - μ_arm i) ((1 / 2 : ℝ≥0) ^ 2) μ := by
    intro i k
    have h1 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := fun ω ↦ X i k ω - μ_arm i)
      (a := -μ_arm i) (b := 1 - μ_arm i)
      ((hmeas i k).sub aemeasurable_const)
      (ae_of_all μ fun ω ↦ ⟨by linarith [(hIcc i k ω).1], by linarith [(hIcc i k ω).2]⟩)
      (by
        rw [integral_sub (Integrable.of_bound ((hmeas i k).aestronglyMeasurable) 1
          (ae_of_all μ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hIcc i k ω).1]; exact (hIcc i k ω).2))
          (integrable_const _), hmean i k, integral_const, probReal_univ, one_smul, sub_self])
    have hprox : (‖(1 - μ_arm i) - (-μ_arm i)‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, NNReal.coe_one]
      norm_num
    rwa [hprox] at h1
  have hsum_subG : ∀ i s, HasSubgaussianMGF (fun ω ↦ ∑ k ∈ range s, (X i k ω - μ_arm i))
      (∑ _k ∈ range s, (1 / 2 : ℝ≥0) ^ 2) μ := fun i s ↦
    HasSubgaussianMGF.sum_of_iIndepFun (hindep i) (fun k _ ↦ hsubG i k)
  have hbound_sign : ∀ (s : ℕ) (i : ι) (ε : ℝ), 1 ≤ s → 0 ≤ ε →
      μ.real {ω | armEmpMean X i s ω - μ_arm i ≥ ε} ≤
          Real.exp (-((s : ℝ) * ε ^ 2) / (2 * (1 / 2 : ℝ) ^ 2)) ∧
      μ.real {ω | μ_arm i - armEmpMean X i s ω ≥ ε} ≤
          Real.exp (-((s : ℝ) * ε ^ 2) / (2 * (1 / 2 : ℝ) ^ 2)) := by
    intro s i ε hs hε
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hsum_eq : ((∑ _k ∈ range s, (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = (s : ℝ) / 4 := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have heq_exp : -((s : ℝ) * ε) ^ 2 / (2 * ((∑ _k ∈ range s, (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) =
        -((s : ℝ) * ε ^ 2) / (2 * (1 / 2 : ℝ) ^ 2) := by
      rw [hsum_eq]; field_simp [hs_pos.ne']; ring
    have hset_u : {ω | armEmpMean X i s ω - μ_arm i ≥ ε} =
        {ω | ∑ k ∈ range s, (X i k ω - μ_arm i) ≥ (s : ℝ) * ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq, armEmpMean, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, ge_iff_le]
      have hrew : (s : ℝ)⁻¹ * ∑ k ∈ range s, X i k ω - μ_arm i =
          (s : ℝ)⁻¹ * (∑ k ∈ range s, X i k ω - (s : ℝ) * μ_arm i) := by
        field_simp [hs_pos.ne']
      rw [hrew]
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h hs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
      · intro h
        have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul] at this
    have hset_l : {ω | μ_arm i - armEmpMean X i s ω ≥ ε} =
        {ω | -(∑ k ∈ range s, (X i k ω - μ_arm i)) ≥ (s : ℝ) * ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq, armEmpMean, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, ge_iff_le]
      have hrew : μ_arm i - (s : ℝ)⁻¹ * ∑ k ∈ range s, X i k ω =
          (s : ℝ)⁻¹ * (-(∑ k ∈ range s, X i k ω - (s : ℝ) * μ_arm i)) := by
        field_simp [hs_pos.ne']; ring
      rw [hrew]
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h hs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
      · intro h
        have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul] at this
    constructor
    · rw [hset_u]
      exact ((hsum_subG i s).measure_ge_le (mul_nonneg hs_pos.le hε)).trans_eq
        (congrArg Real.exp heq_exp)
    · rw [hset_l]
      exact ((hsum_subG i s).neg.measure_ge_le (mul_nonneg hs_pos.le hε)).trans_eq
        (congrArg Real.exp heq_exp)
  exact ⟨fun i s hs _ ε hε ↦ (hbound_sign s i ε hs hε).1,
    fun i s hs _ ε hε ↦ (hbound_sign s i ε hs hε).2⟩

/-! ### Finite-time `UCB` pull-count and pseudo-regret theorems -/

omit [Fintype ι] in
/-- **Expected suboptimal pull-count bound for `UCB`.** Under `HasArmSubgaussianTails` with
parameter `σ > 0`, exploration constant `α ≥ 4`, optimal arm `i⋆`, and suboptimal arm `i` with
gap `Δ = μ_arm i⋆ - μ_arm i > 0`, for any horizon `T ≥ 1`:
`E[N_i(T)] ≤ 4 + 4 α σ² log T / Δ²`.

Adapted from [auer2002ucb], Theorem 1: differs from the source by supporting general sub-Gaussian
tails with arbitrary variance proxy `σ > 0` and exploration constant `α ≥ 4`. -/
@[main_result, cite auer2002ucb "Theorem 1" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := inExpectation)
    (rate := "O(log T / Δ_i²)")]
theorem ucb_suboptimal_pull_expectation_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → ℕ → Ω → ℝ} {μ_arm : ι → ℝ} {α σ : ℝ} {T : ℕ}
    {arm : ℕ → Ω → ι} {iStar i : ι}
    (hUCB : IsUCBPolicy X α σ T arm)
    (htails : HasArmSubgaussianTails μ X μ_arm σ T)
    (hα : 4 ≤ α) (hσ : 0 < σ) (hT : 1 ≤ T)
    (hΔ : 0 < μ_arm iStar - μ_arm i)
    (hN_int : Integrable (fun ω ↦ (pullCount arm T ω i : ℝ)) μ) :
    ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      4 + 4 * α * σ ^ 2 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) ^ 2 := by
  set Δ := μ_arm iStar - μ_arm i
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hTR
  set u_real : ℝ := 4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ ^ 2
  set u : ℕ := Nat.ceil u_real
  have hu_ge : u_real ≤ (u : ℝ) := Nat.le_ceil u_real
  have hu_le : (u : ℝ) ≤ u_real + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- Define bad concentration events `E_opt` and `E_sub`.
  let E_opt : Set Ω := ⋃ s ∈ Icc 1 T,
    {ω | μ_arm iStar - armEmpMean X iStar s ω ≥ ucbBonus α σ T s}
  let E_sub : Set Ω := ⋃ r ∈ Icc 1 T,
    {ω | armEmpMean X i r ω - μ_arm i ≥ ucbBonus α σ T r}
  -- Pathwise decomposition: `N_i(T) ≤ 1 + u + T * 1_{E_opt ∪ E_sub}`.
  have hpath : ∀ ω : Ω, (pullCount arm T ω i : ℝ) ≤
      (1 + (u : ℝ)) + (E_opt ∪ E_sub).indicator (fun _ ↦ (T : ℝ)) ω := by
    intro ω
    by_cases hbad : ω ∈ E_opt ∪ E_sub
    · rw [Set.indicator_of_mem hbad]
      have hle : (pullCount arm T ω i : ℝ) ≤ T := by exact_mod_cast pullCount_le arm T ω i
      linarith [show (0 : ℝ) ≤ 1 + (u : ℝ) by positivity]
    · rw [Set.indicator_of_notMem hbad, add_zero]
      have hle_nat : pullCount arm T ω i ≤ 1 + u := by
        by_contra hgt
        push Not at hgt
        -- Find a round `t < T` where `arm t ω = i` and `pullCount arm t ω i ≥ max 1 u`.
        have hex : ∃ t < T, arm t ω = i ∧ 1 ≤ pullCount arm t ω i ∧ u ≤ pullCount arm t ω i := by
          have hcard : ∃ t < T, arm t ω = i ∧ pullCount arm t ω i = pullCount arm T ω i - 1 := by
            have hne : ((range T).filter fun t ↦ arm t ω = i).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have : pullCount arm T ω i = 0 := by simp [pullCount, hemp]
              omega
            let t := ((range T).filter fun t ↦ arm t ω = i).max' hne
            have ht_mem := mem_filter.mp (max'_mem _ hne)
            refine ⟨t, mem_range.mp ht_mem.1, ht_mem.2, ?_⟩
            have hsub : ((range T).filter fun s ↦ arm s ω = i) =
                insert t ((range t).filter fun s ↦ arm s ω = i) := by
              ext s
              simp only [mem_filter, mem_range, mem_insert]
              constructor
              · rintro ⟨hsT, hs⟩
                have hst : s ≤ t := le_max' _ s (mem_filter.mpr ⟨mem_range.mpr hsT, hs⟩)
                rcases eq_or_lt_of_le hst with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨hlt, hs⟩
              · rintro (rfl | ⟨hst, hs⟩)
                · exact ⟨mem_range.mp ht_mem.1, ht_mem.2⟩
                · exact ⟨hst.trans (mem_range.mp ht_mem.1), hs⟩
            have ht_not : t ∉ (range t).filter fun s ↦ arm s ω = i := by simp
            have hceq : pullCount arm T ω i = pullCount arm t ω i + 1 := by
              rw [pullCount, hsub, card_insert_of_notMem ht_not, pullCount]
            omega
          obtain ⟨t, htT, hti, hcnt⟩ := hcard
          exact ⟨t, htT, hti, by omega, by omega⟩
        obtain ⟨t, htT, hti, h1, hu1⟩ := hex
        obtain ⟨hopt_pos, hidx⟩ := hUCB.maximize t htT ω i h1 hti iStar
        set s := pullCount arm t ω iStar
        set r := pullCount arm t ω i
        have hs_mem : s ∈ Icc 1 T :=
          mem_Icc.mpr ⟨hopt_pos, (pullCount_le arm t ω iStar).trans htT.le⟩
        have hr_mem : r ∈ Icc 1 T := mem_Icc.mpr ⟨h1, (pullCount_le arm t ω i).trans htT.le⟩
        have hno_opt : ¬ (μ_arm iStar - armEmpMean X iStar s ω ≥ ucbBonus α σ T s) := fun h ↦
          hbad (Or.inl (Set.mem_biUnion hs_mem h))
        have hno_sub : ¬ (armEmpMean X i r ω - μ_arm i ≥ ucbBonus α σ T r) := fun h ↦
          hbad (Or.inr (Set.mem_biUnion hr_mem h))
        push Not at hno_opt hno_sub
        have hbonus_le : 2 * ucbBonus α σ T r ≤ Δ := by
          have hr_ge : u_real ≤ (r : ℝ) := hu_ge.trans (by exact_mod_cast hu1)
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr h1
          have hsq : (2 * ucbBonus α σ T r) ^ 2 ≤ Δ ^ 2 := by
            rw [mul_pow, ucbBonus, Real.sq_sqrt (by positivity)]
            have : (2 : ℝ) ^ 2 * (α * σ ^ 2 * Real.log (T : ℝ) / (r : ℝ)) =
                4 * α * σ ^ 2 * Real.log (T : ℝ) / (r : ℝ) := by ring
            rw [this, div_le_iff₀ hr_pos]
            have hmul := mul_le_mul_of_nonneg_right hr_ge (sq_nonneg Δ)
            simp only [u_real] at hmul
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 hΔ.ne')] at hmul
            linarith
          nlinarith [Real.sqrt_nonneg (α * σ ^ 2 * Real.log (T : ℝ) / (r : ℝ))]
        simp only [ucbIndex] at hidx
        linarith
      exact_mod_cast hle_nat
  -- Bound `μ.real (E_opt ∪ E_sub) ≤ 2 / T`.
  have htail_one : ∀ s ∈ Icc 1 T,
      Real.exp (-((s : ℝ) * (ucbBonus α σ T s) ^ 2) / (2 * σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2 := by
    intro s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (mem_Icc.mp hs).1
    have hsq : (ucbBonus α σ T s) ^ 2 = α * σ ^ 2 * Real.log (T : ℝ) / (s : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hexp_eq : -((s : ℝ) * (ucbBonus α σ T s) ^ 2) / (2 * σ ^ 2) =
        -(α / 2) * Real.log (T : ℝ) := by
      rw [hsq]
      field_simp [hs_pos.ne', hσ.ne']
    rw [hexp_eq]
    have hle : -(α / 2) * Real.log (T : ℝ) ≤ -2 * Real.log (T : ℝ) := by
      nlinarith [hα, hlog_nn]
    calc Real.exp (-(α / 2) * Real.log (T : ℝ))
        ≤ Real.exp (-2 * Real.log (T : ℝ)) := Real.exp_le_exp.mpr hle
      _ = 1 / (T : ℝ) ^ 2 := by
          rw [show -2 * Real.log (T : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (T : ℝ)) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos, one_div]
  have hprob_opt : μ.real E_opt ≤ 1 / (T : ℝ) := by
    calc μ.real E_opt
        ≤ ∑ s ∈ Icc 1 T, μ.real {ω | μ_arm iStar - armEmpMean X iStar s ω ≥ ucbBonus α σ T s} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Icc 1 T, (1 / (T : ℝ) ^ 2) := sum_le_sum fun s hs ↦
          (htails.lower iStar s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
            (ucbBonus α σ T s) (Real.sqrt_nonneg _)).trans (htail_one s hs)
      _ = (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 1 / (T : ℝ) := by field_simp [hT_pos.ne']
  have hprob_sub : μ.real E_sub ≤ 1 / (T : ℝ) := by
    calc μ.real E_sub
        ≤ ∑ r ∈ Icc 1 T, μ.real {ω | armEmpMean X i r ω - μ_arm i ≥ ucbBonus α σ T r} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Icc 1 T, (1 / (T : ℝ) ^ 2) := sum_le_sum fun r hr ↦
          (htails.upper i r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
            (ucbBonus α σ T r) (Real.sqrt_nonneg _)).trans (htail_one r hr)
      _ = (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 1 / (T : ℝ) := by field_simp [hT_pos.ne']
  have hprob_tot : μ.real (E_opt ∪ E_sub) ≤ 2 / (T : ℝ) := by
    calc μ.real (E_opt ∪ E_sub)
        ≤ μ.real E_opt + μ.real E_sub := measureReal_union_le _ _
      _ ≤ 1 / (T : ℝ) + 1 / (T : ℝ) := add_le_add hprob_opt hprob_sub
      _ = 2 / (T : ℝ) := by ring
  -- Integrate via outer measure (`lintegral` / `toReal`) without needing measurability of `E_*`.
  have hE_le : μ.real (toMeasurable μ (E_opt ∪ E_sub)) ≤ 2 / (T : ℝ) := by
    rw [Measure.real, measure_toMeasurable]; exact hprob_tot
  let B := toMeasurable μ (E_opt ∪ E_sub)
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ _
  have hpathB : ∀ ω : Ω, (pullCount arm T ω i : ℝ) ≤
      (1 + (u : ℝ)) + B.indicator (fun _ ↦ (T : ℝ)) ω := fun ω ↦ by
    have h0 := hpath ω
    have hsub : (E_opt ∪ E_sub).indicator (fun _ ↦ (T : ℝ)) ω ≤
        B.indicator (fun _ ↦ (T : ℝ)) ω := by
      by_cases hm : ω ∈ E_opt ∪ E_sub
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (subset_toMeasurable μ _ hm)]
      · rw [Set.indicator_of_notMem hm]
        exact Set.indicator_nonneg (fun _ _ ↦ hT_pos.le) ω
    linarith
  have hB_int : Integrable (B.indicator fun _ ↦ (T : ℝ)) μ :=
    (integrable_const (T : ℝ)).indicator hB_meas
  have hint := integral_mono hN_int ((integrable_const (1 + (u : ℝ))).add hB_int) hpathB
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (integrable_const (1 + (u : ℝ))) hB_int,
    integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hB_meas, smul_eq_mul] at hint
  have hBT : μ.real B * (T : ℝ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hE_le hT_pos.le
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
  linarith

/-- **Gap-dependent finite-time pseudo-regret bound for `UCB`.** Summing
`ucb_suboptimal_pull_expectation_le` over all suboptimal arms gives
`∑_i Δ_i E[N_i(T)] ≤ ∑_{i : Δ_i > 0} (4 α σ² log T / Δ_i + 4 Δ_i)`.

Adapted from [auer2002ucb], Theorem 1: differs from the source by working for general sub-Gaussian
tails with arbitrary `σ > 0` and `α ≥ 4`. -/
@[main_result, cite auer2002ucb "Theorem 1" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := inExpectation)
    (rate := "O(∑_{Δ_i > 0} (log T / Δ_i + Δ_i))")]
theorem ucb_pseudo_regret_gap_dependent_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → ℕ → Ω → ℝ} {μ_arm : ι → ℝ} {α σ : ℝ} {T : ℕ}
    {arm : ℕ → Ω → ι} {iStar : ι}
    (hUCB : IsUCBPolicy X α σ T arm)
    (htails : HasArmSubgaussianTails μ X μ_arm σ T)
    (hopt : ∀ i, μ_arm i ≤ μ_arm iStar)
    (hα : 4 ≤ α) (hσ : 0 < σ) (hT : 1 ≤ T)
    (hN_int : ∀ i, Integrable (fun ω ↦ (pullCount arm T ω i : ℝ)) μ) :
    ∑ i : ι, (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      ∑ i ∈ univ.filter (fun i ↦ 0 < μ_arm iStar - μ_arm i),
        (4 * α * σ ^ 2 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) +
          4 * (μ_arm iStar - μ_arm i)) := by
  have hsplit : ∑ i : ι, (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ =
      ∑ i ∈ univ.filter (fun i ↦ 0 < μ_arm iStar - μ_arm i),
        (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ := by
    rw [← sum_filter_add_sum_filter_not univ (fun i ↦ 0 < μ_arm iStar - μ_arm i)]
    have hzero : ∑ i ∈ univ.filter (fun i ↦ ¬ 0 < μ_arm iStar - μ_arm i),
        (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ = 0 :=
      sum_eq_zero fun i hi ↦ by
        have hle := (mem_filter.mp hi).2
        have hge : 0 ≤ μ_arm iStar - μ_arm i := sub_nonneg.mpr (hopt i)
        have : μ_arm iStar - μ_arm i = 0 := le_antisymm (not_lt.mp hle) hge
        simp [this]
    rw [hzero, add_zero]
  rw [hsplit]
  refine sum_le_sum fun i hi ↦ ?_
  have hΔ : 0 < μ_arm iStar - μ_arm i := (mem_filter.mp hi).2
  have hN := ucb_suboptimal_pull_expectation_le hUCB htails hα hσ hT hΔ (hN_int i)
  have hmul := mul_le_mul_of_nonneg_left hN hΔ.le
  refine hmul.trans_eq ?_
  field_simp [hΔ.ne']
  ring

/-- **Problem-independent `O(√(K T log T))` finite-time pseudo-regret bound for `UCB`.** Splitting
arms at the optimal gap threshold `Δ₀ = √(4 α σ² |ι| log T / T)` yields
`∑_i Δ_i E[N_i(T)] ≤ 4 σ √(α |ι| T log T) + 4 ∑_i Δ_i`.

Adapted from [auer2002ucb], Theorem 1: differs from the source by giving an explicit
problem-independent `√(K T log T)` bound for general sub-Gaussian tails. -/
@[main_result, cite auer2002ucb "Theorem 1, problem-independent bound" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := inExpectation)
    (rate := "O(σ √(K T log T) + ∑ Δ_i)")]
theorem ucb_pseudo_regret_gap_independent_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Nonempty ι] {X : ι → ℕ → Ω → ℝ} {μ_arm : ι → ℝ} {α σ : ℝ} {T : ℕ}
    {arm : ℕ → Ω → ι} {iStar : ι}
    (hUCB : IsUCBPolicy X α σ T arm)
    (htails : HasArmSubgaussianTails μ X μ_arm σ T)
    (hopt : ∀ i, μ_arm i ≤ μ_arm iStar)
    (hα : 4 ≤ α) (hσ : 0 < σ) (hT : 1 ≤ T)
    (hN_int : ∀ i, Integrable (fun ω ↦ (pullCount arm T ω i : ℝ)) μ) :
    ∑ i : ι, (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      4 * σ * Real.sqrt (α * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        4 * ∑ i : ι, (μ_arm iStar - μ_arm i) := by
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hK_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hTR
  set Δ₀ : ℝ := Real.sqrt (4 * α * σ ^ 2 * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ))
  have hΔ₀_nn : 0 ≤ Δ₀ := Real.sqrt_nonneg _
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i)]
  have hsmall : ∑ i ∈ univ.filter (fun i ↦ ¬ Δ₀ < μ_arm iStar - μ_arm i),
      (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤ Δ₀ * (T : ℝ) := by
    calc ∑ i ∈ univ.filter (fun i ↦ ¬ Δ₀ < μ_arm iStar - μ_arm i),
            (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ
        ≤ ∑ i ∈ univ.filter (fun i ↦ ¬ Δ₀ < μ_arm iStar - μ_arm i),
            Δ₀ * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ :=
          sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (not_lt.mp (mem_filter.mp hi).2)
            (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      _ ≤ ∑ i : ι, Δ₀ * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ :=
          sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg hΔ₀_nn
            (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      _ = Δ₀ * ∑ i : ι, ∫ ω, (pullCount arm T ω i : ℝ) ∂μ := by rw [← mul_sum]
      _ = Δ₀ * ∫ ω, ∑ i : ι, (pullCount arm T ω i : ℝ) ∂μ := by
          rw [integral_finsetSum _ fun i _ ↦ hN_int i]
      _ = Δ₀ * (T : ℝ) := by
          have heq : (fun ω ↦ ∑ i : ι, (pullCount arm T ω i : ℝ)) = fun _ ↦ (T : ℝ) :=
            funext fun ω ↦ by exact_mod_cast sum_pullCount_eq arm T ω
          rw [heq, integral_const, probReal_univ, one_smul]
  have hbig : ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
      (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      Δ₀ * (T : ℝ) + 4 * ∑ i : ι, (μ_arm iStar - μ_arm i) := by
    by_cases hΔ₀_pos : Δ₀ = 0
    · -- If `log T = 0`, `T = 1`, so `N_i(1) ≤ 1 ≤ 4` trivially.
      have hlog0 : Real.log (T : ℝ) = 0 := by
        have hsq : 4 * α * σ ^ 2 * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ) = 0 := by
          have := congrArg (· ^ 2) hΔ₀_pos
          rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
        have hpos_coeff : 0 < 4 * α * σ ^ 2 * (Fintype.card ι : ℝ) / (T : ℝ) := by positivity
        have : (4 * α * σ ^ 2 * (Fintype.card ι : ℝ) / (T : ℝ)) * Real.log (T : ℝ) = 0 := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsq
        exact (mul_eq_zero.mp this).resolve_left hpos_coeff.ne'
      have hsum_le : ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
          (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
          4 * ∑ i : ι, (μ_arm iStar - μ_arm i) := by
        rw [mul_sum]
        calc ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
                (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ
            ≤ ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
                4 * (μ_arm iStar - μ_arm i) := by
              refine sum_le_sum fun i hi ↦ ?_
              have hΔ : 0 < μ_arm iStar - μ_arm i := by
                rw [← hΔ₀_pos]; exact (mem_filter.mp hi).2
              have hN := ucb_suboptimal_pull_expectation_le hUCB htails hα hσ hT hΔ (hN_int i)
              rw [hlog0, mul_zero, zero_div, add_zero] at hN
              nlinarith
          _ ≤ ∑ i : ι, 4 * (μ_arm iStar - μ_arm i) :=
              sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (hopt i))
      linarith [mul_nonneg hΔ₀_nn hT_pos.le]
    · have hΔ₀_gt : 0 < Δ₀ := lt_of_le_of_ne hΔ₀_nn (Ne.symm hΔ₀_pos)
      have hΔ₀_sq : Δ₀ ^ 2 =
          4 * α * σ ^ 2 * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ) :=
        Real.sq_sqrt (by positivity)
      calc ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
              (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ
          ≤ ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
              (4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ₀ + 4 * (μ_arm iStar - μ_arm i)) := by
            refine sum_le_sum fun i hi ↦ ?_
            have hΔ_gt : Δ₀ < μ_arm iStar - μ_arm i := (mem_filter.mp hi).2
            have hΔ : 0 < μ_arm iStar - μ_arm i := hΔ₀_gt.trans hΔ_gt
            have hN := ucb_suboptimal_pull_expectation_le hUCB htails hα hσ hT hΔ (hN_int i)
            have hmul := mul_le_mul_of_nonneg_left hN hΔ.le
            have heq : (μ_arm iStar - μ_arm i) *
                (4 + 4 * α * σ ^ 2 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) ^ 2) =
                4 * α * σ ^ 2 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) +
                  4 * (μ_arm iStar - μ_arm i) := by field_simp [hΔ.ne']; ring
            have hdiv : 4 * α * σ ^ 2 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) ≤
                4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ₀ :=
              div_le_div_of_nonneg_left (by positivity) hΔ₀_gt hΔ_gt.le
            linarith
        _ = (∑ _i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
              (4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ₀)) +
            4 * ∑ i ∈ univ.filter (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i),
              (μ_arm iStar - μ_arm i) := by rw [sum_add_distrib, ← mul_sum]
        _ ≤ (Fintype.card ι : ℝ) * (4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ₀) +
            4 * ∑ i : ι, (μ_arm iStar - μ_arm i) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun i ↦ sub_nonneg.mpr (hopt i)) (by norm_num))
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_filter_le univ (fun i ↦ Δ₀ < μ_arm iStar - μ_arm i))
              (by positivity)
        _ = Δ₀ * (T : ℝ) + 4 * ∑ i : ι, (μ_arm iStar - μ_arm i) := by
            congr 1
            have : (Fintype.card ι : ℝ) * (4 * α * σ ^ 2 * Real.log (T : ℝ) / Δ₀) =
                Δ₀ ^ 2 * (T : ℝ) / Δ₀ := by
              rw [hΔ₀_sq]; field_simp [hT_pos.ne', hΔ₀_gt.ne']
            rw [this]; field_simp [hΔ₀_gt.ne']
  have h2Δ : 2 * (Δ₀ * (T : ℝ)) =
      4 * σ * Real.sqrt (α * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
    have hsq : (2 * (Δ₀ * (T : ℝ))) ^ 2 =
        (4 * σ * Real.sqrt (α * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hT_pos.ne']
      ring
    have h1 : 0 ≤ 2 * (Δ₀ * (T : ℝ)) := by positivity
    have h2 : 0 ≤ 4 * σ * Real.sqrt (α * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
      positivity
    nlinarith
  linarith

/-- **Exact `UCB1` finite-time pseudo-regret bounds for `[0, 1]`-bounded independent rewards.**
Specializes `ucb_pseudo_regret_gap_dependent_le` and `ucb_pseudo_regret_gap_independent_le` via
Hoeffding's lemma (`α = 8`, `σ = 1 / 2`, exploration bonus `√(2 log T / s)`).

Adapted from [auer2002ucb], Theorem 1: differs from the source by using the horizon-based bonus
`√(2 log T / s)` instead of `√(2 log t / s)`. -/
@[main_result, cite auer2002ucb "Theorem 1" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := inExpectation)
    (rate := "O(∑ 8 log T / Δ_i) and O(√(K T log T))")]
theorem ucb1_bounded_pseudo_regret_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Nonempty ι] {X : ι → ℕ → Ω → ℝ} {μ_arm : ι → ℝ} {T : ℕ}
    {arm : ℕ → Ω → ι} {iStar : ι}
    (hUCB : IsUCBPolicy X 8 (1 / 2) T arm)
    (hIcc : ∀ i k ω, X i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmeasX : ∀ i k, AEMeasurable (X i k) μ)
    (hmean : ∀ i k, ∫ ω, X i k ω ∂μ = μ_arm i)
    (hindep : ∀ i, iIndepFun (fun k ω ↦ X i k ω - μ_arm i) μ)
    (hopt : ∀ i, μ_arm i ≤ μ_arm iStar) (hT : 1 ≤ T)
    (hN_int : ∀ i, Integrable (fun ω ↦ (pullCount arm T ω i : ℝ)) μ) :
    (∑ i : ι, (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      ∑ i ∈ univ.filter (fun i ↦ 0 < μ_arm iStar - μ_arm i),
        (8 * Real.log (T : ℝ) / (μ_arm iStar - μ_arm i) +
          4 * (μ_arm iStar - μ_arm i))) ∧
    (∑ i : ι, (μ_arm iStar - μ_arm i) * ∫ ω, (pullCount arm T ω i : ℝ) ∂μ ≤
      4 * Real.sqrt (2 * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        4 * (Fintype.card ι : ℝ)) := by
  have htails := hasArmSubgaussianTails_of_iIndep_Icc (T := T) hIcc hmeasX hmean hindep
  constructor
  · have h := ucb_pseudo_regret_gap_dependent_le hUCB htails hopt (by norm_num) (by norm_num) hT
      hN_int
    refine h.trans_eq ?_
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  · have h := ucb_pseudo_regret_gap_independent_le hUCB htails hopt (by norm_num) (by norm_num) hT
      hN_int
    have hΔ_le : ∑ i : ι, (μ_arm iStar - μ_arm i) ≤ (Fintype.card ι : ℝ) := by
      calc ∑ i : ι, (μ_arm iStar - μ_arm i)
          ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ ↦ by
            have h1 : μ_arm iStar ≤ 1 := by
              rw [← hmean iStar 0]
              calc ∫ ω, X iStar 0 ω ∂μ ≤ ∫ _ω : Ω, (1 : ℝ) ∂μ :=
                    integral_mono (Integrable.of_bound (hmeasX iStar 0).aestronglyMeasurable 1
                      (ae_of_all μ fun ω ↦ by
                        rw [Real.norm_eq_abs, abs_of_nonneg (hIcc iStar 0 ω).1]
                        exact (hIcc iStar 0 ω).2))
                      (integrable_const 1) (fun ω ↦ (hIcc iStar 0 ω).2)
                _ = 1 := by rw [integral_const, probReal_univ, one_smul]
            have h0 : 0 ≤ μ_arm i := by
              rw [← hmean i 0]; exact integral_nonneg fun ω ↦ (hIcc i 0 ω).1
            linarith
        _ = (Fintype.card ι : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hsq : 4 * (1 / 2 : ℝ) *
        Real.sqrt (8 * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) =
        4 * Real.sqrt (2 * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
      rw [show (8 : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ) =
        4 * (2 * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    linarith

end UCBDefinitions

end OptimizationDynamics.OnlineLearning
