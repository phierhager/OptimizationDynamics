/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.ProductMeasure
public import OptimizationDynamics.Game.Learning.RegretMatching
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Game.MixedExtension
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Bandit Regret Matching and Bandit Internal Regret Minimization (`11.05`, `11.08`)

Proves genuine partial-information (bandit) convergence rates on the infinite product probability
space `uniformSeqMeasure := Measure.infinitePi (fun _ : ℕ ↦ uniformIco)`
(`uniformIco := volume.restrict (Set.Ico (0 : ℝ) 1)`) via inverse-CDF sampling `sampleSimplex`
and importance-weighted loss estimators `importanceWeightedLoss`:

* **Bandit Regret Matching (`11.05`, `[cesabianchi2006]`)**:
  - `banditEstimator_unbiased_and_variance`: exact conditional unbiasedness
    `E[ℓ̂_t(a) | h] = ℓ_t(a)` and conditional variance bound
    `E[(ℓ̂_t(a) - ℓ_t(a))² | h] ≤ B² |α| / γ`.
  - `banditRegretMatching_expected_regret_le`: Bochner expected external regret
    `≤ B |α| √(2 T / γ) + γ B T` on the actual played actions for bounded losses `ℓ t a ∈ [0, B]`,
    and `banditRegretMatching_sublinear_expected_regret_le`: `≤ (√2 + 1) B |α|^{2/3} T^{2/3}` under
    exploration tuning `γ = (|α|² / T)^{1/3}`.
* **Bandit Internal & Swap Regret (`11.08`, `[hart2000]`, `[cesabianchi2006]`)**:
  - `banditHartMasColell_expected_internal_and_swap_regret_le`: Bochner expected pairwise internal
    regret `≤ B |α| √(2 T / γ)` and induced expected swap regret
    `≤ B |α|^{3/2} √(2 T / γ) + 2 γ B T` on the actual played actions using the
    importance-weighted Hart–Mas-Colell calibrated procedure (reinforcement / modified RM).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics.Game

section ProductUniformSampling

/-- Uniform probability measure on `[0, 1)`. -/
noncomputable def uniformIco : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

@[nolint provenance taxonomy]
instance instIsProbabilityMeasure_uniformIco : IsProbabilityMeasure uniformIco :=
  ⟨by simp [uniformIco, Real.volume_Ico]⟩

/-- Infinite i.i.d. `Uniform([0, 1))` product probability measure. -/
noncomputable def uniformSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformIco)

@[nolint provenance taxonomy]
instance instIsProbabilityMeasure_uniformSeqMeasure : IsProbabilityMeasure uniformSeqMeasure := by
  dsimp only [uniformSeqMeasure]; infer_instance

private def finRangeEquiv (k : ℕ) : Fin k ≃ Finset.range k where
  toFun j := ⟨j.1, mem_range.mpr j.2⟩
  invFun i := ⟨i.1, mem_range.mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma integral_infinitePi_fin_prefix (k : ℕ) (f : (Fin k → ℝ) → ℝ)
    (hf : Measurable f) :
    ∫ ω : ℕ → ℝ, f (ω ∘ Fin.val) ∂uniformSeqMeasure =
      ∫ y : Fin k → ℝ, f y ∂Measure.pi (fun _ : Fin k ↦ uniformIco) := by
  let g : (Finset.range k → ℝ) → ℝ := fun y ↦ f (y ∘ finRangeEquiv k)
  have hgm : Measurable g :=
    hf.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (finRangeEquiv k j))
  have hlhs : ∫ ω : ℕ → ℝ, f (ω ∘ Fin.val) ∂uniformSeqMeasure =
      ∫ y : Finset.range k → ℝ, g y ∂Measure.pi (fun _ : Finset.range k ↦ uniformIco) :=
    integral_restrict_infinitePi (μ := fun _ : ℕ ↦ uniformIco) hgm.aestronglyMeasurable
  rw [hlhs]
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finRangeEquiv k))
      (Measure.pi fun _ : Fin k ↦ uniformIco)
      (Measure.pi fun _ : Finset.range k ↦ uniformIco) :=
    measurePreserving_piCongrLeft (fun _ : Finset.range k ↦ uniformIco) (finRangeEquiv k)
  rw [← hmp.integral_comp']
  rfl

/-- One-step Fubini / product-measure integration for bounded measurable finite-prefix functionals
on `uniformSeqMeasure`. -/
@[folklore, nolint taxonomy]
lemma integral_uniformSeqMeasure_step (k : ℕ) (f : (Fin k → ℝ) → ℝ → ℝ)
    (hmeas : Measurable (fun p : (Fin k → ℝ) × ℝ ↦ f p.1 p.2))
    {C : ℝ} (hbd : ∀ h u, |f h u| ≤ C) :
    ∫ ω : ℕ → ℝ, f (ω ∘ Fin.val) (ω k) ∂uniformSeqMeasure =
      ∫ ω : ℕ → ℝ, (∫ u : ℝ, f (ω ∘ Fin.val) u ∂uniformIco) ∂uniformSeqMeasure := by
  let fNext : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ f (Fin.init y) (y (Fin.last k))
  have hfNext_m : Measurable fNext :=
    hmeas.comp ((Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last k)))
  have hprev_m : Measurable (fun h : Fin k → ℝ ↦ ∫ u : ℝ, f h u ∂uniformIco) :=
    (hmeas.stronglyMeasurable.integral_prod_right).measurable
  have hlhs : ∫ ω : ℕ → ℝ, f (ω ∘ Fin.val) (ω k) ∂uniformSeqMeasure =
      ∫ y : Fin (k + 1) → ℝ, fNext y ∂Measure.pi (fun _ : Fin (k + 1) ↦ uniformIco) :=
    integral_infinitePi_fin_prefix (k + 1) fNext hfNext_m
  have hrhs : ∫ ω : ℕ → ℝ, (∫ u : ℝ, f (ω ∘ Fin.val) u ∂uniformIco) ∂uniformSeqMeasure =
      ∫ h : Fin k → ℝ, (∫ u : ℝ, f h u ∂uniformIco) ∂Measure.pi (fun _ : Fin k ↦ uniformIco) :=
    integral_infinitePi_fin_prefix k (fun h ↦ ∫ u : ℝ, f h u ∂uniformIco) hprev_m
  rw [hlhs, hrhs]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ uniformIco) (Fin.last k)
  rw [← hmp.symm.integral_comp']
  have hint : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ f p.2 p.1)
      (uniformIco.prod (Measure.pi fun _ : Fin k ↦ uniformIco)) :=
    Integrable.of_bound (hmeas.comp measurable_swap).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hbd p.2 p.1)
  have heq : (fun p : ℝ × (Fin k → ℝ) ↦
      fNext ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last k)).symm p)) =
      fun p : ℝ × (Fin k → ℝ) ↦ f p.2 p.1 := funext fun ⟨u, h⟩ ↦ by
    dsimp only [fNext]
    have hinit : Fin.init (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) u h) = h := by
      ext j
      change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) u h j.castSucc = h j
      have hsub : (Fin.last k).succAbove j = j.castSucc :=
        congrFun (Fin.succAbove_last (n := k)) j
      rw [← hsub, Fin.insertNth_apply_succAbove]
    have hlast : Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) u h (Fin.last k) = u := by simp
    change f (Fin.init (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) u h))
      (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) u h (Fin.last k)) = f h u
    rw [hinit, hlast]
  rw [heq]
  exact integral_prod_symm (fun p : ℝ × (Fin k → ℝ) ↦ f p.2 p.1) hint

end ProductUniformSampling

section SimplexInverseCDF

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Cumulative distribution cutoff for `p : α → ℝ` along `Fintype.equivFin α`. -/
noncomputable def simplexCdf (p : α → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, if h : j < Fintype.card α then p ((Fintype.equivFin α).symm ⟨j, h⟩) else 0

omit [Nonempty α] in
private lemma simplexCdf_zero (p : α → ℝ) : simplexCdf p 0 = 0 := by simp [simplexCdf]

omit [Nonempty α] in
private lemma simplexCdf_succ_of_lt (p : α → ℝ) {k : ℕ} (hk : k < Fintype.card α) :
    simplexCdf p (k + 1) = simplexCdf p k + p ((Fintype.equivFin α).symm ⟨k, hk⟩) := by
  simp [simplexCdf, sum_range_succ, hk]

omit [Nonempty α] in
private lemma simplexCdf_card {p : α → ℝ} (hp : p ∈ simplex α) :
    simplexCdf p (Fintype.card α) = 1 := by
  simp only [simplexCdf]
  calc ∑ j ∈ range (Fintype.card α),
          (if h : j < Fintype.card α then p ((Fintype.equivFin α).symm ⟨j, h⟩) else 0)
      = ∑ j : Fin (Fintype.card α), p ((Fintype.equivFin α).symm j) := by
          rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ ↦ by simp [j.2]
    _ = ∑ a : α, p a := Equiv.sum_comp (Fintype.equivFin α).symm p
    _ = 1 := sum_eq_one_of_mem_simplex hp

omit [Nonempty α] in
private lemma simplexCdf_mono {p : α → ℝ} (hp : p ∈ simplex α) : Monotone (simplexCdf p) :=
  fun i j hij ↦ sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ ↦ by
    split_ifs with h
    · exact nonneg_of_mem_simplex hp _
    · exact le_rfl

/-- Inverse-CDF categorical sampler turning `u ∈ [0, 1)` into an action drawn from `p`. -/
noncomputable def sampleSimplex (p : α → ℝ) (u : ℝ) : α :=
  let e := Fintype.equivFin α
  open scoped Classical in
  if h : ∃ k : Fin (Fintype.card α), u ∈ Set.Ico (simplexCdf p k.1) (simplexCdf p (k.1 + 1)) then
    e.symm h.choose
  else e.symm ⟨0, Fintype.card_pos⟩

private lemma sampleSimplex_eq_of_mem {p : α → ℝ} (hp : p ∈ simplex α)
    {k : Fin (Fintype.card α)} {u : ℝ}
    (hu : u ∈ Set.Ico (simplexCdf p k.1) (simplexCdf p (k.1 + 1))) :
    sampleSimplex p u = (Fintype.equivFin α).symm k := by
  classical
  have hex : ∃ j : Fin (Fintype.card α),
      u ∈ Set.Ico (simplexCdf p j.1) (simplexCdf p (j.1 + 1)) := ⟨k, hu⟩
  dsimp only [sampleSimplex]; rw [dite_eq_left hex]
  congr 1; apply Fin.ext
  have hj := hex.choose_spec
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hj.2, hu.1, simplexCdf_mono hp (Nat.succ_le_of_lt hlt)]
  · linarith [hu.2, hj.1, simplexCdf_mono hp (Nat.succ_le_of_lt hgt)]

private lemma measurableSet_sampleSimplex_preimage {p : α → ℝ} (hp : p ∈ simplex α) (a : α) :
    MeasurableSet (sampleSimplex p ⁻¹' {a}) := by
  classical
  let K := Fintype.card α
  let e := Fintype.equivFin α
  let I (k : Fin K) : Set ℝ := Set.Ico (simplexCdf p k.1) (simplexCdf p (k.1 + 1))
  let U : Set ℝ := ⋃ k : Fin K, I k
  have hU_m : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  let k₀ : Fin K := e a
  by_cases h0 : k₀.1 = 0
  · have hset : sampleSimplex p ⁻¹' {a} = I k₀ ∪ Uᶜ := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro hu
        by_cases hmem : u ∈ U
        · left
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
          have heq := sampleSimplex_eq_of_mem hp hk
          rw [hu] at heq
          have : k = k₀ := e.symm.injective (by simpa [k₀] using heq.symm)
          rwa [← this]
        · exact Or.inr hmem
      · rintro (hu | hnot)
        · rw [sampleSimplex_eq_of_mem hp hu]; exact e.symm_apply_apply a
        · dsimp only [sampleSimplex]
          have hno : ¬ ∃ k : Fin K, u ∈ I k := fun h ↦ hnot (Set.mem_iUnion.mpr h)
          rw [dite_eq_right hno]
          have hk_eq : (⟨0, Fintype.card_pos⟩ : Fin K) = k₀ := Fin.ext h0.symm
          rw [hk_eq]; exact e.symm_apply_apply a
    rw [hset]; exact measurableSet_Ico.union hU_m.compl
  · have hset : sampleSimplex p ⁻¹' {a} = I k₀ := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hu
        by_cases hmem : u ∈ U
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
          have heq := sampleSimplex_eq_of_mem hp hk
          rw [hu] at heq
          have : k = k₀ := e.symm.injective (by simpa [k₀] using heq.symm)
          rwa [← this]
        · exfalso; dsimp only [sampleSimplex] at hu
          have hno : ¬ ∃ k : Fin K, u ∈ I k := fun h ↦ hmem (Set.mem_iUnion.mpr h)
          rw [dite_eq_right hno] at hu
          have hk_eq : (⟨0, Fintype.card_pos⟩ : Fin K) = k₀ :=
            e.symm.injective (by simpa [k₀] using hu)
          exact h0 (congrArg Fin.val hk_eq).symm
      · intro hu; rw [sampleSimplex_eq_of_mem hp hu]; exact e.symm_apply_apply a
    rw [hset]; exact measurableSet_Ico

/-- Exact inverse-CDF expectation formula:
`∫_{u ∈ [0, 1)} g(sampleSimplex p u) = ∑ a, p a * g a`. -/
@[folklore, nolint taxonomy]
lemma integral_uniformIco_sampleSimplex {p : α → ℝ} (hp : p ∈ simplex α) (g : α → ℝ) :
    ∫ u : ℝ, g (sampleSimplex p u) ∂uniformIco = ∑ a : α, p a * g a := by
  let K := Fintype.card α
  let e := Fintype.equivFin α
  let I (k : Fin K) : Set ℝ := Set.Ico (simplexCdf p k.1) (simplexCdf p (k.1 + 1))
  have hdisj : Pairwise fun j k : Fin K ↦ Disjoint (I j) (I k) := by
    intro j k hne
    refine Set.disjoint_left.mpr fun u hj hk ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [hj.2, hk.1, simplexCdf_mono hp (Nat.succ_le_of_lt hlt)]
    · linarith [hk.2, hj.1, simplexCdf_mono hp (Nat.succ_le_of_lt hgt)]
  have hunion : ⋃ k : Fin K, I k = Set.Ico (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_iUnion, I, Set.mem_Ico]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨(simplexCdf_zero p ▸ simplexCdf_mono hp (Nat.zero_le k.1)).trans h1,
        lt_of_lt_of_le h2 ((simplexCdf_mono hp k.2).trans_eq (simplexCdf_card hp))⟩
    · intro ⟨h0, h1⟩
      have hcov : ∀ n : ℕ, n ≤ K → u < simplexCdf p n →
          ∃ k : Fin K, simplexCdf p k.1 ≤ u ∧ u < simplexCdf p (k.1 + 1) := by
        intro n hn hlt
        induction n with
        | zero => linarith [simplexCdf_zero p]
        | succ n ih =>
          by_cases hprev : u < simplexCdf p n
          · exact ih (Nat.le_of_succ_le hn) hprev
          · exact ⟨⟨n, Nat.lt_of_succ_le hn⟩, le_of_not_gt hprev, hlt⟩
      exact hcov K le_rfl (by rwa [simplexCdf_card hp])
  calc ∫ u : ℝ, g (sampleSimplex p u) ∂uniformIco
      = ∫ u in ⋃ k : Fin K, I k, g (sampleSimplex p u) ∂volume := by
          dsimp only [uniformIco]; rw [hunion]
    _ = ∑ k : Fin K, ∫ u in I k, g (sampleSimplex p u) ∂volume := by
          rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hdisj]
          intro k
          have hconst : Set.EqOn (fun u ↦ g (sampleSimplex p u)) (fun _ ↦ g (e.symm k)) (I k) :=
            fun u hu ↦ by exact congrArg g (sampleSimplex_eq_of_mem hp hu)
          have hfin : volume (I k) ≠ ⊤ := by simp [I, Real.volume_Ico]
          exact (integrableOn_const hfin).congr_fun hconst.symm measurableSet_Ico
    _ = ∑ k : Fin K, p (e.symm k) * g (e.symm k) :=
          sum_congr rfl fun k _ ↦ by
            have hconst : Set.EqOn (fun u ↦ g (sampleSimplex p u)) (fun _ ↦ g (e.symm k)) (I k) :=
              fun u hu ↦ by exact congrArg g (sampleSimplex_eq_of_mem hp hu)
            rw [setIntegral_congr_fun measurableSet_Ico hconst, setIntegral_const,
              Measure.real, Real.volume_Ico,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (simplexCdf_mono hp (Nat.le_succ k.1))),
              simplexCdf_succ_of_lt p k.2, add_sub_cancel_left, smul_eq_mul]
    _ = ∑ a : α, p a * g a := Equiv.sum_comp e.symm (fun a ↦ p a * g a)

end SimplexInverseCDF

section BanditMixAndEstimator

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Exploration-mixed distribution `p_γ(x)(a) = (1 - γ) * x a + γ / |α|`. -/
noncomputable def exploreMix (γ : ℝ) (x : α → ℝ) (a : α) : ℝ :=
  (1 - γ) * x a + γ / (Fintype.card α : ℝ)

@[folklore, nolint taxonomy]
lemma exploreMix_mem {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {x : α → ℝ} (hx : x ∈ simplex α) :
    exploreMix γ x ∈ simplex α := by
  have hKpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  refine mem_simplex.mpr ⟨fun a ↦ by
    dsimp [exploreMix]
    exact add_nonneg (mul_nonneg (by linarith) (nonneg_of_mem_simplex hx a)) (by positivity), ?_⟩
  simp only [exploreMix, sum_add_distrib, ← mul_sum, sum_eq_one_of_mem_simplex hx,
    mul_one, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hKpos.ne']; ring

omit [Nonempty α] in
@[folklore, nolint taxonomy]
lemma exploreMix_ge {γ : ℝ} (hγ1 : γ ≤ 1) {x : α → ℝ} (hx : x ∈ simplex α) (a : α) :
    γ / (Fintype.card α : ℝ) ≤ exploreMix γ x a := by
  dsimp [exploreMix]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - γ) (nonneg_of_mem_simplex hx a)]

/-- Importance-weighted bandit loss estimator `ℓ̂(a) = 1_{I = a} * ℓ a / p a`. -/
noncomputable def importanceWeightedLoss [DecidableEq α] (p ℓ : α → ℝ) (I a : α) : ℝ :=
  if I = a then ℓ a / p a else 0

/-- **Exact unbiasedness and conditional variance of the importance-weighted bandit loss
estimator (`11.05`, `[cesabianchi2006]`).**

This formalization differs from [cesabianchi2006] Section 6.2 by realizing the categorical draw
via exact inverse-CDF sampling `sampleSimplex` against `uniformIco = volume.restrict (Ico 0 1)`.
-/
@[main_result, nolint taxonomy,
  cite cesabianchi2006 "Section 6.2, importance-weighted estimator unbiasedness and variance"
    (relation := adapted)]
theorem banditEstimator_unbiased_and_variance [DecidableEq α]
    {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (_hB : 0 ≤ B)
    {x ℓ : α → ℝ} (hx : x ∈ simplex α) (hℓ : ∀ a, ℓ a ∈ Set.Icc 0 B) (a : α) :
    let p := exploreMix γ x
    (∫ u : ℝ, importanceWeightedLoss p ℓ (sampleSimplex p u) a ∂uniformIco = ℓ a) ∧
    (∫ u : ℝ, (importanceWeightedLoss p ℓ (sampleSimplex p u) a - ℓ a) ^ 2 ∂uniformIco ≤
      B ^ 2 * (Fintype.card α : ℝ) / γ) := by
  intro p
  have hp_mem : p ∈ simplex α := exploreMix_mem hγ0.le hγ1 hx
  have hKpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hp_lb : γ / (Fintype.card α : ℝ) ≤ p a := exploreMix_ge hγ1 hx a
  have hp_pos : 0 < p a := lt_of_lt_of_le (div_pos hγ0 hKpos) hp_lb
  have hunb : ∫ u : ℝ, importanceWeightedLoss p ℓ (sampleSimplex p u) a ∂uniformIco = ℓ a := by
    rw [integral_uniformIco_sampleSimplex hp_mem (fun b ↦ importanceWeightedLoss p ℓ b a)]
    simp only [importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ _ hp_pos.ne'
  refine ⟨hunb, ?_⟩
  rw [integral_uniformIco_sampleSimplex hp_mem
    (fun b ↦ (importanceWeightedLoss p ℓ b a - ℓ a) ^ 2)]
  have hvar_eq : ∑ b : α, p b * (importanceWeightedLoss p ℓ b a - ℓ a) ^ 2 =
      ℓ a ^ 2 / p a - ℓ a ^ 2 := by
    have hexp : ∀ b : α, p b * (importanceWeightedLoss p ℓ b a - ℓ a) ^ 2 =
        p b * importanceWeightedLoss p ℓ b a ^ 2 -
          2 * ℓ a * (p b * importanceWeightedLoss p ℓ b a) + p b * ℓ a ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_eq_one_of_mem_simplex hp_mem, one_mul]
    have h1 : ∑ b : α, p b * importanceWeightedLoss p ℓ b a ^ 2 = ℓ a ^ 2 / p a := by
      simp only [importanceWeightedLoss, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte, div_pow]
      field_simp [hp_pos.ne']
    have h2 : ∑ b : α, p b * importanceWeightedLoss p ℓ b a = ℓ a := by
      simp only [importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      exact mul_div_cancel₀ _ hp_pos.ne'
    rw [h1, h2]; ring
  rw [hvar_eq]
  have h1 : ℓ a ^ 2 / p a - ℓ a ^ 2 ≤ B ^ 2 / p a := by
    have hsq : ℓ a ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hℓ a).1 (hℓ a).2 2
    linarith [div_le_div_of_nonneg_right hsq hp_pos.le, sq_nonneg (ℓ a)]
  have h2 : B ^ 2 / p a ≤ B ^ 2 * (Fintype.card α : ℝ) / γ := by
    have := div_le_div_of_nonneg_left (sq_nonneg B) (div_pos hγ0 hKpos) hp_lb
    refine this.trans_eq ?_; field_simp [hγ0.ne', hKpos.ne']
  exact h1.trans h2

/-! ### Finite-state adaptive bandit process engine on `uniformSeqMeasure` -/

section BanditEngine

variable {S : Type*}

/-- Finite-prefix state sequence driven by i.i.d. `Uniform([0, 1))` randomizers and an adaptive
exploration-mixed categorical sampler. -/
noncomputable def banditStateHist (init : S) (mixStrat : ℕ → S → α → ℝ)
    (upd : ℕ → S → α → S) : (t : ℕ) → (Fin t → ℝ) → S
  | 0, _ => init
  | t + 1, h =>
    let s := banditStateHist init mixStrat upd t (Fin.init h)
    upd t s (sampleSimplex (mixStrat t s) (h (Fin.last t)))

attribute [nolint provenance taxonomy] banditStateHist.eq_def

/-- Finite-prefix state sequence evaluated along `ω : ℕ → ℝ`. -/
noncomputable def banditState (init : S) (mixStrat : ℕ → S → α → ℝ)
    (upd : ℕ → S → α → S) (ω : ℕ → ℝ) (t : ℕ) : S :=
  banditStateHist init mixStrat upd t (ω ∘ Fin.val)

/-- Action sampled at round `t` along `ω : ℕ → ℝ`. -/
noncomputable def banditAction (init : S) (mixStrat : ℕ → S → α → ℝ)
    (upd : ℕ → S → α → S) (ω : ℕ → ℝ) (t : ℕ) : α :=
  sampleSimplex (mixStrat t (banditState init mixStrat upd ω t)) (ω t)

private lemma banditState_succ (init : S) (mixStrat : ℕ → S → α → ℝ)
    (upd : ℕ → S → α → S) (ω : ℕ → ℝ) (t : ℕ) :
    banditState init mixStrat upd ω (t + 1) =
      upd t (banditState init mixStrat upd ω t) (banditAction init mixStrat upd ω t) := rfl

private lemma banditStateHist_finite_range (init : S) (mixStrat : ℕ → S → α → ℝ)
    (upd : ℕ → S → α → S) (t : ℕ) :
    (Set.range (banditStateHist init mixStrat upd t)).Finite := by
  induction t with
  | zero => exact (Set.finite_singleton init).subset (by rintro _ ⟨_, rfl⟩; rfl)
  | succ t ih =>
    refine (ih.prod Set.finite_univ |>.image (fun p : S × α ↦ upd t p.1 p.2)).subset ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨(banditStateHist init mixStrat upd t (Fin.init h),
      sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t (Fin.init h)))
        (h (Fin.last t))), ⟨⟨Fin.init h, rfl⟩, trivial⟩, rfl⟩

private lemma banditStateHist_measurableSet_eq
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (s : S) :
    MeasurableSet (banditStateHist init mixStrat upd t ⁻¹' {s}) := by
  classical
  induction t generalizing s with
  | zero =>
    by_cases h : init = s
    · convert MeasurableSet.univ; ext _; simp [banditStateHist, h]
    · convert MeasurableSet.empty; ext _; simp [banditStateHist, h]
  | succ t ih =>
    let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
    have heq : banditStateHist init mixStrat upd (t + 1) ⁻¹' {s} =
        ⋃ r ∈ Fprev,
          (Fin.init ⁻¹' (banditStateHist init mixStrat upd t ⁻¹' {r})) ∩
          ⋃ a ∈ univ.filter (fun a : α ↦ upd t r a = s),
            (fun h : Fin (t + 1) → ℝ ↦ h (Fin.last t)) ⁻¹'
              (sampleSimplex (mixStrat t r) ⁻¹' {a}) := by
      ext h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        mem_filter, mem_univ, true_and, banditStateHist]
      constructor
      · intro hs
        refine ⟨banditStateHist init mixStrat upd t (Fin.init h),
          (banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨Fin.init h, rfl⟩,
          rfl,
          sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t (Fin.init h)))
            (h (Fin.last t)), hs, rfl⟩
      · rintro ⟨r, _, hr, a, ha, hua⟩
        rw [hr, hua, ha]
    rw [heq]
    refine Finset.measurableSet_biUnion Fprev fun r _ ↦ ?_
    refine ((ih r).preimage (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)).inter ?_
    exact Finset.measurableSet_biUnion _ fun a _ ↦
      (measurableSet_sampleSimplex_preimage (hmix t r) a).preimage
        (measurable_pi_apply (Fin.last t))

private lemma banditStep_measurable
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (g : S → α → ℝ) :
    Measurable (fun p : (Fin t → ℝ) × ℝ ↦
      g (banditStateHist init mixStrat upd t p.1)
        (sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t p.1)) p.2)) := by
  classical
  let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
  have heq : (fun p : (Fin t → ℝ) × ℝ ↦
        g (banditStateHist init mixStrat upd t p.1)
          (sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t p.1)) p.2)) =
      fun p ↦ ∑ r ∈ Fprev, ∑ a : α,
        if p.1 ∈ banditStateHist init mixStrat upd t ⁻¹' {r} ∧
           p.2 ∈ sampleSimplex (mixStrat t r) ⁻¹' {a}
        then g r a else 0 := funext fun ⟨h, u⟩ ↦ by
    let r₀ := banditStateHist init mixStrat upd t h
    let a₀ := sampleSimplex (mixStrat t r₀) u
    have hr₀ : r₀ ∈ Fprev :=
      (banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨h, rfl⟩
    rw [sum_eq_single r₀]
    · rw [sum_eq_single a₀]
      · simp [r₀, a₀]
      · intro a _ ha; simp [r₀, a₀, Ne.symm ha]
      · intro ha; exact absurd (mem_univ a₀) ha
    · intro r _ hr; exact sum_eq_zero fun a _ ↦ by simp [r₀, Ne.symm hr]
    · intro hr; exact absurd hr₀ hr
  rw [heq]
  refine Finset.measurable_fun_sum Fprev fun r _ ↦ Finset.measurable_fun_sum univ fun a _ ↦ ?_
  have hmset : MeasurableSet
      ((banditStateHist init mixStrat upd t ⁻¹' {r}) ×ˢ (sampleSimplex (mixStrat t r) ⁻¹' {a})) :=
    (banditStateHist_measurableSet_eq init mixStrat hmix upd t r).prod
      (measurableSet_sampleSimplex_preimage (hmix t r) a)
  exact Measurable.ite hmset measurable_const measurable_const

private lemma banditState_measurable_comp
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (g : S → ℝ) :
    Measurable (fun ω : ℕ → ℝ ↦ g (banditState init mixStrat upd ω t)) := by
  classical
  let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
  have heq : (fun ω : ℕ → ℝ ↦ g (banditState init mixStrat upd ω t)) =
      fun ω ↦ ∑ r ∈ Fprev,
        if ω ∘ Fin.val ∈ banditStateHist init mixStrat upd t ⁻¹' {r} then g r else 0 :=
    funext fun ω ↦ by
      let r₀ := banditStateHist init mixStrat upd t (ω ∘ Fin.val)
      have hr₀ : r₀ ∈ Fprev :=
        (banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨ω ∘ Fin.val, rfl⟩
      rw [sum_eq_single r₀]
      · simp [banditState, r₀]
      · intro r _ hr; simp [r₀, Ne.symm hr]
      · intro hr; exact absurd hr₀ hr
  rw [heq]
  have hproj : Measurable (fun ω : ℕ → ℝ ↦ ω ∘ Fin.val : (ℕ → ℝ) → (Fin t → ℝ)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  exact Finset.measurable_fun_sum Fprev fun r _ ↦
    Measurable.ite ((banditStateHist_measurableSet_eq init mixStrat hmix upd t r).preimage hproj)
      measurable_const measurable_const

private lemma banditState_integrable_comp
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (g : S → ℝ) :
    Integrable (fun ω : ℕ → ℝ ↦ g (banditState init mixStrat upd ω t)) uniformSeqMeasure := by
  let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
  let C : ℝ := ∑ r ∈ Fprev, |g r|
  refine Integrable.of_bound
    (banditState_measurable_comp init mixStrat hmix upd t g).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun r ↦ |g r|) (fun _ _ ↦ abs_nonneg _)
    ((banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨ω ∘ Fin.val, rfl⟩)

private lemma banditStep_integrable
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (g : S → α → ℝ) :
    Integrable (fun ω : ℕ → ℝ ↦
      g (banditState init mixStrat upd ω t) (banditAction init mixStrat upd ω t))
      uniformSeqMeasure := by
  let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
  let C : ℝ := ∑ r ∈ Fprev, ∑ a : α, |g r a|
  have hproj : Measurable (fun ω : ℕ → ℝ ↦ ((ω ∘ Fin.val : Fin t → ℝ), ω t)) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply t)
  refine Integrable.of_bound
    ((banditStep_measurable init mixStrat hmix upd t g).comp hproj).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |g (banditState init mixStrat upd ω t) (banditAction init mixStrat upd ω t)| ≤
      ∑ a : α, |g (banditState init mixStrat upd ω t) a| :=
    single_le_sum (f := fun a : α ↦ |g (banditState init mixStrat upd ω t) a|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ _)
  have h2 : ∑ a : α, |g (banditState init mixStrat upd ω t) a| ≤ C :=
    single_le_sum (f := fun r ↦ ∑ a : α, |g r a|) (fun r _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      ((banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨ω ∘ Fin.val, rfl⟩)
  exact h1.trans h2

private lemma banditStep_integral_eq
    (init : S) (mixStrat : ℕ → S → α → ℝ)
    (hmix : ∀ t s, mixStrat t s ∈ simplex α)
    (upd : ℕ → S → α → S) (t : ℕ) (g : S → α → ℝ) :
    ∫ ω : ℕ → ℝ,
        g (banditState init mixStrat upd ω t) (banditAction init mixStrat upd ω t)
        ∂uniformSeqMeasure =
      ∫ ω : ℕ → ℝ,
        (∑ a : α, mixStrat t (banditState init mixStrat upd ω t) a *
          g (banditState init mixStrat upd ω t) a)
        ∂uniformSeqMeasure := by
  let Fprev := (banditStateHist_finite_range init mixStrat upd t).toFinset
  let C : ℝ := ∑ r ∈ Fprev, ∑ a : α, |g r a|
  have hbd : ∀ (h : Fin t → ℝ) (u : ℝ),
      |g (banditStateHist init mixStrat upd t h)
          (sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t h)) u)| ≤ C :=
    fun h u ↦
      (single_le_sum (f := fun a : α ↦ |g (banditStateHist init mixStrat upd t h) a|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ _)).trans
        (single_le_sum (f := fun r ↦ ∑ a : α, |g r a|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
          ((banditStateHist_finite_range init mixStrat upd t).mem_toFinset.mpr ⟨h, rfl⟩))
  have hstep := integral_uniformSeqMeasure_step t
    (fun h u ↦ g (banditStateHist init mixStrat upd t h)
      (sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t h)) u))
    (banditStep_measurable init mixStrat hmix upd t g) hbd
  rw [show (fun ω : ℕ → ℝ ↦
      g (banditState init mixStrat upd ω t) (banditAction init mixStrat upd ω t)) =
      fun ω ↦ g (banditStateHist init mixStrat upd t (ω ∘ Fin.val))
        (sampleSimplex (mixStrat t (banditStateHist init mixStrat upd t (ω ∘ Fin.val))) (ω t))
      from rfl, hstep]
  refine congrArg (fun fn : (ℕ → ℝ) → ℝ ↦ ∫ ω : ℕ → ℝ, fn ω ∂uniformSeqMeasure) (funext fun ω ↦ ?_)
  exact integral_uniformIco_sampleSimplex (hmix t _) _

end BanditEngine

/-! ### Shared Blackwell potential helpers -/

omit [Nonempty α] in
private lemma sum_posPart_mul_sub_eq_zero_b (r v : α → ℝ) :
    ∑ a, max (r a) 0 * ((∑ b, posPartSimplexNormalize r b * v b) - v a) = 0 := by
  dsimp only [posPartSimplexNormalize]
  split_ifs with hS
  · have hzero : ∀ a, max (r a) 0 = 0 := fun a ↦
      le_antisymm ((single_le_sum (fun b _ ↦ le_max_right (r b) 0) (mem_univ a)).trans_eq hS)
        (le_max_right _ _)
    simp [hzero]
  · set S := ∑ a, max (r a) 0
    have hsum1 : ∑ a, max (r a) 0 * (∑ b, max (r b) 0 / S * v b) =
        ∑ b, max (r b) 0 * v b := by
      rw [← sum_mul, mul_sum]
      exact sum_congr rfl fun b _ ↦ by
        calc S * (max (r b) 0 / S * v b)
            = S * (max (r b) 0 / S) * v b := by ring
          _ = max (r b) 0 * v b := by rw [mul_div_cancel₀ _ hS]
    simp only [mul_sub, sum_sub_distrib, hsum1, sub_self]

private lemma sq_max_add_zero_le_b (u d : ℝ) :
    max (u + d) 0 ^ 2 ≤ (max u 0 + d) ^ 2 := by
  rcases le_or_gt (u + d) 0 with hud | hud
  · rw [max_eq_right hud, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_left hud.le]
    rcases le_or_gt u 0 with hu | hu
    · rw [max_eq_right hu, zero_add]; nlinarith [hud]
    · rw [max_eq_left hu.le]

private lemma expected_le_sqrt_of_sq_le {f : (ℕ → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hint : Integrable f uniformSeqMeasure)
    (hint2 : Integrable (fun ω ↦ f ω ^ 2) uniformSeqMeasure)
    (hsq : ∫ ω, f ω ^ 2 ∂uniformSeqMeasure ≤ C) :
    ∫ ω, f ω ∂uniformSeqMeasure ≤ Real.sqrt C := by
  let m : ℝ := ∫ ω, f ω ∂uniformSeqMeasure
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂uniformSeqMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂uniformSeqMeasure =
      (∫ ω, f ω ^ 2 ∂uniformSeqMeasure) - m ^ 2 := by
    have h1 : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 :=
      funext fun _ ↦ by ring
    have hi_sub : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) uniformSeqMeasure :=
      hint2.sub (hint.const_mul _)
    rw [h1, integral_add hi_sub (integrable_const _),
      integral_sub hint2 (hint.const_mul _), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, m]; ring
  have hm_sq : m ^ 2 ≤ C := by linarith only [hnn, hexp, hsq]
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (Real.sqrt_nonneg _)
  · exact (sq_le_sq₀ hm.le (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hC])

/-! ### `11.05`: Bandit Regret Matching expected external regret -/

/-- Exploration-mixed Bandit Regret Matching update on `R : α → ℝ`. -/
noncomputable def banditRMUpdate [DecidableEq α] (γ : ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ)
    (R : α → ℝ) (I : α) : α → ℝ :=
  let x := posPartSimplexNormalize R
  let p := exploreMix γ x
  let lhat := importanceWeightedLoss p (ℓ t) I
  fun a ↦ R a + ((∑ b, x b * lhat b) - lhat a)

/-- Exploration-mixed Bandit Regret Matching strategy `p_t = (1 - γ) x_t + γ / |α|`. -/
noncomputable def banditRMMix (γ : ℝ) (_t : ℕ) (R : α → ℝ) : α → ℝ :=
  exploreMix γ (posPartSimplexNormalize R)

/-- **Bandit Regret Matching expected external regret (`11.05`, `[cesabianchi2006]`).**
On the infinite product probability space `uniformSeqMeasure`, running exploration-mixed regret
matching with importance-weighted loss estimator `importanceWeightedLoss` and exploration rate
`γ ∈ (0, 1]` against bounded losses `ℓ t a ∈ [0, B]` achieves:
1. Bochner expected regret of the unmixed iterate `x_t` bounded by `B * |α| * √(2 * T / γ)`, and
2. Bochner expected regret of the actual played bandit actions `I_t` bounded by
   `B * |α| * √(2 * T / γ) + γ * B * T`.

This formalization differs from [cesabianchi2006] Theorem 6.1 by proving the exact
Blackwell quadratic-potential bound for importance-weighted regret matching directly on
`uniformSeqMeasure` with inverse-CDF sampling. -/
@[main_result,
  cite cesabianchi2006 "Section 6.2, bandit regret matching expected external regret"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "B * |A| * sqrt(2 T / γ) + γ * B * T expected external regret")]
theorem banditRegretMatching_expected_regret_le [DecidableEq α]
    {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (_hB : 0 ≤ B)
    (ℓ : ℕ → α → ℝ) (hℓ : ∀ t a, ℓ t a ∈ Set.Icc 0 B) (T : ℕ) (a : α) :
    let R := banditState (0 : α → ℝ) (banditRMMix γ) (banditRMUpdate γ ℓ)
    let x (ω : ℕ → ℝ) (t : ℕ) := posPartSimplexNormalize (R ω t)
    let I := banditAction (0 : α → ℝ) (banditRMMix γ) (banditRMUpdate γ ℓ)
    (∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure ≤
      B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ)) ∧
    (∫ ω, ∑ t ∈ range T, (ℓ t (I ω t) - ℓ t a) ∂uniformSeqMeasure ≤
      B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) + γ * B * (T : ℝ)) := by
  intro R x I
  have hmix : ∀ t (r : α → ℝ), banditRMMix γ t r ∈ simplex α := fun _ _ ↦
    exploreMix_mem hγ0.le hγ1 (posPartSimplexNormalize_mem _)
  have hKpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpot_step : ∀ t,
      ∫ ω, (∑ c, max (R ω (t + 1) c) 0 ^ 2) ∂uniformSeqMeasure ≤
        (∫ ω, (∑ c, max (R ω t c) 0 ^ 2) ∂uniformSeqMeasure) +
          2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := fun t ↦ by
    let sqStep (r : α → ℝ) (j : α) : ℝ :=
      let xt := posPartSimplexNormalize r
      let p := exploreMix γ xt
      let lh := importanceWeightedLoss p (ℓ t) j
      ∑ c, ((∑ b, xt b * lh b) - lh c) ^ 2
    have hpt : ∀ ω, ∑ c, max (R ω (t + 1) c) 0 ^ 2 ≤
        (∑ c, max (R ω t c) 0 ^ 2) + sqStep (R ω t) (I ω t) := fun ω ↦ by
      let r := R ω t
      let xt := x ω t
      let lh := importanceWeightedLoss (exploreMix γ xt) (ℓ t) (I ω t)
      let d : α → ℝ := fun c ↦ (∑ b, xt b * lh b) - lh c
      have horth : ∑ c, max (r c) 0 * d c = 0 := sum_posPart_mul_sub_eq_zero_b r lh
      calc ∑ c, max (R ω (t + 1) c) 0 ^ 2
          = ∑ c, max (r c + d c) 0 ^ 2 := rfl
        _ ≤ ∑ c, (max (r c) 0 + d c) ^ 2 := sum_le_sum fun c _ ↦ sq_max_add_zero_le_b _ _
        _ = (∑ c, max (r c) 0 ^ 2) + 2 * (∑ c, max (r c) 0 * d c) + ∑ c, d c ^ 2 := by
              simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
        _ = (∑ c, max (r c) 0 ^ 2) + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
    have hcond_bd : ∀ r : α → ℝ,
        ∑ j : α, banditRMMix γ t r j * sqStep r j ≤
          2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := fun r ↦ by
      let xt := posPartSimplexNormalize r
      let p := exploreMix γ xt
      have hxt_mem : xt ∈ simplex α := posPartSimplexNormalize_mem r
      have hp_mem : p ∈ simplex α := hmix t r
      have hp_lb : ∀ j, γ / (Fintype.card α : ℝ) ≤ p j := fun j ↦ exploreMix_ge hγ1 hxt_mem j
      have hp_pos : ∀ j, 0 < p j := fun j ↦ lt_of_lt_of_le (div_pos hγ0 hKpos) (hp_lb j)
      have hsq_le : ∀ j, sqStep r j ≤
          (Fintype.card α : ℝ) * (xt j * (ℓ t j / p j)) ^ 2 + (ℓ t j / p j) ^ 2 := fun j ↦ by
        let lh := importanceWeightedLoss p (ℓ t) j
        have hdot : ∑ b, xt b * lh b = xt j * (ℓ t j / p j) := by
          simp only [lh, importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq, mem_univ,
            ↓reduceIte]
        have hdot_nn : 0 ≤ xt j * (ℓ t j / p j) :=
          mul_nonneg (nonneg_of_mem_simplex hxt_mem j) (div_nonneg (hℓ t j).1 (hp_pos j).le)
        have hlh_nn : ∀ c, 0 ≤ lh c := fun c ↦ by
          dsimp [lh, importanceWeightedLoss]; split_ifs
          · exact div_nonneg (hℓ t c).1 (hp_pos c).le
          · exact le_rfl
        have hsum_lh : ∑ c, lh c ^ 2 = (ℓ t j / p j) ^ 2 := by
          simp only [lh, importanceWeightedLoss, ite_pow, zero_pow two_ne_zero,
            sum_ite_eq, mem_univ, ↓reduceIte]
        calc sqStep r j
            ≤ ∑ c, ((xt j * (ℓ t j / p j)) ^ 2 + lh c ^ 2) :=
              sum_le_sum fun c _ ↦ by
                rw [hdot]; nlinarith [hdot_nn, hlh_nn c]
          _ = (Fintype.card α : ℝ) * (xt j * (ℓ t j / p j)) ^ 2 + (ℓ t j / p j) ^ 2 := by
                rw [sum_add_distrib, hsum_lh, sum_const, card_univ, nsmul_eq_mul]
      calc ∑ j : α, p j * sqStep r j
          ≤ ∑ j : α, ((Fintype.card α : ℝ) * (xt j ^ 2 * ℓ t j ^ 2 / p j) + ℓ t j ^ 2 / p j) :=
            sum_le_sum fun j _ ↦ by
              have h1 := mul_le_mul_of_nonneg_left (hsq_le j) (hp_pos j).le
              refine h1.trans_eq ?_; field_simp [(hp_pos j).ne']
        _ ≤ ∑ j : α, ((Fintype.card α : ℝ) * (xt j ^ 2 * (B ^ 2 * (Fintype.card α : ℝ) / γ)) +
              B ^ 2 * (Fintype.card α : ℝ) / γ) :=
            sum_le_sum fun j _ ↦ by
              have hℓsq : ℓ t j ^ 2 / p j ≤ B ^ 2 * (Fintype.card α : ℝ) / γ :=
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hℓ t j).1 (hℓ t j).2 2)
                  (hp_pos j).le).trans
                  ((div_le_div_of_nonneg_left (sq_nonneg B) (div_pos hγ0 hKpos) (hp_lb j)).trans_eq
                    (by field_simp [hγ0.ne', hKpos.ne']))
              have hxt_sq : xt j ^ 2 * ℓ t j ^ 2 / p j = xt j ^ 2 * (ℓ t j ^ 2 / p j) := by ring
              rw [hxt_sq]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓsq (sq_nonneg _))
                  (Nat.cast_nonneg _)) hℓsq
        _ = (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) * (∑ j, xt j ^ 2) +
              (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) := by
              rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
              ring
        _ ≤ (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) * 1 +
              (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
              calc ∑ j, xt j ^ 2 ≤ ∑ j, xt j := sum_le_sum fun j _ ↦ by
                      have := nonneg_of_mem_simplex hxt_mem j
                      have := le_one_of_mem_simplex hxt_mem j; nlinarith
                _ = 1 := sum_eq_one_of_mem_simplex hxt_mem
        _ = 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := by ring
    have hi_prev := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) t (fun r ↦ ∑ c, max (r c) 0 ^ 2)
    have hi_next := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) (t + 1) (fun r ↦ ∑ c, max (r c) 0 ^ 2)
    have hi_step := banditStep_integrable (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) t sqStep
    have hi_cond := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) t (fun r ↦ ∑ j : α, banditRMMix γ t r j * sqStep r j)
    calc ∫ ω, (∑ c, max (R ω (t + 1) c) 0 ^ 2) ∂uniformSeqMeasure
        ≤ ∫ ω, ((∑ c, max (R ω t c) 0 ^ 2) + sqStep (R ω t) (I ω t)) ∂uniformSeqMeasure :=
            integral_mono hi_next (hi_prev.add hi_step) hpt
      _ = (∫ ω, (∑ c, max (R ω t c) 0 ^ 2) ∂uniformSeqMeasure) +
            ∫ ω, sqStep (R ω t) (I ω t) ∂uniformSeqMeasure := integral_add hi_prev hi_step
      _ = (∫ ω, (∑ c, max (R ω t c) 0 ^ 2) ∂uniformSeqMeasure) +
            ∫ ω, (∑ j : α, banditRMMix γ t (R ω t) j * sqStep (R ω t) j) ∂uniformSeqMeasure := by
            rw [banditStep_integral_eq (0 : α → ℝ) (banditRMMix γ) hmix
              (banditRMUpdate γ ℓ) t sqStep]
      _ ≤ (∫ ω, (∑ c, max (R ω t c) 0 ^ 2) ∂uniformSeqMeasure) +
            2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := by
            refine add_le_add le_rfl ?_
            exact (integral_mono hi_cond (integrable_const _) fun ω ↦ hcond_bd _).trans_eq
              (by simp [integral_const, Measure.real])
  have hpot_T : ∀ N : ℕ,
      ∫ ω, (∑ c, max (R ω N c) 0 ^ 2) ∂uniformSeqMeasure ≤
        2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (N : ℝ) / γ := fun N ↦ by
    induction N with
    | zero => simp [R, banditState, banditStateHist]
    | succ t ih =>
      calc ∫ ω, (∑ c, max (R ω (t + 1) c) 0 ^ 2) ∂uniformSeqMeasure
          ≤ (∫ ω, (∑ c, max (R ω t c) 0 ^ 2) ∂uniformSeqMeasure) +
              2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := hpot_step t
        _ ≤ 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (t : ℝ) / γ +
              2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := add_le_add ih le_rfl
        _ = 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) / γ := by
              push_cast; ring
  have hR_eq : ∀ ω, R ω T a = ∑ t ∈ range T,
      ((∑ b, x ω t b * importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) b) -
        importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) a) := fun ω ↦ by
    induction T with
    | zero => simp [R, banditState, banditStateHist]
    | succ t ih => rw [sum_range_succ, ← ih]; rfl
  have hE_eq : ∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure =
      ∫ ω, R ω T a ∂uniformSeqMeasure := by
    have hi_lhs : ∀ t, Integrable (fun ω ↦ (∑ b, x ω t b * ℓ t b) - ℓ t a) uniformSeqMeasure :=
      fun t ↦ banditState_integrable_comp _ _ hmix _ t
        (fun r ↦ (∑ b, posPartSimplexNormalize r b * ℓ t b) - ℓ t a)
    have hi_rhs : ∀ t, Integrable (fun ω ↦
        (∑ b, x ω t b * importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) b) -
          importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) a) uniformSeqMeasure :=
      fun t ↦ banditStep_integrable _ _ hmix _ t fun r j ↦
        (∑ b, posPartSimplexNormalize r b *
          importanceWeightedLoss (banditRMMix γ t r) (ℓ t) j b) -
        importanceWeightedLoss (banditRMMix γ t r) (ℓ t) j a
    have hstep_eq : ∀ t,
        ∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure =
        ∫ ω, ((∑ b, x ω t b * importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) b) -
          importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) a)
          ∂uniformSeqMeasure := fun t ↦ by
      rw [banditStep_integral_eq (0 : α → ℝ) (banditRMMix γ) hmix (banditRMUpdate γ ℓ) t
        (fun r j ↦ (∑ b, posPartSimplexNormalize r b *
          importanceWeightedLoss (banditRMMix γ t r) (ℓ t) j b) -
          importanceWeightedLoss (banditRMMix γ t r) (ℓ t) j a)]
      refine congrArg (fun fn : (ℕ → ℝ) → ℝ ↦ ∫ ω, fn ω ∂uniformSeqMeasure) (funext fun ω ↦ ?_)
      let xt := posPartSimplexNormalize (R ω t)
      let p := banditRMMix γ t (R ω t)
      have hp_pos : ∀ b, 0 < p b := fun b ↦
        lt_of_lt_of_le (div_pos hγ0 hKpos) (exploreMix_ge hγ1 (posPartSimplexNormalize_mem _) b)
      have h1 : ∑ j : α, p j *
          ∑ b, xt b * importanceWeightedLoss p (ℓ t) j b = ∑ b, xt b * ℓ t b := by
        simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        simp only [importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        rw [← mul_assoc, mul_comm (p b) (xt b), mul_assoc, mul_div_cancel₀ _ (hp_pos b).ne']
      have h2 : ∑ j : α, p j * importanceWeightedLoss p (ℓ t) j a = ℓ t a := by
        simp only [importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        exact mul_div_cancel₀ _ (hp_pos a).ne'
      simp only [mul_sub, sum_sub_distrib]
      exact (congrArg₂ (· - ·) h1 h2).symm
    calc ∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure
        = ∑ t ∈ range T, ∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure :=
            integral_finsetSum _ fun t _ ↦ hi_lhs t
      _ = ∑ t ∈ range T, ∫ ω,
            ((∑ b, x ω t b * importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) b) -
              importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) a)
            ∂uniformSeqMeasure := sum_congr rfl fun t _ ↦ hstep_eq t
      _ = ∫ ω, ∑ t ∈ range T,
            ((∑ b, x ω t b * importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) b) -
              importanceWeightedLoss (banditRMMix γ t (R ω t)) (ℓ t) (I ω t) a)
            ∂uniformSeqMeasure := (integral_finsetSum _ fun t _ ↦ hi_rhs t).symm
      _ = ∫ ω, R ω T a ∂uniformSeqMeasure :=
            congrArg (fun fn ↦ ∫ ω, fn ω ∂uniformSeqMeasure) (funext fun ω ↦ (hR_eq ω).symm)
  have hx_bd : ∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure ≤
      B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) := by
    rw [hE_eq]
    have hi_R := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) T (fun r ↦ r a)
    have hi_Rp := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) T (fun r ↦ max (r a) 0)
    have hi_Rp2 := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) T (fun r ↦ max (r a) 0 ^ 2)
    have hi_sum := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
      (banditRMUpdate γ ℓ) T (fun r ↦ ∑ c, max (r c) 0 ^ 2)
    have hsq : ∫ ω, max (R ω T a) 0 ^ 2 ∂uniformSeqMeasure ≤
        2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ :=
      (integral_mono hi_Rp2 hi_sum fun ω ↦
        single_le_sum (f := fun c ↦ max (R ω T c) 0 ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_univ a)).trans (hpot_T T)
    calc ∫ ω, R ω T a ∂uniformSeqMeasure
        ≤ ∫ ω, max (R ω T a) 0 ∂uniformSeqMeasure :=
            integral_mono hi_R hi_Rp fun _ ↦ le_max_left _ 0
      _ ≤ Real.sqrt (2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ) :=
            expected_le_sqrt_of_sq_le (by positivity) hi_Rp hi_Rp2 hsq
      _ = B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) := by
            rw [show 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ =
              (B * (Fintype.card α : ℝ)) ^ 2 * (2 * (T : ℝ) / γ) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨hx_bd, ?_⟩
  have hplayed_le : ∫ ω, ∑ t ∈ range T, (ℓ t (I ω t) - ℓ t a) ∂uniformSeqMeasure ≤
      (∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure) +
        γ * B * (T : ℝ) := by
    have hi_p : ∀ t, Integrable (fun ω ↦ ℓ t (I ω t) - ℓ t a) uniformSeqMeasure :=
      fun t ↦ banditStep_integrable (0 : α → ℝ) (banditRMMix γ) hmix (banditRMUpdate γ ℓ) t
        fun _ j ↦ ℓ t j - ℓ t a
    have hi_x : ∀ t, Integrable (fun ω ↦ (∑ b, x ω t b * ℓ t b) - ℓ t a) uniformSeqMeasure :=
      fun t ↦ banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix (banditRMUpdate γ ℓ) t
        (fun r ↦ (∑ b, posPartSimplexNormalize r b * ℓ t b) - ℓ t a)
    have hround : ∀ t, ∫ ω, (ℓ t (I ω t) - ℓ t a) ∂uniformSeqMeasure ≤
        (∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure) + γ * B := fun t ↦ by
      rw [banditStep_integral_eq (0 : α → ℝ) (banditRMMix γ) hmix (banditRMUpdate γ ℓ) t
        (fun _ j ↦ ℓ t j - ℓ t a)]
      have hi_m := banditState_integrable_comp (0 : α → ℝ) (banditRMMix γ) hmix
        (banditRMUpdate γ ℓ) t (fun r ↦ ∑ j : α, banditRMMix γ t r j * (ℓ t j - ℓ t a))
      refine (integral_mono hi_m ((hi_x t).add (integrable_const (γ * B))) fun ω ↦ ?_).trans_eq ?_
      · let xt := x ω t
        let p := banditRMMix γ t (R ω t)
        have hp_mem := hmix t (R ω t)
        have h1 : ∑ j : α, p j * (ℓ t j - ℓ t a) = (∑ j, p j * ℓ t j) - ℓ t a := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul]
          rw [sum_eq_one_of_mem_simplex hp_mem, one_mul]
        have h2 : ∑ j, p j * ℓ t j =
            (1 - γ) * (∑ j, xt j * ℓ t j) + γ * ((Fintype.card α : ℝ)⁻¹ * ∑ j, ℓ t j) := by
          simp only [p, banditRMMix, exploreMix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
          congr 1; rw [div_eq_mul_inv, mul_assoc]
        have h3 : (Fintype.card α : ℝ)⁻¹ * ∑ j, ℓ t j ≤ B :=
          (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ (hℓ t j).2)
            (inv_nonneg.mpr hKpos.le)).trans_eq (by simp [hKpos.ne'])
        have h4 : 0 ≤ ∑ j, xt j * ℓ t j :=
          sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_simplex (posPartSimplexNormalize_mem _) j)
            (hℓ t j).1
        dsimp only [Pi.add_apply]
        rw [h1, h2]; linarith [mul_le_mul_of_nonneg_left h3 hγ0.le, mul_nonneg hγ0.le h4]
      · change ∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) + γ * B ∂uniformSeqMeasure = _
        rw [integral_add (hi_x t) (integrable_const _)]
        simp [integral_const, Measure.real]
    rw [integral_finsetSum _ fun t _ ↦ hi_p t, integral_finsetSum _ fun t _ ↦ hi_x t]
    calc ∑ t ∈ range T, ∫ ω, (ℓ t (I ω t) - ℓ t a) ∂uniformSeqMeasure
        ≤ ∑ t ∈ range T,
            ((∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure) + γ * B) :=
            sum_le_sum fun t _ ↦ hround t
      _ = (∑ t ∈ range T, ∫ ω, ((∑ b, x ω t b * ℓ t b) - ℓ t a) ∂uniformSeqMeasure) +
            γ * B * (T : ℝ) := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  linarith only [hplayed_le, hx_bd]

/-- **Sublinear `O(B |α|^{2/3} T^{2/3})` Bandit Regret Matching bound (`11.05`,
`[cesabianchi2006]`).** Tuning `γ = ((|α|² / T) ^ (1 / 3))` when `|α|² ≤ T` yields explicit
`O(B |α|^{2/3} T^{2/3})` expected external regret on the actual played bandit actions `I_t`. -/
@[folklore, nolint taxonomy]
theorem banditRegretMatching_sublinear_expected_regret_le [DecidableEq α]
    {B : ℝ} (hB : 0 ≤ B) (ℓ : ℕ → α → ℝ) (hℓ : ∀ t a, ℓ t a ∈ Set.Icc 0 B)
    {T : ℕ} (hT : (Fintype.card α) ^ 2 ≤ T) (a : α) :
    let γ : ℝ := ((Fintype.card α : ℝ) ^ 2 / (T : ℝ)) ^ ((1 : ℝ) / 3)
    let I := banditAction (0 : α → ℝ) (banditRMMix γ) (banditRMUpdate γ ℓ)
    ∫ ω, ∑ t ∈ range T, (ℓ t (I ω t) - ℓ t a) ∂uniformSeqMeasure ≤
      (Real.sqrt 2 + 1) * B * (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  intro γ I
  have hKpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hTpos : (0 : ℝ) < T := by
    have hT_nat : 0 < T := lt_of_lt_of_le (pow_pos Fintype.card_pos 2) hT
    exact_mod_cast hT_nat
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos (div_pos (by positivity) hTpos) _
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
    rw [div_le_one hTpos]; exact_mod_cast hT
  have hbase := (banditRegretMatching_expected_regret_le hγ0 hγ1 hB ℓ hℓ T a).2
  have hterm1 : (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) =
      Real.sqrt 2 * (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show 2 * (T : ℝ) / γ = 2 * ((T : ℝ) / γ) by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt ((T : ℝ) / γ) = ((T : ℝ) / γ) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _]
    have hpow : (Fintype.card α : ℝ) * ((T : ℝ) / γ) ^ ((1 : ℝ) / 2) =
        (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [γ]
      rw [Real.div_rpow (by positivity) hTpos.le,
        ← Real.rpow_natCast (Fintype.card α : ℝ) 2, ← Real.rpow_mul hKpos.le,
        show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num,
        div_div_eq_mul_div,
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hTpos.le (by positivity),
        ← Real.rpow_mul hTpos.le, ← Real.rpow_mul hKpos.le,
        show (1 : ℝ) / 3 * (1 / 2) = 1 / 6 by norm_num,
        show (2 : ℝ) / 3 * (1 / 2) = 1 / 3 by norm_num]
      calc (Fintype.card α : ℝ) *
              ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 6) /
                (Fintype.card α : ℝ) ^ ((1 : ℝ) / 3))
          = ((Fintype.card α : ℝ) ^ (1 : ℝ) / (Fintype.card α : ℝ) ^ ((1 : ℝ) / 3)) *
              ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 6)) := by
              rw [Real.rpow_one]; ring
        _ = (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_sub hKpos, ← Real.rpow_add hTpos]; norm_num
    rw [show (Fintype.card α : ℝ) * (Real.sqrt 2 * ((T : ℝ) / γ) ^ ((1 : ℝ) / 2)) =
      Real.sqrt 2 * ((Fintype.card α : ℝ) * ((T : ℝ) / γ) ^ ((1 : ℝ) / 2)) by ring, hpow]; ring
  have hterm2 : γ * (T : ℝ) = (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [γ]
    rw [Real.div_rpow (by positivity) hTpos.le,
      ← Real.rpow_natCast (Fintype.card α : ℝ) 2, ← Real.rpow_mul hKpos.le,
      show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num,
      div_mul_eq_mul_div,
      show (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 3) =
        (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) *
          ((T : ℝ) ^ (1 : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 3)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hTpos]; norm_num
  refine hbase.trans_eq ?_
  calc B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) + γ * B * (T : ℝ)
      = B * ((Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ)) + B * (γ * (T : ℝ)) := by ring
    _ = B * (Real.sqrt 2 * (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) +
          B * ((Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [hterm1, hterm2]
    _ = (Real.sqrt 2 + 1) * B * (Fintype.card α : ℝ) ^ ((2 : ℝ) / 3) *
          (T : ℝ) ^ ((2 : ℝ) / 3) := by ring

/-! ### `11.08`: Bandit Hart–Mas-Colell internal and swap regret -/

private lemma hmc_orthogonality_b [DecidableEq α] (R : α → α → ℝ) (v : α → ℝ) :
    let x := stationarySimplex (hartMasColellRowKernel R)
    ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * (v i - v j)) = 0 := by
  intro x
  let μ := (∑ p : α × α, max (R p.1 p.2) 0) + 1
  have hμ_pos : 0 < μ := by
    have : 0 ≤ ∑ p : α × α, max (R p.1 p.2) 0 := sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hbal : ∀ j : α, ∑ i : α, x i * max (R i j) 0 = x j * ∑ k : α, max (R j k) 0 := by
    intro j
    have hstat := stationarySimplex_eq (hartMasColellRowKernel R) (hartMasColellRowKernel_mem R) j
    change ∑ i : α, x i * (if j = i then 1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ
      else max (R i j) 0 / μ) = x j at hstat
    have hrew : ∑ i : α, x i * (if j = i then 1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ
          else max (R i j) 0 / μ) =
        x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
          ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) := by
      rw [← add_sum_erase _ _ (mem_univ j)]; simp only [↓reduceIte]
      congr 1; exact sum_congr rfl fun i hi ↦ by simp [(ne_of_mem_erase hi).symm]
    rw [hrew] at hstat
    have hmul := congr_arg (fun z ↦ (z - x j) * μ) hstat
    have hcancel : (x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
          ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) - x j) * μ =
        (∑ i ∈ univ.erase j, x i * max (R i j) 0) -
          x j * ∑ k ∈ univ.erase j, max (R j k) 0 := by
      have h1 : x j * (∑ k ∈ univ.erase j, max (R j k) 0) / μ * μ =
          x j * ∑ k ∈ univ.erase j, max (R j k) 0 := div_mul_cancel₀ _ hμ_pos.ne'
      have h2 : ∑ i ∈ univ.erase j, x i * max (R i j) 0 / μ * μ =
          ∑ i ∈ univ.erase j, x i * max (R i j) 0 :=
        sum_congr rfl fun _ _ ↦ div_mul_cancel₀ _ hμ_pos.ne'
      calc (x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
              ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) - x j) * μ
          = (-(x j * (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
              ∑ i ∈ univ.erase j, x i * max (R i j) 0 / μ) * μ := by
                simp_rw [← mul_div_assoc]; ring
        _ = _ := by rw [add_mul, neg_mul, sum_mul, h1, h2]; ring
    simp only [sub_self, zero_mul] at hmul; rw [hcancel] at hmul
    have hadd := congr_arg (fun z ↦ z + x j * max (R j j) 0) (sub_eq_zero.mp hmul)
    have hl : (∑ i ∈ univ.erase j, x i * max (R i j) 0) + x j * max (R j j) 0 =
        ∑ i : α, x i * max (R i j) 0 := by
      rw [add_comm, add_sum_erase univ (fun i ↦ x i * max (R i j) 0) (mem_univ j)]
    have hr : (x j * ∑ k ∈ univ.erase j, max (R j k) 0) + x j * max (R j j) 0 =
        x j * ∑ k : α, max (R j k) 0 := by
      rw [← mul_add, add_comm (∑ k ∈ univ.erase j, _),
        add_sum_erase univ (fun k ↦ max (R j k) 0) (mem_univ j)]
    rwa [hl, hr] at hadd
  have h1 : ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * v i) =
      ∑ i : α, (x i * ∑ j : α, max (R i j) 0) * v i :=
    sum_congr rfl fun i _ ↦ by rw [← sum_mul]; ring
  have h2 : ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * v j) =
      ∑ j : α, (x j * ∑ k : α, max (R j k) 0) * v j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hbal j, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_sub, sum_sub_distrib, h1, h2, sub_self]

/-- Importance-weighted Bandit Hart–Mas-Colell pairwise regret update. -/
noncomputable def banditHMCUpdate [DecidableEq α] (γ : ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ)
    (R : α → α → ℝ) (I : α) : α → α → ℝ :=
  let x := stationarySimplex (hartMasColellRowKernel R)
  let p := exploreMix γ x
  let lhat := importanceWeightedLoss p (ℓ t) I
  fun i j ↦ R i j + x i * (lhat i - lhat j)

/-- Exploration-mixed Bandit Hart–Mas-Colell strategy `p_t = (1 - γ) x_t + γ / |α|`. -/
noncomputable def banditHMCMix [DecidableEq α] (γ : ℝ) (_t : ℕ) (R : α → α → ℝ) : α → ℝ :=
  exploreMix γ (stationarySimplex (hartMasColellRowKernel R))

/-- **Bandit Hart–Mas-Colell internal and swap regret (`11.08`, `[hart2000]`,
`[cesabianchi2006]`).**
On the infinite product probability space `uniformSeqMeasure`, running the importance-weighted
Hart–Mas-Colell pairwise regret-matching procedure with exploration rate `γ ∈ (0, 1]` against
bounded losses `ℓ t a ∈ [0, B]` achieves:
1. Bochner expected pairwise internal regret of `x_t` bounded by `B * |α| * √(2 * T / γ)`,
2. Bochner expected swap regret of `x_t` bounded by `B * |α| * √(2 * |α| * T / γ)`, and
3. Bochner expected swap regret of the actual played bandit actions `I_t` bounded by
   `B * |α| * √(2 * |α| * T / γ) + 2 * γ * B * T`.

This formalization differs from [hart2000] Theorem A and [cesabianchi2006] Chapter 7 by
constructing the bandit importance-weighted Hart–Mas-Colell dynamics directly on
`uniformSeqMeasure` with exact inverse-CDF sampling and finite-history measurability. -/
@[main_result,
  cite cesabianchi2006 "Chapter 7, bandit internal and swap regret minimization"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "B |A| sqrt(2 T / γ) internal; B |A| sqrt(2 |A| T / γ) + 2 γ B T swap regret")]
theorem banditHartMasColell_expected_internal_and_swap_regret_le [DecidableEq α]
    {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (_hB : 0 ≤ B)
    (ℓ : ℕ → α → ℝ) (hℓ : ∀ t a, ℓ t a ∈ Set.Icc 0 B) (T : ℕ) :
    let R := banditState (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) (banditHMCUpdate γ ℓ)
    let x (ω : ℕ → ℝ) (t : ℕ) := stationarySimplex (hartMasColellRowKernel (R ω t))
    let I := banditAction (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) (banditHMCUpdate γ ℓ)
    (∀ i j : α,
      ∫ ω, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure ≤
        B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ)) ∧
    (∀ φ : α → α,
      ∫ ω, ∑ t ∈ range T, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure ≤
        B * (Fintype.card α : ℝ) * Real.sqrt (2 * (Fintype.card α : ℝ) * (T : ℝ) / γ)) ∧
    (∀ φ : α → α,
      ∫ ω, ∑ t ∈ range T, (ℓ t (I ω t) - ℓ t (φ (I ω t))) ∂uniformSeqMeasure ≤
        B * (Fintype.card α : ℝ) * Real.sqrt (2 * (Fintype.card α : ℝ) * (T : ℝ) / γ) +
          2 * γ * B * (T : ℝ)) := by
  intro R x I
  have hmix : ∀ t (r : α → α → ℝ), banditHMCMix γ t r ∈ simplex α := fun _ _ ↦
    exploreMix_mem hγ0.le hγ1 (stationarySimplex_mem _)
  have hKpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpot_step : ∀ t,
      ∫ ω, (∑ p : α × α, max (R ω (t + 1) p.1 p.2) 0 ^ 2) ∂uniformSeqMeasure ≤
        (∫ ω, (∑ p : α × α, max (R ω t p.1 p.2) 0 ^ 2) ∂uniformSeqMeasure) +
          2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := fun t ↦ by
    let sqStep (r : α → α → ℝ) (k : α) : ℝ :=
      let xt := stationarySimplex (hartMasColellRowKernel r)
      let p := exploreMix γ xt
      let lh := importanceWeightedLoss p (ℓ t) k
      ∑ q : α × α, (xt q.1 * (lh q.1 - lh q.2)) ^ 2
    have hpt : ∀ ω, ∑ q : α × α, max (R ω (t + 1) q.1 q.2) 0 ^ 2 ≤
        (∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) + sqStep (R ω t) (I ω t) := fun ω ↦ by
      let r := R ω t
      let xt := x ω t
      let lh := importanceWeightedLoss (exploreMix γ xt) (ℓ t) (I ω t)
      let d : α × α → ℝ := fun q ↦ xt q.1 * (lh q.1 - lh q.2)
      have horth : ∑ q : α × α, max (r q.1 q.2) 0 * d q = 0 := by
        rw [Fintype.sum_prod_type]; exact hmc_orthogonality_b r lh
      calc ∑ q : α × α, max (R ω (t + 1) q.1 q.2) 0 ^ 2
          = ∑ q : α × α, max (r q.1 q.2 + d q) 0 ^ 2 := rfl
        _ ≤ ∑ q : α × α, (max (r q.1 q.2) 0 + d q) ^ 2 :=
              sum_le_sum fun _ _ ↦ sq_max_add_zero_le_b _ _
        _ = (∑ q : α × α, max (r q.1 q.2) 0 ^ 2) +
              2 * (∑ q : α × α, max (r q.1 q.2) 0 * d q) + ∑ q : α × α, d q ^ 2 := by
              simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
        _ = (∑ q : α × α, max (r q.1 q.2) 0 ^ 2) + ∑ q : α × α, d q ^ 2 := by
              rw [horth, mul_zero, add_zero]
    have hcond_bd : ∀ r : α → α → ℝ,
        ∑ k : α, banditHMCMix γ t r k * sqStep r k ≤
          2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := fun r ↦ by
      let xt := stationarySimplex (hartMasColellRowKernel r)
      let p := exploreMix γ xt
      have hxt_mem : xt ∈ simplex α := stationarySimplex_mem _
      have hp_lb : ∀ k, γ / (Fintype.card α : ℝ) ≤ p k := fun k ↦ exploreMix_ge hγ1 hxt_mem k
      have hp_pos : ∀ k, 0 < p k := fun k ↦ lt_of_lt_of_le (div_pos hγ0 hKpos) (hp_lb k)
      have hxt_sq_sum : ∑ i : α, xt i ^ 2 ≤ 1 := by
        calc ∑ i : α, xt i ^ 2 ≤ ∑ i : α, xt i := sum_le_sum fun i _ ↦ by
                have := nonneg_of_mem_simplex hxt_mem i
                have := le_one_of_mem_simplex hxt_mem i; nlinarith
          _ = 1 := sum_eq_one_of_mem_simplex hxt_mem
      have hsq_le : ∀ k, sqStep r k ≤
          (Fintype.card α : ℝ) * (xt k ^ 2 * (ℓ t k / p k) ^ 2) + (ℓ t k / p k) ^ 2 := fun k ↦ by
        let lh := importanceWeightedLoss p (ℓ t) k
        have hlh_nn : ∀ i, 0 ≤ lh i := fun i ↦ by
          dsimp [lh, importanceWeightedLoss]; split_ifs
          · exact div_nonneg (hℓ t i).1 (hp_pos i).le
          · exact le_rfl
        have hsum_lh : ∑ i, lh i ^ 2 = (ℓ t k / p k) ^ 2 := by
          simp only [lh, importanceWeightedLoss, ite_pow, zero_pow two_ne_zero,
            sum_ite_eq, mem_univ, ↓reduceIte]
        have hsum_xlh : ∑ i, xt i ^ 2 * lh i ^ 2 = xt k ^ 2 * (ℓ t k / p k) ^ 2 := by
          simp only [lh, importanceWeightedLoss, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero,
            sum_ite_eq, mem_univ, ↓reduceIte]
        rw [show sqStep r k = ∑ i : α, ∑ j : α, xt i ^ 2 * (lh i - lh j) ^ 2 by
          dsimp [sqStep]; rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_pow _ _ 2]
        calc ∑ i : α, ∑ j : α, xt i ^ 2 * (lh i - lh j) ^ 2
            ≤ ∑ i : α, ∑ j : α, xt i ^ 2 * (lh i ^ 2 + lh j ^ 2) :=
              sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (by nlinarith [hlh_nn i, hlh_nn j]) (sq_nonneg _)
          _ = (Fintype.card α : ℝ) * (∑ i, xt i ^ 2 * lh i ^ 2) +
                (∑ i, xt i ^ 2) * (∑ j, lh j ^ 2) := by
              simp_rw [mul_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
                ← sum_mul]
          _ ≤ (Fintype.card α : ℝ) * (xt k ^ 2 * (ℓ t k / p k) ^ 2) +
                1 * (ℓ t k / p k) ^ 2 := by
              rw [hsum_xlh, hsum_lh]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hxt_sq_sum (sq_nonneg _))
          _ = (Fintype.card α : ℝ) * (xt k ^ 2 * (ℓ t k / p k) ^ 2) + (ℓ t k / p k) ^ 2 := by
              rw [one_mul]
      calc ∑ k : α, p k * sqStep r k
          ≤ ∑ k : α, ((Fintype.card α : ℝ) * (xt k ^ 2 * (ℓ t k ^ 2 / p k)) +
              ℓ t k ^ 2 / p k) :=
            sum_le_sum fun k _ ↦
              (mul_le_mul_of_nonneg_left (hsq_le k) (hp_pos k).le).trans_eq
                (by field_simp [(hp_pos k).ne'])
        _ ≤ ∑ k : α, ((Fintype.card α : ℝ) * (xt k ^ 2 * (B ^ 2 * (Fintype.card α : ℝ) / γ)) +
              B ^ 2 * (Fintype.card α : ℝ) / γ) :=
            sum_le_sum fun k _ ↦ by
              have hℓsq : ℓ t k ^ 2 / p k ≤ B ^ 2 * (Fintype.card α : ℝ) / γ :=
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hℓ t k).1 (hℓ t k).2 2)
                  (hp_pos k).le).trans
                  ((div_le_div_of_nonneg_left (sq_nonneg B) (div_pos hγ0 hKpos) (hp_lb k)).trans_eq
                    (by field_simp [hγ0.ne', hKpos.ne']))
              exact add_le_add
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓsq (sq_nonneg _))
                  (Nat.cast_nonneg _)) hℓsq
        _ = (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) * (∑ k, xt k ^ 2) +
              (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) := by
              rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]; ring
        _ ≤ (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) * 1 +
              (Fintype.card α : ℝ) * (B ^ 2 * (Fintype.card α : ℝ) / γ) :=
              add_le_add (mul_le_mul_of_nonneg_left hxt_sq_sum (by positivity)) le_rfl
        _ = 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := by ring
    have hi_prev := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t (fun r ↦ ∑ q : α × α, max (r q.1 q.2) 0 ^ 2)
    have hi_next := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) (t + 1) (fun r ↦ ∑ q : α × α, max (r q.1 q.2) 0 ^ 2)
    have hi_step := banditStep_integrable (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t sqStep
    have hi_cond := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t (fun r ↦ ∑ k : α, banditHMCMix γ t r k * sqStep r k)
    calc ∫ ω, (∑ q : α × α, max (R ω (t + 1) q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure
        ≤ ∫ ω, ((∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) + sqStep (R ω t) (I ω t))
            ∂uniformSeqMeasure := integral_mono hi_next (hi_prev.add hi_step) hpt
      _ = (∫ ω, (∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure) +
            ∫ ω, sqStep (R ω t) (I ω t) ∂uniformSeqMeasure := integral_add hi_prev hi_step
      _ = (∫ ω, (∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure) +
            ∫ ω, (∑ k : α, banditHMCMix γ t (R ω t) k * sqStep (R ω t) k) ∂uniformSeqMeasure := by
            rw [banditStep_integral_eq (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
              (banditHMCUpdate γ ℓ) t sqStep]
      _ ≤ (∫ ω, (∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure) +
            2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ :=
            add_le_add le_rfl ((integral_mono hi_cond (integrable_const _) fun ω ↦
              hcond_bd _).trans_eq (by simp [integral_const, Measure.real]))
  have hpot_T : ∀ N : ℕ,
      ∫ ω, (∑ q : α × α, max (R ω N q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure ≤
        2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (N : ℝ) / γ := fun N ↦ by
    induction N with
    | zero => simp [R, banditState, banditStateHist]
    | succ t ih =>
      calc ∫ ω, (∑ q : α × α, max (R ω (t + 1) q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure
          ≤ (∫ ω, (∑ q : α × α, max (R ω t q.1 q.2) 0 ^ 2) ∂uniformSeqMeasure) +
              2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := hpot_step t
        _ ≤ 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (t : ℝ) / γ +
              2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 / γ := add_le_add ih le_rfl
        _ = 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) / γ := by
              push_cast; ring
  have hR_eq : ∀ ω (i j : α), R ω T i j = ∑ t ∈ range T,
      x ω t i * (importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) i -
        importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) j) := fun ω i j ↦ by
    induction T with
    | zero => simp [R, banditState, banditStateHist]
    | succ t ih => rw [sum_range_succ, ← ih]; rfl
  have hE_int : ∀ i j : α,
      ∫ ω, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure =
        ∫ ω, R ω T i j ∂uniformSeqMeasure := fun i j ↦ by
    have hi_l : ∀ t, Integrable (fun ω ↦ x ω t i * (ℓ t i - ℓ t j)) uniformSeqMeasure :=
      fun t ↦ banditState_integrable_comp _ _ hmix _ t
        (fun r ↦ stationarySimplex (hartMasColellRowKernel r) i * (ℓ t i - ℓ t j))
    have hi_r : ∀ t, Integrable (fun ω ↦
        x ω t i * (importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) i -
          importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) j))
        uniformSeqMeasure :=
      fun t ↦ banditStep_integrable _ _ hmix _ t fun r k ↦
        stationarySimplex (hartMasColellRowKernel r) i *
          (importanceWeightedLoss (banditHMCMix γ t r) (ℓ t) k i -
            importanceWeightedLoss (banditHMCMix γ t r) (ℓ t) k j)
    have hstep_eq : ∀ t,
        ∫ ω, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure =
        ∫ ω, x ω t i * (importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) i -
          importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) j)
          ∂uniformSeqMeasure := fun t ↦ by
      rw [banditStep_integral_eq (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix (banditHMCUpdate γ ℓ) t
        (fun r k ↦ stationarySimplex (hartMasColellRowKernel r) i *
          (importanceWeightedLoss (banditHMCMix γ t r) (ℓ t) k i -
            importanceWeightedLoss (banditHMCMix γ t r) (ℓ t) k j))]
      refine congrArg (fun fn : (ℕ → ℝ) → ℝ ↦ ∫ ω, fn ω ∂uniformSeqMeasure) (funext fun ω ↦ ?_)
      let p := banditHMCMix γ t (R ω t)
      have hp_pos : ∀ a, 0 < p a := fun a ↦
        lt_of_lt_of_le (div_pos hγ0 hKpos) (exploreMix_ge hγ1 (stationarySimplex_mem _) a)
      have hunb : ∀ a, ∑ k : α, p k * importanceWeightedLoss p (ℓ t) k a = ℓ t a := fun a ↦ by
        simp only [importanceWeightedLoss, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        exact mul_div_cancel₀ _ (hp_pos a).ne'
      calc x ω t i * (ℓ t i - ℓ t j)
          = x ω t i * ((∑ k : α, p k * importanceWeightedLoss p (ℓ t) k i) -
              (∑ k : α, p k * importanceWeightedLoss p (ℓ t) k j)) := by rw [hunb i, hunb j]
        _ = ∑ k : α, p k * (x ω t i * (importanceWeightedLoss p (ℓ t) k i -
              importanceWeightedLoss p (ℓ t) k j)) := by
            rw [← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun k _ ↦ by ring
    calc ∫ ω, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure
        = ∑ t ∈ range T, ∫ ω, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure :=
            integral_finsetSum _ fun t _ ↦ hi_l t
      _ = ∑ t ∈ range T, ∫ ω,
            x ω t i * (importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) i -
              importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) j)
            ∂uniformSeqMeasure := sum_congr rfl fun t _ ↦ hstep_eq t
      _ = ∫ ω, ∑ t ∈ range T,
            x ω t i * (importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) i -
              importanceWeightedLoss (banditHMCMix γ t (R ω t)) (ℓ t) (I ω t) j)
            ∂uniformSeqMeasure := (integral_finsetSum _ fun t _ ↦ hi_r t).symm
      _ = ∫ ω, R ω T i j ∂uniformSeqMeasure :=
            congrArg (fun fn ↦ ∫ ω, fn ω ∂uniformSeqMeasure) (funext fun ω ↦ (hR_eq ω i j).symm)
  have hint_bd : ∀ i j : α,
      ∫ ω, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t j) ∂uniformSeqMeasure ≤
        B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) := fun i j ↦ by
    rw [hE_int i j]
    have hi_R := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) T (fun r ↦ r i j)
    have hi_Rp := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) T (fun r ↦ max (r i j) 0)
    have hi_Rp2 := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) T (fun r ↦ max (r i j) 0 ^ 2)
    have hi_sum := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) T (fun r ↦ ∑ q : α × α, max (r q.1 q.2) 0 ^ 2)
    have hsq : ∫ ω, max (R ω T i j) 0 ^ 2 ∂uniformSeqMeasure ≤
        2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ :=
      (integral_mono hi_Rp2 hi_sum fun ω ↦
        single_le_sum (f := fun q : α × α ↦ max (R ω T q.1 q.2) 0 ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ (i, j))).trans (hpot_T T)
    calc ∫ ω, R ω T i j ∂uniformSeqMeasure
        ≤ ∫ ω, max (R ω T i j) 0 ∂uniformSeqMeasure :=
            integral_mono hi_R hi_Rp fun _ ↦ le_max_left _ 0
      _ ≤ Real.sqrt (2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ) :=
            expected_le_sqrt_of_sq_le (by positivity) hi_Rp hi_Rp2 hsq
      _ = B * (Fintype.card α : ℝ) * Real.sqrt (2 * (T : ℝ) / γ) := by
            rw [show 2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ =
              (B * (Fintype.card α : ℝ)) ^ 2 * (2 * (T : ℝ) / γ) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hswap_x : ∀ φ : α → α,
      ∫ ω, ∑ t ∈ range T, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure ≤
        B * (Fintype.card α : ℝ) * Real.sqrt (2 * (Fintype.card α : ℝ) * (T : ℝ) / γ) :=
    fun φ ↦ by
      have hi_ij : ∀ i, Integrable (fun ω ↦ ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t (φ i)))
          uniformSeqMeasure := fun i ↦
        integrable_finsetSum _ fun t _ ↦
          banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
            (banditHMCUpdate γ ℓ) t
            (fun r ↦ stationarySimplex (hartMasColellRowKernel r) i * (ℓ t i - ℓ t (φ i)))
      have hi_sumP := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
        (banditHMCUpdate γ ℓ) T (fun r ↦ ∑ i : α, max (r i (φ i)) 0)
      have hi_sumP2 := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
        (banditHMCUpdate γ ℓ) T (fun r ↦ (∑ i : α, max (r i (φ i)) 0) ^ 2)
      have hi_tot := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
        (banditHMCUpdate γ ℓ) T (fun r ↦ ∑ q : α × α, max (r q.1 q.2) 0 ^ 2)
      have hreord : ∫ ω, ∑ t ∈ range T, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i))
            ∂uniformSeqMeasure = ∑ i : α, ∫ ω, R ω T i (φ i) ∂uniformSeqMeasure := by
        calc ∫ ω, ∑ t ∈ range T, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure
            = ∫ ω, ∑ i : α, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure :=
                congrArg (fun fn ↦ ∫ ω, fn ω ∂uniformSeqMeasure) (funext fun _ ↦ sum_comm)
          _ = ∑ i : α, ∫ ω, ∑ t ∈ range T, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure :=
                integral_finsetSum _ fun i _ ↦ hi_ij i
          _ = ∑ i : α, ∫ ω, R ω T i (φ i) ∂uniformSeqMeasure :=
                sum_congr rfl fun i _ ↦ hE_int i (φ i)
      have hcs_pt : ∀ r : α → α → ℝ,
          (∑ i : α, max (r i (φ i)) 0) ^ 2 ≤
            (Fintype.card α : ℝ) * ∑ q : α × α, max (r q.1 q.2) 0 ^ 2 := fun r ↦ by
        have h1 : (∑ i : α, max (r i (φ i)) 0) ^ 2 ≤
            (Fintype.card α : ℝ) * ∑ i : α, max (r i (φ i)) 0 ^ 2 := by
          have hdouble : 2 * (∑ i : α, max (r i (φ i)) 0) ^ 2 ≤
              2 * ((Fintype.card α : ℝ) * ∑ i : α, max (r i (φ i)) 0 ^ 2) := by
            calc 2 * (∑ i : α, max (r i (φ i)) 0) ^ 2
                = ∑ i : α, ∑ j : α, 2 * (max (r i (φ i)) 0 * max (r j (φ j)) 0) := by
                  rw [sq, sum_mul, mul_sum]; simp_rw [mul_sum]
              _ ≤ ∑ i : α, ∑ j : α, (max (r i (φ i)) 0 ^ 2 + max (r j (φ j)) 0 ^ 2) :=
                  sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
                    nlinarith [sq_nonneg (max (r i (φ i)) 0 - max (r j (φ j)) 0)]
              _ = 2 * ((Fintype.card α : ℝ) * ∑ i : α, max (r i (φ i)) 0 ^ 2) := by
                  simp_rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
                  ring
          linarith
        have h2 : ∑ i : α, max (r i (φ i)) 0 ^ 2 ≤ ∑ q : α × α, max (r q.1 q.2) 0 ^ 2 := by
          rw [Fintype.sum_prod_type]
          exact sum_le_sum fun i _ ↦
            single_le_sum (f := fun j ↦ max (r i j) 0 ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ _)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      have hsq : ∫ ω, (∑ i : α, max (R ω T i (φ i)) 0) ^ 2 ∂uniformSeqMeasure ≤
          (Fintype.card α : ℝ) * (2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ) :=
        ((integral_mono hi_sumP2 (hi_tot.const_mul _) fun ω ↦ hcs_pt _).trans_eq
          (integral_const_mul _ _)).trans
          (mul_le_mul_of_nonneg_left (hpot_T T) (Nat.cast_nonneg _))
      rw [hreord]
      have hsumR_le : ∑ i : α, ∫ ω, R ω T i (φ i) ∂uniformSeqMeasure ≤
          ∫ ω, ∑ i : α, max (R ω T i (φ i)) 0 ∂uniformSeqMeasure := by
        rw [integral_finsetSum _ fun i _ ↦
          banditState_integrable_comp _ _ hmix _ T (fun r ↦ max (r i (φ i)) 0)]
        exact sum_le_sum fun i _ ↦
          integral_mono (banditState_integrable_comp _ _ hmix _ T (fun r ↦ r i (φ i)))
            (banditState_integrable_comp _ _ hmix _ T (fun r ↦ max (r i (φ i)) 0))
            fun _ ↦ le_max_left _ 0
      calc ∑ i : α, ∫ ω, R ω T i (φ i) ∂uniformSeqMeasure
          ≤ ∫ ω, ∑ i : α, max (R ω T i (φ i)) 0 ∂uniformSeqMeasure := hsumR_le
        _ ≤ Real.sqrt ((Fintype.card α : ℝ) *
              (2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ)) :=
              expected_le_sqrt_of_sq_le (by positivity) hi_sumP hi_sumP2 hsq
        _ = B * (Fintype.card α : ℝ) * Real.sqrt (2 * (Fintype.card α : ℝ) * (T : ℝ) / γ) := by
              rw [show (Fintype.card α : ℝ) * (2 * B ^ 2 * (Fintype.card α : ℝ) ^ 2 * (T : ℝ) / γ) =
                (B * (Fintype.card α : ℝ)) ^ 2 * (2 * (Fintype.card α : ℝ) * (T : ℝ) / γ) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨hint_bd, hswap_x, fun φ ↦ ?_⟩
  have hi_p : ∀ t, Integrable (fun ω ↦ ℓ t (I ω t) - ℓ t (φ (I ω t))) uniformSeqMeasure :=
    fun t ↦ banditStep_integrable (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t fun _ k ↦ ℓ t k - ℓ t (φ k)
  have hi_x : ∀ t, Integrable (fun ω ↦ ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i))) uniformSeqMeasure :=
    fun t ↦ banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t
      (fun r ↦ ∑ i : α, stationarySimplex (hartMasColellRowKernel r) i * (ℓ t i - ℓ t (φ i)))
  have hround : ∀ t, ∫ ω, (ℓ t (I ω t) - ℓ t (φ (I ω t))) ∂uniformSeqMeasure ≤
      (∫ ω, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure) + 2 * γ * B := fun t ↦ by
    rw [banditStep_integral_eq (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix (banditHMCUpdate γ ℓ) t
      (fun _ k ↦ ℓ t k - ℓ t (φ k))]
    have hi_m := banditState_integrable_comp (fun _ _ ↦ (0 : ℝ)) (banditHMCMix γ) hmix
      (banditHMCUpdate γ ℓ) t (fun r ↦ ∑ k : α, banditHMCMix γ t r k * (ℓ t k - ℓ t (φ k)))
    refine (integral_mono hi_m ((hi_x t).add (integrable_const (2 * γ * B))) fun ω ↦ ?_).trans_eq ?_
    · have heq : ∑ k : α, banditHMCMix γ t (R ω t) k * (ℓ t k - ℓ t (φ k)) =
          (1 - γ) * (∑ i, x ω t i * (ℓ t i - ℓ t (φ i))) +
            γ * ((Fintype.card α : ℝ)⁻¹ * ∑ i, (ℓ t i - ℓ t (φ i))) := by
        simp only [banditHMCMix, exploreMix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
        congr 1; rw [div_eq_mul_inv, mul_assoc]
      have h1 : (Fintype.card α : ℝ)⁻¹ * ∑ i, (ℓ t i - ℓ t (φ i)) ≤ B :=
        (mul_le_mul_of_nonneg_left
          (sum_le_sum (f := fun i ↦ ℓ t i - ℓ t (φ i)) (g := fun _ ↦ B) fun i _ ↦ by
            linarith [(hℓ t i).2, (hℓ t (φ i)).1])
          (inv_nonneg.mpr hKpos.le)).trans_eq (by
            rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hKpos.ne', one_mul])
      have h2 : -B ≤ ∑ i, x ω t i * (ℓ t i - ℓ t (φ i)) := by
        calc -B = ∑ i, x ω t i * (-B) := by
              rw [← sum_mul, sum_eq_one_of_mem_simplex (stationarySimplex_mem _), one_mul]
          _ ≤ ∑ i, x ω t i * (ℓ t i - ℓ t (φ i)) := sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (by linarith [(hℓ t i).1, (hℓ t (φ i)).2])
                (nonneg_of_mem_simplex (stationarySimplex_mem _) i)
      dsimp only [Pi.add_apply]
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left h1 hγ0.le,
        mul_nonneg hγ0.le (show 0 ≤ B + ∑ i, x ω t i * (ℓ t i - ℓ t (φ i)) by linarith)]
    · change ∫ ω, (∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i))) + 2 * γ * B ∂uniformSeqMeasure = _
      rw [integral_add (hi_x t) (integrable_const _)]
      simp [integral_const, Measure.real]
  rw [integral_finsetSum _ fun t _ ↦ hi_p t]
  have hsum_le : ∑ t ∈ range T, ∫ ω, (ℓ t (I ω t) - ℓ t (φ (I ω t))) ∂uniformSeqMeasure ≤
      (∑ t ∈ range T, ∫ ω, ∑ i : α, x ω t i * (ℓ t i - ℓ t (φ i)) ∂uniformSeqMeasure) +
        2 * γ * B * (T : ℝ) :=
    (sum_le_sum fun t _ ↦ hround t).trans_eq (by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring)
  rw [← integral_finsetSum _ fun t _ ↦ hi_x t] at hsum_le
  exact hsum_le.trans (add_le_add (hswap_x φ) le_rfl)

end BanditMixAndEstimator

end OptimizationDynamics.Game
