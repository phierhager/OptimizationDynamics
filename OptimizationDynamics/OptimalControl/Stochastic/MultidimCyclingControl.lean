/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimRelaxedAvg
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz

/-! # Predictable Cycling Strict Controls (`16.07`)

Given a uniform grid `t_k = k * T / N`, a finite set of actions `pts : Fin p → U` in `U_set`, and
`ℱ_{t_k}`-measurable simplex weights `w i k ω`, this module constructs a strongly predictable
piecewise-constant strict control `cyclingControl` taking values in `{pts i} ⊆ U_set` that spends
time `Δ * w i k ω` at action `pts i` on every cell `(t_k, t_{k+1}]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section CyclingControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U]

/-- Cumulative weight strictly before action index `i` in cell `k`. -/
def simplexCum {p N : ℕ} (w : Fin p → Fin N → Ω → ℝ) (k : Fin N) (i : Fin p) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i), w j k ω

/-- Predictable sub-subinterval `I_{k,i}(ω) ⊆ (k Δ, (k+1) Δ]` where the cycling control applies
action `pts i`. -/
def cyclingCell (T : ℝ≥0) {p N : ℕ} (w : Fin p → Fin N → Ω → ℝ)
    (k : Fin N) (i : Fin p) : Set (ℝ≥0 × Ω) :=
  let Δ : ℝ≥0 := T / N
  {z : ℝ≥0 × Ω |
    (k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * simplexCum w k i z.2 < (z.1 : ℝ) ∧
    (z.1 : ℝ) ≤ (k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * (simplexCum w k i z.2 + w i k z.2)}

theorem cyclingCell_measurableSet_predictable (T : ℝ≥0) {p N : ℕ}
    {w : Fin p → Fin N → Ω → ℝ}
    (hw_meas : ∀ i k, Measurable[ℱ (k.val * (T / N))] (w i k))
    (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (k : Fin N) (i : Fin p) :
    MeasurableSet[ℱ.predictable] (cyclingCell T w k i) := by
  let Δ : ℝ≥0 := T / N
  let a : Ω → ℝ≥0 := fun ω ↦
    k.val * Δ + Δ * ⟨simplexCum w k i ω, Finset.sum_nonneg fun j _ ↦ hw_nn j k ω⟩
  let b : Ω → ℝ≥0 := fun ω ↦
    k.val * Δ + Δ * ⟨simplexCum w k i ω + w i k ω,
      add_nonneg (Finset.sum_nonneg fun j _ ↦ hw_nn j k ω) (hw_nn i k ω)⟩
  have ha_m : Measurable[ℱ (k.val * Δ)] a := by
    refine measurable_const.add (measurable_const.mul ?_)
    exact Measurable.subtype_mk (Finset.measurable_sum _ fun j _ ↦ hw_meas j k)
  have hb_m : Measurable[ℱ (k.val * Δ)] b := by
    refine measurable_const.add (measurable_const.mul ?_)
    exact Measurable.subtype_mk
      ((Finset.measurable_sum _ fun j _ ↦ hw_meas j k).add (hw_meas i k))
  have ha_ge : ∀ ω, k.val * Δ ≤ a ω := fun _ ↦ le_self_add
  have hb_ge : ∀ ω, k.val * Δ ≤ b ω := fun _ ↦ le_self_add
  have heq : cyclingCell T w k i = {z : ℝ≥0 × Ω | a z.2 < z.1 ∧ z.1 ≤ b z.2} := by
    ext ⟨t, ω⟩
    simp only [cyclingCell, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [heq]
  exact measurableSet_predictable_Ioc_random ha_m hb_m ha_ge hb_ge

theorem cyclingCell_subset_gridCell (T : ℝ≥0) {p N : ℕ}
    {w : Fin p → Fin N → Ω → ℝ}
    (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1)
    (k : Fin N) (i : Fin p) {z : ℝ≥0 × Ω} (hz : z ∈ cyclingCell T w k i) :
    z.1 ∈ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N)) := by
  let Δ : ℝ≥0 := T / N
  have hcum_nn : 0 ≤ simplexCum w k i z.2 := Finset.sum_nonneg fun j _ ↦ hw_nn j k z.2
  have hcum_le : simplexCum w k i z.2 + w i k z.2 ≤ 1 := by
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
    have hni : i ∉ Finset.univ.filter (· < i) := by simp
    calc simplexCum w k i z.2 + w i k z.2
        = ∑ j ∈ insert i (Finset.univ.filter (· < i)), w j k z.2 := by
            rw [Finset.sum_insert hni, add_comm]; rfl
      _ ≤ ∑ j : Fin p, w j k z.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hw_nn j k z.2
      _ = 1 := hw_sum k z.2
  have h1 : (k.val : ℝ) * (Δ : ℝ) < (z.1 : ℝ) := by
    nlinarith [hz.1, Δ.coe_nonneg]
  have h2 : (z.1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
    have := hz.2
    push_cast
    nlinarith [Δ.coe_nonneg, hcum_le]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem cyclingCell_disjoint (T : ℝ≥0) {p N : ℕ}
    {w : Fin p → Fin N → Ω → ℝ}
    (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1)
    {k₁ k₂ : Fin N} {i₁ i₂ : Fin p} (hne : (k₁, i₁) ≠ (k₂, i₂)) :
    Disjoint (cyclingCell T w k₁ i₁) (cyclingCell T w k₂ i₂) := by
  refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
  by_cases hk : k₁ = k₂
  · subst hk
    have hi : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext rfl h)
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this h2 (fun h ↦ hne (Prod.ext rfl (Prod.ext_iff.mp h).2.symm))
        h1 hi.symm (lt_of_le_of_ne (not_lt.mp hlt) hi.symm)
    have hcum_le : simplexCum w k₁ i₁ z.2 + w i₁ k₁ z.2 ≤ simplexCum w k₁ i₂ z.2 := by
      have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj
        · exact hlt
        · exact hj.trans hlt
      have hni : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
      calc simplexCum w k₁ i₁ z.2 + w i₁ k₁ z.2
          = ∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), w j k₁ z.2 := by
              rw [Finset.sum_insert hni, add_comm]; rfl
        _ ≤ ∑ j ∈ Finset.univ.filter (· < i₂), w j k₁ z.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hw_nn j k₁ z.2
    have ha := h1.2
    have hb := h2.1
    nlinarith [(T / N : ℝ≥0).coe_nonneg]
  · have hg1 := cyclingCell_subset_gridCell T hw_nn hw_sum k₁ i₁ h1
    have hg2 := cyclingCell_subset_gridCell T hw_nn hw_sum k₂ i₂ h2
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact not_lt.mpr (hg1.2.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hlt) bot_le)) hg2.1
    · exact not_lt.mpr (hg2.2.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hgt) bot_le)) hg1.1

/-- On every complete grid cell `k`, the measure of `t ↦ (t, ω) ∈ cyclingCell T w k i` equals
`Δ * w i k ω`. -/
theorem timeMeasure_cyclingCell_slice (T : ℝ≥0) {p N : ℕ}
    {w : Fin p → Fin N → Ω → ℝ} (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (k : Fin N) (i : Fin p) (ω : Ω) :
    (timeMeasure {t : ℝ≥0 | (t, ω) ∈ cyclingCell T w k i}).toReal =
      ((T / N : ℝ≥0) : ℝ) * w i k ω := by
  let Δ : ℝ≥0 := T / N
  let a : ℝ≥0 :=
    k.val * Δ + Δ * ⟨simplexCum w k i ω, Finset.sum_nonneg fun j _ ↦ hw_nn j k ω⟩
  let b : ℝ≥0 :=
    k.val * Δ + Δ * ⟨simplexCum w k i ω + w i k ω,
      add_nonneg (Finset.sum_nonneg fun j _ ↦ hw_nn j k ω) (hw_nn i k ω)⟩
  have hset : {t : ℝ≥0 | (t, ω) ∈ cyclingCell T w k i} = Ioc a b := by
    ext t; simp only [cyclingCell, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hset, MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
  · change ((k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * (simplexCum w k i ω + w i k ω)) -
        ((k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * simplexCum w k i ω) = (Δ : ℝ) * w i k ω
    ring
  · change 0 ≤ ((k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * (simplexCum w k i ω + w i k ω)) -
        ((k.val : ℝ) * (Δ : ℝ) + (Δ : ℝ) * simplexCum w k i ω)
    have : 0 ≤ (Δ : ℝ) * w i k ω := mul_nonneg Δ.coe_nonneg (hw_nn i k ω)
    linarith

/-- Covering property: every `(t, ω)` with `t ∈ Ioc 0 T` lies in some `cyclingCell T w k i`. -/
theorem exists_mem_cyclingCell (T : ℝ≥0) {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    {w : Fin p → Fin N → Ω → ℝ}
    (_hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1)
    {t : ℝ≥0} (ht : t ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
    ∃ (k : Fin N) (i : Fin p), (t, ω) ∈ cyclingCell T w k i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le ht.1 ht.2)
  let Δ : ℝ≥0 := T / N
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    exact_mod_cast div_pos (by exact_mod_cast hT_pos : (0 : ℝ≥0) < T) (Nat.cast_pos.mpr hN)
  have hNΔ : (N : ℝ≥0) * Δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  have hceil_pos : 0 < Nat.ceil ((t : ℝ) / (Δ : ℝ)) :=
    Nat.ceil_pos.mpr (div_pos (by exact_mod_cast ht.1) hΔ_pos)
  let k₀ : ℕ := Nat.ceil ((t : ℝ) / (Δ : ℝ)) - 1
  have hk0_lt : k₀ < N := by
    have hle : (t : ℝ) / (Δ : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hΔ_pos]
      exact_mod_cast (show t ≤ (N : ℝ≥0) * Δ by rw [hNΔ]; exact ht.2)
    have hc := Nat.ceil_le.mpr hle; omega
  let k : Fin N := ⟨k₀, hk0_lt⟩
  have ht1 : (k.val : ℝ) * (Δ : ℝ) < (t : ℝ) := by
    have hlt : (k₀ : ℝ) < (t : ℝ) / (Δ : ℝ) := by
      by_contra hge; push Not at hge
      have := Nat.ceil_le.mpr hge; omega
    exact (lt_div_iff₀ hΔ_pos).mp hlt
  have ht2 : (t : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
    have hck : (k₀ + 1 : ℕ) = Nat.ceil ((t : ℝ) / (Δ : ℝ)) := by omega
    change (t : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * (Δ : ℝ)
    rw [hck]; exact (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil _)
  let r : ℝ := ((t : ℝ) - (k.val : ℝ) * (Δ : ℝ)) / (Δ : ℝ)
  have hr_pos : 0 < r := div_pos (by linarith) hΔ_pos
  have hr_le : r ≤ 1 := by
    rw [div_le_one hΔ_pos]; push_cast at ht2; linarith
  have hex : ∃ n : ℕ, ∃ hn : n < p,
      r ≤ simplexCum w k ⟨n, hn⟩ ω + w ⟨n, hn⟩ k ω := by
    refine ⟨p - 1, by omega, ?_⟩
    have hfull : simplexCum w k ⟨p - 1, by omega⟩ ω + w ⟨p - 1, by omega⟩ k ω = 1 := by
      have hni : (⟨p - 1, by omega⟩ : Fin p) ∉
          Finset.univ.filter (· < (⟨p - 1, by omega⟩ : Fin p)) := by simp
      have hset : insert (⟨p - 1, by omega⟩ : Fin p)
          (Finset.univ.filter (· < (⟨p - 1, by omega⟩ : Fin p))) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases hj : j.val = p - 1
        · exact Or.inl (Fin.ext hj)
        · exact Or.inr (show j.val < p - 1 by omega)
      calc _ = ∑ j ∈ insert (⟨p - 1, by omega⟩ : Fin p)
                (Finset.univ.filter (· < (⟨p - 1, by omega⟩ : Fin p))), w j k ω := by
              rw [Finset.sum_insert hni, add_comm]; rfl
        _ = ∑ j : Fin p, w j k ω := by rw [hset]
        _ = 1 := hw_sum k ω
    linarith
  let i₀ := Nat.find hex
  obtain ⟨hi0_lt, hi0_le⟩ := Nat.find_spec hex
  have hi0_gt : simplexCum w k ⟨i₀, hi0_lt⟩ ω < r := by
    by_cases h0 : i₀ = 0
    · have hc0 : simplexCum w k ⟨i₀, hi0_lt⟩ ω = 0 := by
        unfold simplexCum
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have : j.val < i₀ := hj; omega
      linarith
    · have hprev_lt : i₀ - 1 < i₀ := by omega
      have hprev_not := Nat.find_min hex hprev_lt
      push Not at hprev_not
      have hprev := hprev_not (by omega)
      have hcum_eq : simplexCum w k ⟨i₀, hi0_lt⟩ ω =
          simplexCum w k ⟨i₀ - 1, by omega⟩ ω + w ⟨i₀ - 1, by omega⟩ k ω := by
        let pr : Fin p := ⟨i₀ - 1, by omega⟩
        have hni : pr ∉ Finset.univ.filter (· < pr) := by simp
        have hset : Finset.univ.filter (· < (⟨i₀, hi0_lt⟩ : Fin p)) =
            insert pr (Finset.univ.filter (· < pr)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : j.val = i₀ - 1
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (show j.val < pr.val by
                change j.val < i₀ - 1; change j.val < i₀ at hj; omega)
          · rintro (rfl | hj)
            · change i₀ - 1 < i₀; omega
            · change j.val < i₀; change j.val < i₀ - 1 at hj; omega
        unfold simplexCum
        rw [hset, Finset.sum_insert hni, add_comm]
      linarith
  refine ⟨k, ⟨i₀, hi0_lt⟩, ?_, ?_⟩
  · have h1 := (lt_div_iff₀ hΔ_pos).mp hi0_gt; linarith
  · have h2 := (div_le_iff₀ hΔ_pos).mp hi0_le; linarith

/-- The predictable piecewise-constant cycling strict control taking values in `{pts i} ⊆ U_set`.
-/
def cyclingControl (T : ℝ≥0) {p N : ℕ} (hp : 0 < p) (pts : Fin p → U)
    (w : Fin p → Fin N → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : U :=
  @dite U (∃ q : Fin N × Fin p, (t, ω) ∈ cyclingCell T w q.1 q.2) (Classical.propDecidable _)
    (fun h ↦ pts (Classical.choose h).2)
    (fun _ ↦ pts ⟨0, hp⟩)

/-- `cyclingControl` is an admissible strongly predictable strict control in `U_set`. -/
def cyclingAdmissibleControl (T : ℝ≥0) {U_set : Set U}
    {p N : ℕ} (hp : 0 < p) (pts : Fin p → U) (hpts : ∀ i, pts i ∈ U_set)
    {w : Fin p → Fin N → Ω → ℝ}
    (hw_meas : ∀ i k, Measurable[ℱ (k.val * (T / N))] (w i k))
    (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1) :
    AdmissibleControl ℱ U (fun _ _ ↦ U_set) where
  control := cyclingControl T hp pts w
  predictable := by
    have heq : Function.uncurry (cyclingControl T hp pts w) =
        fun z : ℝ≥0 × Ω ↦
          (⋃ q : Fin N × Fin p, cyclingCell T w q.1 q.2)ᶜ.indicator (fun _ ↦ pts ⟨0, hp⟩) z +
          ∑ q : Fin N × Fin p, (cyclingCell T w q.1 q.2).indicator (fun _ ↦ pts q.2) z := by
      ext z
      unfold Function.uncurry cyclingControl
      by_cases hex : ∃ q : Fin N × Fin p, z ∈ cyclingCell T w q.1 q.2
      · rw [dite_eq_left hex]
        let q₀ := Classical.choose hex
        have hq₀ : z ∈ cyclingCell T w q₀.1 q₀.2 := Classical.choose_spec hex
        have hmem_u : z ∈ ⋃ q : Fin N × Fin p, cyclingCell T w q.1 q.2 :=
          mem_iUnion.mpr ⟨q₀, hq₀⟩
        have hnot_c : z ∉ (⋃ q : Fin N × Fin p, cyclingCell T w q.1 q.2)ᶜ :=
          not_not.mpr hmem_u
        rw [Set.indicator_of_notMem hnot_c, zero_add, Finset.sum_eq_single q₀]
        · simp only [Set.indicator_of_mem hq₀]; rfl
        · intro q _ hq
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum hq.symm) hq₀) _
        · intro h; exact absurd (Finset.mem_univ q₀) h
      · rw [dite_eq_right hex]
        have hnot_u : z ∉ ⋃ q : Fin N × Fin p, cyclingCell T w q.1 q.2 := by
          simpa using hex
        rw [Set.indicator_of_mem hnot_u, Finset.sum_eq_zero fun q _ ↦
          Set.indicator_of_notMem (fun h ↦ hex ⟨q, h⟩) _, add_zero]
    change StronglyMeasurable[ℱ.predictable] _
    rw [heq]
    have hcm (q : Fin N × Fin p) : MeasurableSet[ℱ.predictable] (cyclingCell T w q.1 q.2) :=
      cyclingCell_measurableSet_predictable T hw_meas hw_nn q.1 q.2
    refine (stronglyMeasurable_const.indicator
      (MeasurableSet.iUnion hcm).compl).add ?_
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun q _ ↦
      stronglyMeasurable_const.indicator (hcm q)
  mem_constraint := fun t ω ↦ by
    unfold cyclingControl
    by_cases h : ∃ q : Fin N × Fin p, (t, ω) ∈ cyclingCell T w q.1 q.2
    · rw [dite_eq_left h]; exact hpts _
    · rw [dite_eq_right h]; exact hpts _

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U] in
/-- Exact pointwise action evaluation identity for `cyclingControl` on `(0, T] × Ω`. -/
theorem apply_cyclingControl_eq_sum {E : Type*} [AddCommMonoid E]
    (φ : U → E) (T : ℝ≥0) {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (pts : Fin p → U)
    {w : Fin p → Fin N → Ω → ℝ}
    (hw_nn : ∀ i k ω, 0 ≤ w i k ω)
    (hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1)
    {t : ℝ≥0} (ht : t ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
    φ (cyclingControl T hp pts w t ω) =
      ∑ k : Fin N, ∑ i : Fin p,
        (cyclingCell T w k i).indicator (fun _ ↦ φ (pts i)) (t, ω) := by
  obtain ⟨k₀, i₀, hmem⟩ := exists_mem_cyclingCell T hp hN hw_nn hw_sum ht ω
  have hex : ∃ q : Fin N × Fin p, (t, ω) ∈ cyclingCell T w q.1 q.2 := ⟨(k₀, i₀), hmem⟩
  have huniq : Classical.choose hex = (k₀, i₀) := by
    by_contra hne
    exact Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum hne)
      (Classical.choose_spec hex) hmem
  unfold cyclingControl
  rw [dite_eq_left hex, huniq, Finset.sum_eq_single k₀]
  · rw [Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hmem]
    · intro i _ hi
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum
          (fun h ↦ hi (congrArg Prod.snd h).symm)) hmem) _
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum
        (fun h ↦ hk (congrArg Prod.fst h).symm)) hmem) _
  · intro h; exact absurd (Finset.mem_univ k₀) h

end CyclingControl


section CellAvgL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- **Global `L²` convergence of shifted cell averages:** for any strongly predictable
`f ∈ L²(trimMeasureT T ℱ)` and any `ε > 0`, there exists `N₀ > 0` such that for all `N ≥ N₀`,
`∫ (f - shiftedCellAvg T N f 0)² ∂(trimMeasureT T ℱ) < ε`. -/
theorem shiftedCellAvg_l2_tendsto (T : ℝ≥0)
    {f : ℝ≥0 → Ω → ℝ} (hf_pred : IsStronglyPredictable ℱ f)
    (hf_mem : MemLp (Function.uncurry f) 2 (trimMeasureT (μ := μ) T ℱ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∫ z, (f z.1 z.2 - shiftedCellAvg T N f 0 z.1 z.2) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) < ε := by
  let ν := trimMeasureT (μ := μ) T ℱ
  let φ : Lp ℝ 2 ν := hf_mem.toLp (Function.uncurry f)
  have hδ_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨V, hV⟩ := (simpleAssemblyT_denseRange (μ := μ) T ℱ).exists_dist_lt φ hδ_pos
  have hV_sq : ∫ z, (f z.1 z.2 - Function.uncurry ⇑V.val z) ^ 2 ∂ν < ε / 12 := by
    have hnorm : ‖simpleAssemblyT (μ := μ) T ℱ V - φ‖ < Real.sqrt (ε / 12) := by
      rw [dist_comm, dist_eq_norm] at hV; exact hV
    have hsq : ‖simpleAssemblyT (μ := μ) T ℱ V - φ‖ ^ 2 < ε / 12 := by
      calc ‖simpleAssemblyT (μ := μ) T ℱ V - φ‖ ^ 2
          < Real.sqrt (ε / 12) ^ 2 := by
            nlinarith [norm_nonneg (simpleAssemblyT (μ := μ) T ℱ V - φ)]
        _ = ε / 12 := Real.sq_sqrt (by positivity)
    have h_eq : ‖simpleAssemblyT (μ := μ) T ℱ V - φ‖ ^ 2 =
        ∫ z, (f z.1 z.2 - Function.uncurry ⇑V.val z) ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have h1_coe : (⇑(simpleAssemblyT (μ := μ) T ℱ V) : ℝ≥0 × Ω → ℝ) =ᵐ[ν]
          Function.uncurry ⇑V.val := coeFn_simpleAssemblyOfMeasure T ℱ ν V
      filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ V) φ,
        h1_coe, hf_mem.coeFn_toLp] with z hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
      change (Function.uncurry ⇑V.val z - f z.1 z.2) *
        (Function.uncurry ⇑V.val z - f z.1 z.2) = _
      ring
    linarith
  obtain ⟨N₀, hN₀_pos, hN₀⟩ :=
    shiftedCellAvg_simple_l2_tendsto (μ := μ) T V (show 0 < ε / 6 by positivity)
  refine ⟨N₀, hN₀_pos, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := hN₀_pos.trans_le hN
  let d_pred : ℝ≥0 → Ω → ℝ := fun t ω ↦ f t ω - V.val t ω
  have hV_pred : IsStronglyPredictable ℱ (⇑V.val) := V.val.isStronglyPredictable
  have hd_pred : IsStronglyPredictable ℱ d_pred := hf_pred.sub hV_pred
  have hd_mem : MemLp (Function.uncurry d_pred) 2 ν :=
    hf_mem.sub (memLp_uncurry_of_isFiniteMeasure ℱ ν V.val)
  have hV_pt_bd : ∃ CV : ℝ, 0 ≤ CV ∧ ∀ s ω, |V.val s ω| ≤ CV := by
    obtain ⟨C, hC⟩ := V.val.bounded_value
    obtain ⟨C0, hC0⟩ := V.val.bounded_valueBot
    refine ⟨max C0 0 + (V.val.value.support.card : ℝ) * max C 0, by positivity, fun s ω ↦ ?_⟩
    rw [SimpleProcess.apply_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hs0 : s ∈ ({⊥} : Set ℝ≥0)
      · rw [Set.indicator_of_mem hs0]
        have h1 := hC0 ω; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left C0 0)
      · rw [Set.indicator_of_notMem hs0, abs_zero]; exact le_max_right C0 0
    · rw [Finsupp.sum]
      calc |∑ p ∈ V.val.value.support, (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) s|
          ≤ ∑ p ∈ V.val.value.support, |(Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ V.val.value.support, max C 0 := Finset.sum_le_sum fun p hp ↦ by
            by_cases hm : s ∈ Ioc p.1 p.2
            · rw [Set.indicator_of_mem hm]
              have h1 := hC p hp ω; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left C 0)
            · rw [Set.indicator_of_notMem hm, abs_zero]; exact le_max_right C 0
        _ = (V.val.value.support.card : ℝ) * max C 0 := by rw [Finset.sum_const, nsmul_eq_mul]
  have havg_congr_ae : ∀ᵐ z ∂ν,
      shiftedCellAvg T N f 0 z.1 z.2 - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2 =
        shiftedCellAvg T N d_pred 0 z.1 z.2 := by
    have hf_prod := memLp_of_memLp_trim ℱ.predictable_le_prod hf_mem
    have h_f_int_ae : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ f s ω) (Ioc (0 : ℝ≥0) T) timeMeasure :=
      (hf_prod.integrable one_le_two).prod_left_ae
    have h_ae_ω : ∀ᵐ z ∂((timeMeasureT T).prod μ),
        IntegrableOn (fun s ↦ f s z.2) (Ioc (0 : ℝ≥0) T) timeMeasure :=
      Measure.quasiMeasurePreserving_snd.ae h_f_int_ae
    have h_bad_null : ((timeMeasureT T).prod μ)
        {z : ℝ≥0 × Ω | ¬ IntegrableOn (fun s ↦ f s z.2) (Ioc (0 : ℝ≥0) T) timeMeasure} = 0 :=
      ae_iff.mp h_ae_ω
    -- Lift `h_ae_ω` to `ν = ((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod` via `measurable`
    have h_eq_on (ω : Ω) (hω : IntegrableOn (fun s ↦ f s ω) (Ioc (0 : ℝ≥0) T) timeMeasure)
        (t : ℝ≥0) :
        shiftedCellAvg T N f 0 t ω - shiftedCellAvg T N (⇑V.val) 0 t ω =
          shiftedCellAvg T N d_pred 0 t ω := by
      obtain ⟨CV, _, hCV_bd⟩ := hV_pt_bd
      unfold shiftedCellAvg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases htk : t ∈ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))
      · simp only [Set.indicator_of_mem htk]
        unfold shiftedCellAvgVal
        split_ifs with hk0
        · simp
        · by_cases hT0 : T = 0
          · subst hT0; simp
          · have hNΔ : (N : ℝ≥0) * (T / N) = T :=
              mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')
            have hsub : Ioc ((k.val - 1 : ℕ) * (T / N)) (k.val * (T / N)) ⊆ Ioc 0 T := fun s hs ↦
              ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans (calc
                (k.val : ℝ≥0) * (T / N) ≤ (N : ℝ≥0) * (T / N) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) bot_le
                _ = T := hNΔ)⟩
            have h_int_f : IntegrableOn (fun s ↦ f s ω)
                (Ioc ((k.val - 1 : ℕ) * (T / N)) (k.val * (T / N))) timeMeasure :=
              hω.mono_set hsub
            have : IsFiniteMeasure (timeMeasure.restrict
                (Ioc ((k.val - 1 : ℕ) * (T / N)) (k.val * (T / N)))) :=
              ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                  exact ENNReal.ofReal_lt_top⟩
            have h_int_V : IntegrableOn (fun s ↦ V.val s ω)
                (Ioc ((k.val - 1 : ℕ) * (T / N)) (k.val * (T / N))) timeMeasure := by
              have hsm : StronglyMeasurable (fun s ↦ V.val s ω) :=
                (hV_pred.mono ℱ.predictable_le_prod).comp_measurable
                  (measurable_prodMk_right (y := ω))
              exact Integrable.of_bound hsm.aestronglyMeasurable CV
                (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hCV_bd s ω)
            rw [← mul_sub, ← integral_sub h_int_f h_int_V]
      · rw [Set.indicator_of_notMem htk, Set.indicator_of_notMem htk,
          Set.indicator_of_notMem htk, sub_zero]
    rw [ae_iff]
    have hsm_diff : Measurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ shiftedCellAvg T N f 0 z.1 z.2 -
          shiftedCellAvg T N (⇑V.val) 0 z.1 z.2 - shiftedCellAvg T N d_pred 0 z.1 z.2) :=
      ((isStronglyPredictable_shiftedCellAvg T N hf_pred 0).sub
        (isStronglyPredictable_shiftedCellAvg T N hV_pred 0)).sub
        (isStronglyPredictable_shiftedCellAvg T N hd_pred 0) |>.measurable
    have hm_set : MeasurableSet[ℱ.predictable]
        {z : ℝ≥0 × Ω | ¬ (shiftedCellAvg T N f 0 z.1 z.2 - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2 =
          shiftedCellAvg T N d_pred 0 z.1 z.2)} := by
      have : {z : ℝ≥0 × Ω | ¬ (shiftedCellAvg T N f 0 z.1 z.2 -
            shiftedCellAvg T N (⇑V.val) 0 z.1 z.2 = shiftedCellAvg T N d_pred 0 z.1 z.2)} =
          (fun z : ℝ≥0 × Ω ↦ shiftedCellAvg T N f 0 z.1 z.2 -
            shiftedCellAvg T N (⇑V.val) 0 z.1 z.2 -
            shiftedCellAvg T N d_pred 0 z.1 z.2) ⁻¹' {0}ᶜ := by
        ext z; simp [sub_eq_zero]
      rw [this]
      exact hsm_diff (measurableSet_singleton 0).compl
    change trimMeasureT T ℱ _ = 0
    rw [trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hm_set]
    exact measure_mono_null (fun z hz hω ↦ hz (h_eq_on z.2 hω z.1)) h_bad_null
  have h_pt_ae : ∀ᵐ z ∂ν,
      (f z.1 z.2 - shiftedCellAvg T N f 0 z.1 z.2) ^ 2 ≤
        3 * (f z.1 z.2 - Function.uncurry ⇑V.val z) ^ 2 +
        3 * (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2 +
        3 * (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2 := by
    filter_upwards [havg_congr_ae] with z hz
    have hsplit : f z.1 z.2 - shiftedCellAvg T N f 0 z.1 z.2 =
        (f z.1 z.2 - Function.uncurry ⇑V.val z) +
        (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) -
        shiftedCellAvg T N d_pred 0 z.1 z.2 := by
      rw [← hz]; change f z.1 z.2 - _ = (f z.1 z.2 - V.val z.1 z.2) +
        (V.val z.1 z.2 - _) - _; ring
    rw [hsplit]
    nlinarith [sq_nonneg ((f z.1 z.2 - Function.uncurry ⇑V.val z) -
        (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2)),
      sq_nonneg ((f z.1 z.2 - Function.uncurry ⇑V.val z) + shiftedCellAvg T N d_pred 0 z.1 z.2),
      sq_nonneg ((Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) +
        shiftedCellAvg T N d_pred 0 z.1 z.2)]
  have h_contr : ∫ z, (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2 ∂ν ≤
      ∫ z, (d_pred z.1 z.2) ^ 2 ∂ν :=
    shiftedCellAvg_l2_norm_le T hN_pos hd_pred hd_mem
  have h_contr_lt : ∫ z, (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2 ∂ν < ε / 12 :=
    h_contr.trans_lt hV_sq
  have h_mid_lt := hN₀ N hN
  have h1_i : Integrable (fun z : ℝ≥0 × Ω ↦ (f z.1 z.2 - Function.uncurry ⇑V.val z) ^ 2) ν :=
    hd_mem.norm.integrable_sq.congr (ae_of_all _ fun z ↦ by
      dsimp only [d_pred]; rw [Real.norm_eq_abs, sq_abs]; rfl)
  have h2_i : Integrable (fun z : ℝ≥0 × Ω ↦
      (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2) ν := by
    obtain ⟨CV, hCV_nn, hV_bd⟩ := hV_pt_bd
    refine Integrable.of_bound
      (((hV_pred.sub (isStronglyPredictable_shiftedCellAvg T N hV_pred 0)).pow 2)
        |>.aestronglyMeasurable) ((2 * CV) ^ 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hA_bd : |shiftedCellAvg T N (⇑V.val) 0 z.1 z.2| ≤ CV := by
      unfold shiftedCellAvg
      by_cases hk : ∃ k : Fin N, z.1 ∈ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))
      · obtain ⟨k₀, hk₀⟩ := hk
        rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hk₀]; unfold shiftedCellAvgVal
          split_ifs with hk0
          · rw [abs_zero]; exact hCV_nn
          · by_cases hT0 : T = 0
            · subst hT0; simp [hCV_nn]
            · have hΔ_pos : (0 : ℝ) < ((T / N : ℝ≥0) : ℝ) := by
                exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT0) (Nat.cast_pos.mpr hN_pos)
              have hvol_p : (timeMeasure (Ioc ((k₀.val - 1 : ℕ) * (T / N))
                  (k₀.val * (T / N)))).toReal = ((T / N : ℝ≥0) : ℝ) := by
                have hk1 : ((k₀.val - 1 : ℕ) : ℝ) = (k₀.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
                rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
              have : IsFiniteMeasure (timeMeasure.restrict
                  (Ioc ((k₀.val - 1 : ℕ) * (T / N)) (k₀.val * (T / N)))) :=
                ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                    exact ENNReal.ofReal_lt_top⟩
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hΔ_pos.le)]
              calc _ ≤ ((T / N : ℝ≥0) : ℝ)⁻¹ * ∫ s in Ioc ((k₀.val - 1 : ℕ) * (T / N))
                    (k₀.val * (T / N)), |V.val s z.2| ∂timeMeasure :=
                    mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
                      (inv_nonneg.mpr hΔ_pos.le)
                _ ≤ ((T / N : ℝ≥0) : ℝ)⁻¹ * (((T / N : ℝ≥0) : ℝ) * CV) := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΔ_pos.le)
                    calc _ ≤ ∫ _ in Ioc ((k₀.val - 1 : ℕ) * (T / N)) (k₀.val * (T / N)),
                          CV ∂timeMeasure :=
                          integral_mono
                            ((Integrable.of_bound
                              ((hV_pred.mono ℱ.predictable_le_prod).comp_measurable
                                (measurable_prodMk_right (y := z.2))).aestronglyMeasurable
                              CV (ae_of_all _ fun s ↦ by
                                simpa [Real.norm_eq_abs] using hV_bd s z.2)).abs)
                            (integrable_const CV)
                            (fun s ↦ hV_bd s z.2)
                      _ = ((T / N : ℝ≥0) : ℝ) * CV := by
                          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_p]
                _ = CV := inv_mul_cancel_left₀ hΔ_pos.ne' _
        · intro k' _ hk'
          refine Set.indicator_of_notMem (fun htk' ↦ ?_) _
          rcases lt_or_gt_of_ne hk' with hlt | hgt
          · exact not_lt.mpr (htk'.2.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hlt) bot_le)) hk₀.1
          · exact not_lt.mpr (hk₀.2.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hgt) bot_le)) htk'.1
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · push Not at hk
        have h0 : ∑ k : Fin N, (Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))).indicator
            (fun _ ↦ shiftedCellAvgVal T N (⇑V.val) 0 k z.2) z.1 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hk k) _
        rw [h0, abs_zero]; exact hCV_nn
    have htri : |V.val z.1 z.2 - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2| ≤ 2 * CV :=
      (abs_sub _ _).trans (by linarith [hV_bd z.1 z.2, hA_bd])
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) htri 2)
  have h3_i : Integrable (fun z : ℝ≥0 × Ω ↦ (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2) ν := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2) :=
      (isStronglyPredictable_shiftedCellAvg T N hd_pred 0).pow 2
    have hprod_d := memLp_of_memLp_trim ℱ.predictable_le_prod hd_mem
    have hsum_eq (t : ℝ≥0) (ω : Ω) : (shiftedCellAvg T N d_pred 0 t ω) ^ 2 =
        ∑ k : Fin N, (Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))).indicator
          (fun _ ↦ (shiftedCellAvgVal T N d_pred 0 k ω) ^ 2) t := by
      unfold shiftedCellAvg
      by_cases hex : ∃ k : Fin N, t ∈ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))
      · obtain ⟨k₀, hk₀⟩ := hex
        have hdisj (k : Fin N) (hk : k ≠ k₀) :
            t ∉ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N)) := fun hmk ↦ by
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · exact not_lt.mpr (hmk.2.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hlt) bot_le)) hk₀.1
          · exact not_lt.mpr (hk₀.2.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hgt) bot_le)) hmk.1
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (hdisj k hk) _)
              (fun h ↦ absurd (Finset.mem_univ k₀) h),
            Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (hdisj k hk) _)
              (fun h ↦ absurd (Finset.mem_univ k₀) h)]
        rw [Set.indicator_of_mem hk₀, Set.indicator_of_mem hk₀]
      · push Not at hex
        have h0 (g : Fin N → ℝ) : ∑ k : Fin N,
            (Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))).indicator (fun _ ↦ g k) t = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _
        rw [h0, h0, zero_pow (by norm_num : 2 ≠ 0)]
    suffices hprod_i : Integrable (fun z : ℝ≥0 × Ω ↦ (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2)
        ((timeMeasureT T).prod μ) by
      refine ⟨hsm.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖(shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2‖ₑ ∂(((timeMeasureT T).prod μ).trim
        ℱ.predictable_le_prod) < ⊤
      have hsm_e : Measurable[ℱ.predictable]
          (fun z : ℝ≥0 × Ω ↦ ‖(shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2‖ₑ) :=
        hsm.enorm
      rw [lintegral_trim ℱ.predictable_le_prod hsm_e]
      exact hprod_i.hasFiniteIntegral
    have h_eq : (fun z : ℝ≥0 × Ω ↦ (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2) =
        fun z ↦ ∑ k : Fin N, (Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))).indicator
          (fun _ ↦ (shiftedCellAvgVal T N d_pred 0 k z.2) ^ 2) z.1 := by
      ext z; exact hsum_eq z.1 z.2
    rw [h_eq]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hcell_i : Integrable (fun ω ↦ (shiftedCellAvgVal T N d_pred 0 k ω) ^ 2) μ := by
      unfold shiftedCellAvgVal
      split_ifs with hk0
      · simp
      · by_cases hT0 : T = 0
        · subst hT0; simp
        · let Δ : ℝ≥0 := T / N
          have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
            exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT0) (Nat.cast_pos.mpr hN_pos)
          have hNΔ : (N : ℝ≥0) * Δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')
          have hsub_p : Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ⊆ Ioc 0 T := fun t ht ↦
            ⟨lt_of_le_of_lt zero_le ht.1, ht.2.trans (by
              rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) bot_le)⟩
          have hsq_p : Integrable (fun z : ℝ≥0 × Ω ↦ (d_pred z.1 z.2) ^ 2)
              ((timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).prod μ) :=
            (hprod_d.norm.integrable_sq.congr (ae_of_all _ fun z ↦ by
              simp [Function.uncurry])).mono_measure
              (Measure.prod_mono (Measure.restrict_mono hsub_p le_rfl) le_rfl)
          refine (hsq_p.integral_prod_right.const_mul (Δ : ℝ)⁻¹).mono' ?_ ?_
          · have hm' := ((measurable_shiftedCellAvgVal T N hd_pred 0 k).mono
              (ℱ.le _) le_rfl).pow_const 2
            simpa [shiftedCellAvgVal, hk0] using hm'.aestronglyMeasurable
          · filter_upwards [hprod_d.aestronglyMeasurable.prodMk_right,
              hprod_d.integrable_sq.prod_left_ae] with ω hm hi
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hlp : MemLp (fun s ↦ d_pred s ω) 2
                (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
              ((memLp_two_iff_integrable_sq hm).mpr hi).mono_measure
                (Measure.restrict_mono hsub_p le_rfl)
            have : IsFiniteMeasure
                (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
              ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                  exact ENNReal.ofReal_lt_top⟩
            have hcs := MathFin.sq_integral_le_measureReal_mul hlp
            have hvol_p : (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).real
                Set.univ = (Δ : ℝ) := by
              have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
              rw [Measure.real, Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
                ENNReal.toReal_ofReal]
              · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
              · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
            rw [← Measure.real, hvol_p] at hcs
            have hΔ_ne : (Δ : ℝ) ≠ 0 := hΔ_pos.ne'
            calc ((Δ : ℝ)⁻¹ *
                  ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), d_pred s ω ∂timeMeasure) ^ 2
                = (Δ : ℝ)⁻¹ ^ 2 * (∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                    d_pred s ω ∂timeMeasure) ^ 2 := by ring
              _ ≤ (Δ : ℝ)⁻¹ ^ 2 * ((Δ : ℝ) *
                  ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (d_pred s ω) ^ 2 ∂timeMeasure) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              _ = (Δ : ℝ)⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                    (d_pred s ω) ^ 2 ∂timeMeasure := by field_simp [hΔ_ne]
    refine (((integrable_const (1 : ℝ)).indicator
      (measurableSet_Ioc (a := k.val * (T / N)) (b := (k.val + 1 : ℕ) * (T / N)))).mul_prod
      hcell_i).congr (ae_of_all _ fun z ↦ by
        dsimp only
        by_cases hz : z.1 ∈ Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, one_mul]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul])
  have h_lhs_i : Integrable (fun z : ℝ≥0 × Ω ↦ (f z.1 z.2 - shiftedCellAvg T N f 0 z.1 z.2) ^ 2)
      ν :=
    (((h1_i.const_mul 3).add (h2_i.const_mul 3)).add (h3_i.const_mul 3)).mono'
      (((hf_pred.sub (isStronglyPredictable_shiftedCellAvg T N hf_pred 0)).pow 2)
        |>.aestronglyMeasurable)
      (h_pt_ae.mono fun z hz ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  have h_sum_i : Integrable (fun z : ℝ≥0 × Ω ↦
      3 * (f z.1 z.2 - Function.uncurry ⇑V.val z) ^ 2 +
      3 * (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2 +
      3 * (shiftedCellAvg T N d_pred 0 z.1 z.2) ^ 2) ν :=
    ((h1_i.const_mul 3).add (h2_i.const_mul 3)).add (h3_i.const_mul 3)
  have hle := integral_mono_ae h_lhs_i h_sum_i h_pt_ae
  have h_s1 := integral_add ((h1_i.const_mul 3).add (h2_i.const_mul 3)) (h3_i.const_mul 3)
  have h_s2 := integral_add (h1_i.const_mul 3) (h2_i.const_mul 3)
  simp only [Pi.add_apply] at h_s1 h_s2
  rw [h_s1, h_s2, integral_const_mul, integral_const_mul, integral_const_mul] at hle
  linarith


end CellAvgL2

end OptimizationDynamics.OptimalControl.Stochastic
