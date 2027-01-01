/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Skorokhod Reflection Map, Lipschitz Sharpness & Harrison–Reiman Oblique Reflection

Formalizes the 1D Skorokhod problem, exact uniqueness via minimality and flat-off
complementarity, exact `1`- and `2`-Lipschitz bounds with sharpness counterexample, half-normal
moments of reflected Brownian motion, and the 2D Harrison–Reiman oblique reflection operator
([karatzasshreve1991], Section 3.6; [kallenberg2021] — *note: `skorokhod1961` and
`harrisonreiman1981` are not yet in `docs/references.bib`*):

1. **1D Skorokhod reflection map `(z, k)` on `[0, ∞)`:**
   - `skReg y t := max 0 (sSup ((fun s ↦ -y s) '' Set.Icc 0 t))`, `skRefl y t := y t + skReg y t`.
   - `skReg_zero`, `skReg_mono`, `skRefl_nonneg`, `skReg_continuous`, `skReg_flat_off`,
     `skReg_minimal`, `skorokhod_unique`.
2. **Exact `1`- and `2`-Lipschitz continuity & sharpness of constant `2`:**
   - `skReg_one_lipschitz`: `|skReg y₁ t - skReg y₂ t| ≤ B`.
   - `skRefl_two_lipschitz`: `|skRefl y₁ t - skRefl y₂ t| ≤ 2 * B`.
   - `skRefl_sharp_constant_two`: explicit continuous paths with `‖y₁ - y₂‖_∞ = 1`
     attaining `|skRefl y₁ 2 - skRefl y₂ 2| = 2`.
3. **Half-normal moments of reflected Brownian motion (`|W_t| =^d S_t - W_t`):**
   - `half_normal_first_moment`: `∫ |w| ∂gaussianReal 0 t = √(2 t / π)`.
   - `half_normal_second_moment`: `∫ |w|² ∂gaussianReal 0 t = t`.
4. **Harrison–Reiman (1981) 2D oblique reflection (`R = I - Q`):**
   - `hrMap2_two_step_contraction`: exact factor `q₁ * q₂ < 1` on `[0, T]`.
   - `hrMap2_fixed_unique`: uniqueness of the 2D regulator when `q₁ * q₂ < 1`.
   - `hrMap2_nonunique_at_one`: infinitely many fixed points `(c, c)` (`c ≥ 0`) at `q₁ = q₂ = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.SkorokhodReflection

/-! ### 1. The 1D Skorokhod problem & exact uniqueness -/

/-- Skorokhod regulator (pushing process) `k(t) = max(0, sup_{s ∈ [0, t]} (-y(s)))`. -/
def skReg (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  max 0 (sSup ((fun s ↦ -y s) '' Set.Icc 0 t))

/-- Skorokhod reflected path `z(t) = y(t) + k(t)`. -/
def skRefl (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  y t + skReg y t

private lemma neg_image_bddAbove {y : ℝ≥0 → ℝ} (hy : Continuous y) (t : ℝ≥0) :
    BddAbove ((fun s ↦ -y s) '' Set.Icc 0 t) :=
  (isCompact_Icc.image hy.neg).bddAbove

private lemma neg_image_nonempty (y : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ((fun s ↦ -y s) '' Set.Icc 0 t).Nonempty :=
  ⟨-y 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩

/-- `skReg y 0 = 0` whenever `y 0 ≥ 0`. -/
theorem skReg_zero {y : ℝ≥0 → ℝ} (h0 : 0 ≤ y 0) : skReg y 0 = 0 := by
  unfold skReg
  have himg : ((fun s ↦ -y s) '' Set.Icc 0 (0 : ℝ≥0)) = {-y 0} := by
    simp [Set.Icc_self]
  rw [himg, csSup_singleton, max_eq_left (by linarith)]

/-- `skReg y` is nondecreasing for every continuous path `y`. -/
theorem skReg_mono {y : ℝ≥0 → ℝ} (hy : Continuous y) : Monotone (skReg y) := fun s t hst ↦ by
  unfold skReg
  refine max_le_max_left 0 ?_
  exact csSup_le_csSup (neg_image_bddAbove hy t) (neg_image_nonempty y s)
    (Set.image_mono (Set.Icc_subset_Icc_right hst))

/-- `skReg y t ≥ 0` unconditionally. -/
theorem skReg_nonneg (y : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ skReg y t := le_max_left _ _

/-- `-y s ≤ skReg y t` for all `s ∈ [0, t]` when `y` is continuous. -/
theorem neg_le_skReg {y : ℝ≥0 → ℝ} (hy : Continuous y) {s t : ℝ≥0} (hs : s ≤ t) :
    -y s ≤ skReg y t :=
  (le_csSup (neg_image_bddAbove hy t) ⟨s, ⟨bot_le, hs⟩, rfl⟩).trans (le_max_right _ _)

/-- **Nonnegativity:** `skRefl y t ≥ 0` for all `t : ℝ≥0` when `y` is continuous. -/
theorem skRefl_nonneg {y : ℝ≥0 → ℝ} (hy : Continuous y) (t : ℝ≥0) : 0 ≤ skRefl y t := by
  unfold skRefl; linarith [neg_le_skReg hy (le_refl t)]

/-- **Continuity of the Skorokhod regulator** `skReg y` for continuous `y`. -/
theorem skReg_continuous {y : ℝ≥0 → ℝ} (hy : Continuous y) : Continuous (skReg y) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have huc : UniformContinuousOn y (Set.Icc 0 (t + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hy.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (by linarith)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs ↦ ?_⟩
  have hst_d : dist s t < δ := lt_of_lt_of_le hs (min_le_left _ _)
  have hst_1 : dist s t < 1 := lt_of_lt_of_le hs (min_le_right _ _)
  have hs_le : s ≤ t + 1 := by
    rw [NNReal.dist_eq] at hst_1
    exact NNReal.coe_le_coe.mp
      (by rw [NNReal.coe_add, NNReal.coe_one]; linarith [(abs_lt.mp hst_1).2])
  have hstep : ∀ a b : ℝ≥0, a ≤ b → b ≤ t + 1 → dist b a < δ →
      skReg y b - skReg y a ≤ ε / 2 := fun a b hab hbt hba ↦ by
    have hsup : sSup ((fun u ↦ -y u) '' Set.Icc 0 b) ≤
        max (sSup ((fun u ↦ -y u) '' Set.Icc 0 a)) (-y a + ε / 2) := by
      refine csSup_le (neg_image_nonempty y b) ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u a with hua | hau
      · exact (le_csSup (neg_image_bddAbove hy a) ⟨u, ⟨bot_le, hua⟩, rfl⟩).trans
          (le_max_left _ _)
      · have hud : dist u a < δ := by
          have : dist u a ≤ dist b a := by
            rw [NNReal.dist_eq, NNReal.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hau)),
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
            linarith [NNReal.coe_le_coe.mpr hu.2]
          exact lt_of_le_of_lt this hba
        have hy_d : dist (y u) (y a) < ε / 2 :=
          hdist u ⟨bot_le, hu.2.trans hbt⟩ a ⟨bot_le, hab.trans hbt⟩ hud
        rw [Real.dist_eq] at hy_d
        exact (by linarith [(abs_lt.mp hy_d).1] : -y u ≤ -y a + ε / 2).trans (le_max_right _ _)
    unfold skReg
    have ha_le : -y a ≤ skReg y a := neg_le_skReg hy le_rfl
    have hmax : max 0 (sSup ((fun u ↦ -y u) '' Set.Icc 0 b)) ≤ skReg y a + ε / 2 := by
      refine max_le (by linarith [skReg_nonneg y a]) (hsup.trans (max_le ?_ ?_))
      · have h1 : sSup ((fun u ↦ -y u) '' Set.Icc 0 a) ≤ skReg y a := le_max_right _ _
        linarith
      · linarith
    exact (sub_le_iff_le_add).mpr (by simpa [skReg, add_comm] using hmax)
  rw [Real.dist_eq]
  rcases le_total s t with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr (skReg_mono hy hle))]
    have := hstep s t hle (by exact le_add_of_nonneg_right bot_le) (by rwa [dist_comm])
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (skReg_mono hy hge))]
    have := hstep t s hge hs_le hst_d
    linarith

/-- **Complementarity (flat-off property):** if `skRefl y u > 0` for all `u ∈ [s, t]`
(`s ≤ t`), then `skReg y t = skReg y s`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.6.14 (Flat-off complementarity of the 1D Skorokhod regulator)"
  (relation := adapted)]
theorem skReg_flat_off {y : ℝ≥0 → ℝ} (hy : Continuous y) {s t : ℝ≥0} (hst : s ≤ t)
    (hpos : ∀ u ∈ Set.Icc s t, 0 < skRefl y u) :
    skReg y t = skReg y s := by
  refine le_antisymm ?_ (skReg_mono hy hst)
  unfold skReg
  refine max_le (skReg_nonneg y s) ?_
  have hcomp : IsCompact ((fun u ↦ -y u) '' Set.Icc s t) := isCompact_Icc.image hy.neg
  have hne : ((fun u ↦ -y u) '' Set.Icc s t).Nonempty := ⟨-y s, s, ⟨le_rfl, hst⟩, rfl⟩
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
  have hlt : -y u₀ < skReg y t := by
    have hp := hpos u₀ hu₀
    have h1 : 0 < y u₀ + skReg y u₀ := hp
    have h2 : skReg y u₀ ≤ skReg y t := skReg_mono hy hu₀.2
    linarith
  refine csSup_le (neg_image_nonempty y t) ?_
  rintro _ ⟨u, hu, rfl⟩
  rcases le_total u s with hus | hsu
  · exact neg_le_skReg hy hus
  · have hle_u₀ : -y u ≤ -y u₀ := hmax ⟨u, ⟨hsu, hu.2⟩, rfl⟩
    by_contra hgt; push Not at hgt
    have hsup_eq : sSup ((fun v ↦ -y v) '' Set.Icc 0 t) ≤ -y u₀ := by
      refine csSup_le (neg_image_nonempty y t) ?_
      rintro _ ⟨v, hv, rfl⟩
      rcases le_total v s with hvs | hsv
      · exact (neg_le_skReg hy hvs).trans (hgt.le.trans hle_u₀)
      · exact hmax ⟨v, ⟨hsv, hv.2⟩, rfl⟩
    have hsk : skReg y t ≤ -y u₀ := by
      unfold skReg; exact max_le ((skReg_nonneg y s).trans (hgt.le.trans hle_u₀)) hsup_eq
    linarith

/-- **Exact minimality:** for any nondecreasing `k' : ℝ≥0 → ℝ` with `k' 0 ≥ 0` and
`∀ u ≤ t, 0 ≤ y u + k' u`, we have `skReg y t ≤ k' t`. -/
theorem skReg_minimal {y k' : ℝ≥0 → ℝ} (hk'_mono : Monotone k') (hk'0 : 0 ≤ k' 0)
    {t : ℝ≥0} (hge : ∀ u ≤ t, 0 ≤ y u + k' u) :
    skReg y t ≤ k' t := by
  unfold skReg
  refine max_le (hk'0.trans (hk'_mono bot_le)) ?_
  refine csSup_le (neg_image_nonempty y t) ?_
  rintro _ ⟨u, hu, rfl⟩
  linarith [hge u hu.2, hk'_mono hu.2]

/-- **Exact uniqueness of the 1D Skorokhod problem** (Karatzas–Shreve Thm. 3.6.14):
any pair `(y + k', k')` with `k'` continuous, nondecreasing, `k' 0 = 0`, `y + k' ≥ 0`,
and satisfying the flat-off condition equals `(skRefl y, skReg y)` identically.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.6.14 (Uniqueness of the 1D Skorokhod reflection problem)" (relation := adapted)]
theorem skorokhod_unique {y k' : ℝ≥0 → ℝ} (hy : Continuous y) (hk'_cont : Continuous k')
    (hk'_mono : Monotone k') (hk'0 : k' 0 = 0)
    (hnn : ∀ t, 0 ≤ y t + k' t)
    (hflat : ∀ s t : ℝ≥0, s ≤ t → (∀ u ∈ Set.Icc s t, 0 < y u + k' u) → k' t = k' s) :
    (∀ t, k' t = skReg y t) ∧ (∀ t, y t + k' t = skRefl y t) := by
  have hk_eq : ∀ t, k' t = skReg y t := fun t ↦ by
    refine le_antisymm ?_ (skReg_minimal hk'_mono hk'0.symm.le fun u _ ↦ hnn u)
    let S : Set ℝ≥0 := {u ∈ Set.Icc 0 t | y u + k' u = 0}
    by_cases hSne : S.Nonempty
    · have hSclosed : IsClosed S :=
        isClosed_Icc.inter (isClosed_eq (hy.add hk'_cont) continuous_const)
      have hSbdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
      let s : ℝ≥0 := sSup S
      have hs_mem : s ∈ S := hSclosed.csSup_mem hSne hSbdd
      have hks : k' s = -y s := by linarith [hs_mem.2]
      have hle_t : k' s ≤ skReg y t := by rw [hks]; exact neg_le_skReg hy hs_mem.1.2
      have hpos_open : ∀ u ∈ Set.Ioc s t, 0 < y u + k' u := fun u hu ↦ by
        refine lt_of_le_of_ne (hnn u) fun h0 ↦ ?_
        have hmem : u ∈ S := ⟨⟨bot_le, hu.2⟩, h0.symm⟩
        exact not_le_of_gt hu.1 (le_csSup hSbdd hmem)
      rcases eq_or_lt_of_le hs_mem.1.2 with hst | hst
      · rw [hst] at hle_t; exact hle_t
      · have hseq : ∀ n : ℕ, k' t = k' (s + (t - s) / ((n : ℝ≥0) + 2)) := fun n ↦ by
          have hpos_ts : 0 < (t - s : ℝ≥0) := tsub_pos_of_lt hst
          have hε_pos : 0 < (t - s) / ((n : ℝ≥0) + 2) := div_pos hpos_ts (by positivity)
          have hε_le : (t - s) / ((n : ℝ≥0) + 2) ≤ t - s := by
            refine div_le_self hpos_ts.le ?_
            change (1 : ℝ) ≤ (n : ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle_t' : s + (t - s) / ((n : ℝ≥0) + 2) ≤ t := by
            calc s + (t - s) / ((n : ℝ≥0) + 2) ≤ s + (t - s) := add_le_add le_rfl hε_le
              _ = t := add_tsub_cancel_of_le hst.le
          refine hflat _ t hle_t' fun u hu ↦ hpos_open u ⟨?_, hu.2⟩
          exact lt_of_lt_of_le (lt_add_of_pos_right s hε_pos) hu.1
        have hlim : Tendsto (fun n : ℕ ↦ s + (t - s) / ((n : ℝ≥0) + 2)) atTop (𝓝 s) := by
          have h0 : Tendsto (fun n : ℕ ↦ ((t - s : ℝ≥0) : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              h1.congr fun n ↦ by change 1 / (((n + 1 : ℕ) : ℝ) + 1) = _; push_cast; ring
            simpa [div_eq_mul_inv] using h2.const_mul ((t - s : ℝ≥0) : ℝ)
          rw [Metric.tendsto_atTop] at h0 ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := h0 ε hε
          refine ⟨N, fun n hn ↦ ?_⟩
          have hd := hN n hn
          rw [Real.dist_eq] at hd; rw [NNReal.dist_eq]
          simpa using hd
        have hk_lim : Tendsto (fun n : ℕ ↦ k' (s + (t - s) / ((n : ℝ≥0) + 2))) atTop (𝓝 (k' s)) :=
          hk'_cont.continuousAt.tendsto.comp hlim
        have heq_t : k' t = k' s :=
          tendsto_nhds_unique (tendsto_const_nhds.congr hseq) hk_lim
        rw [heq_t]; exact hle_t
    · have hpos : ∀ u ∈ Set.Icc (0 : ℝ≥0) t, 0 < y u + k' u := fun u hu ↦
        lt_of_le_of_ne (hnn u) fun h0 ↦ hSne ⟨u, hu, h0.symm⟩
      rw [hflat 0 t bot_le hpos, hk'0]
      exact skReg_nonneg y t
  exact ⟨hk_eq, fun t ↦ by unfold skRefl; rw [hk_eq t]⟩

/-! ### 2. Exact `1`- and `2`-Lipschitz continuity & sharpness of constant `2` -/

/-- **`1`-Lipschitz continuity of the Skorokhod regulator** in the uniform norm on `[0, t]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (1-Lipschitz continuity of the Skorokhod regulator)" (relation := adapted)]
theorem skReg_one_lipschitz {y₁ y₂ : ℝ≥0 → ℝ} (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    {t : ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ s ∈ Set.Icc 0 t, |y₁ s - y₂ s| ≤ B) :
    |skReg y₁ t - skReg y₂ t| ≤ B := by
  have hhalf : ∀ {a b : ℝ≥0 → ℝ}, Continuous a → Continuous b →
      (∀ s ∈ Set.Icc 0 t, |a s - b s| ≤ B) → skReg a t - skReg b t ≤ B :=
    fun {a b} _ hb h ↦ by
      unfold skReg
      have hsup : sSup ((fun s ↦ -a s) '' Set.Icc 0 t) ≤ skReg b t + B := by
        refine csSup_le (neg_image_nonempty a t) ?_
        rintro _ ⟨s, hs, rfl⟩
        have hd := (abs_le.mp (h s hs)).1
        linarith [neg_le_skReg hb hs.2]
      have hmax : max 0 (sSup ((fun s ↦ -a s) '' Set.Icc 0 t)) ≤ skReg b t + B :=
        max_le (by linarith [skReg_nonneg b t]) hsup
      exact (sub_le_iff_le_add).mpr (by simpa [skReg, add_comm] using hmax)
  rw [abs_le]
  refine ⟨?_, hhalf hy₁ hy₂ hbd⟩
  have h2 := hhalf hy₂ hy₁ fun s hs ↦ by rw [abs_sub_comm]; exact hbd s hs
  linarith

/-- **`2`-Lipschitz continuity of the Skorokhod reflection map** in the uniform norm on `[0, t]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (2-Lipschitz continuity of the Skorokhod reflection map)" (relation := adapted)]
theorem skRefl_two_lipschitz {y₁ y₂ : ℝ≥0 → ℝ} (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    {t : ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ s ∈ Set.Icc 0 t, |y₁ s - y₂ s| ≤ B) :
    |skRefl y₁ t - skRefl y₂ t| ≤ 2 * B := by
  unfold skRefl
  have h1 := hbd t ⟨bot_le, le_rfl⟩
  have h2 := skReg_one_lipschitz hy₁ hy₂ hB hbd
  calc |(y₁ t + skReg y₁ t) - (y₂ t + skReg y₂ t)|
      = |(y₁ t - y₂ t) + (skReg y₁ t - skReg y₂ t)| := by congr 1; ring
    _ ≤ |y₁ t - y₂ t| + |skReg y₁ t - skReg y₂ t| := abs_add_le _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- **Sharpness of the Lipschitz constant `2`:**
for `y₁(t) = if t ≤ 1 then -t else min 1 (2 t - 3)` and `y₂(t) = 0`, we have
`y₁, y₂` continuous, `y₁ 0 = y₂ 0 = 0`, `∀ t, |y₁ t - y₂ t| ≤ 1`, and
**`|skRefl y₁ 2 - skRefl y₂ 2| = 2`**.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (Sharpness of the Lipschitz constant 2 for Skorokhod reflection)"
  (relation := adapted)]
theorem skRefl_sharp_constant_two :
    let y₁ : ℝ≥0 → ℝ := fun t ↦ if (t : ℝ) ≤ 1 then -(t : ℝ) else min 1 (2 * (t : ℝ) - 3)
    let y₂ : ℝ≥0 → ℝ := fun _ ↦ 0
    Continuous y₁ ∧
    (∀ t : ℝ≥0, |y₁ t - y₂ t| ≤ 1) ∧
    |skRefl y₁ 2 - skRefl y₂ 2| = 2 := by
  intro y₁ y₂
  have hy₁_cont : Continuous y₁ := by
    have hc : Continuous fun t : ℝ≥0 ↦
        if (t : ℝ) ≤ 1 then -(t : ℝ) else min 1 (2 * (t : ℝ) - 3) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
        fun t ht ↦ by rw [ht]; norm_num
    exact hc
  have hbd : ∀ t : ℝ≥0, |y₁ t - y₂ t| ≤ 1 := fun t ↦ by
    dsimp only [y₁, y₂]; rw [sub_zero]
    split_ifs with h
    · rw [abs_neg, abs_of_nonneg t.coe_nonneg]; exact h
    · push Not at h; rw [abs_le]; constructor
      · exact le_min (by norm_num) (by linarith)
      · exact min_le_left _ _
  have hk₁ : skReg y₁ 2 = 1 := by
    refine le_antisymm ?_ ?_
    · unfold skReg
      refine max_le (by norm_num) (csSup_le (neg_image_nonempty y₁ 2) ?_)
      rintro _ ⟨s, _, rfl⟩
      linarith [(abs_le.mp (hbd s)).1]
    · have h1 : -y₁ 1 ≤ skReg y₁ 2 := neg_le_skReg hy₁_cont (by norm_num : (1 : ℝ≥0) ≤ 2)
      have hy1 : y₁ 1 = -1 := by dsimp only [y₁]; norm_num
      linarith
  have hk₂ : skReg y₂ 2 = 0 := by
    unfold skReg
    have himg : ((fun _ : ℝ≥0 ↦ -(0 : ℝ)) '' Set.Icc 0 (2 : ℝ≥0)) = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_Icc, neg_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · intro hr; exact ⟨0, by norm_num, hr.symm⟩
    rw [himg, csSup_singleton, max_self]
  have hy₁2 : y₁ 2 = 1 := by dsimp only [y₁]; norm_num
  refine ⟨hy₁_cont, hbd, ?_⟩
  unfold skRefl; rw [hk₁, hk₂, hy₁2]; dsimp only [y₂]; norm_num

/-! ### 3. Half-normal moments of reflected Brownian motion (`|W_t| =^d S_t - W_t`) -/

/-- **Exact first moment of reflected Brownian motion:**
`∫ |w| ∂gaussianReal 0 t = √(2 t / π)` for all `t : ℝ≥0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (Exact first moment √(2t/π) of reflected Brownian motion)" (relation := adapted)]
theorem half_normal_first_moment (t : ℝ≥0) :
    ∫ w : ℝ, |w| ∂(gaussianReal 0 t) = Real.sqrt (2 * (t : ℝ) / Real.pi) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [gaussianReal_zero_var]
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) ht0,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 t) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hrew : (fun w : ℝ ↦ (gaussianPDF 0 t w).toReal • |w|) =
      fun w : ℝ ↦ (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
        (|w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) := by
    ext w
    simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, sub_zero]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    ring
  rw [hrew, integral_const_mul]
  have hpos_int : ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) = (t : ℝ) := by
    have hd : ∀ w : ℝ, HasDerivAt (fun x ↦ -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ))))
        (w * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) w := fun w ↦ by
      have h1 := ((((hasDerivAt_pow 2 w).neg).div_const (2 * (t : ℝ))).exp).const_mul (-(t : ℝ))
      exact h1.congr_deriv (by dsimp only [Pi.neg_apply]; field_simp [ht_pos.ne']; ring)
    have hlim : Tendsto (fun x : ℝ ↦ -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ)))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hbot : Tendsto (fun x : ℝ ↦ -x ^ 2 / (2 * (t : ℝ))) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
      simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(t : ℝ))
    have hint : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
        (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (by fun_prop : Continuous fun x : ℝ ↦
          -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ)))).continuousWithinAt
        (fun w _ ↦ hd w)
        (fun w hw ↦ mul_nonneg hw.le (Real.exp_pos _).le) hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ ↦ hd w) hint hlim
    simpa using h
  have h1_int : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
      (Set.Ioi 0) volume := by
    have hd : ∀ w : ℝ, HasDerivAt (fun x ↦ -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ))))
        (w * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) w := fun w ↦ by
      have h1 := ((((hasDerivAt_pow 2 w).neg).div_const (2 * (t : ℝ))).exp).const_mul (-(t : ℝ))
      exact h1.congr_deriv (by dsimp only [Pi.neg_apply]; field_simp [ht_pos.ne']; ring)
    have hlim : Tendsto (fun x : ℝ ↦ -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ)))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hbot : Tendsto (fun x : ℝ ↦ -x ^ 2 / (2 * (t : ℝ))) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
      simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(t : ℝ))
    exact integrableOn_Ioi_deriv_of_nonneg
      (by fun_prop : Continuous fun x : ℝ ↦
        -(t : ℝ) * Real.exp (-x ^ 2 / (2 * (t : ℝ)))).continuousWithinAt
      (fun w _ ↦ hd w) (fun w hw ↦ mul_nonneg hw.le (Real.exp_pos _).le) hlim
  have h2_int : IntegrableOn (fun w : ℝ ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
      (Set.Ioi 0) volume :=
    h1_int.congr_fun (fun w hw ↦ by dsimp only; rw [abs_of_pos hw]) measurableSet_Ioi
  have h3_int : IntegrableOn (fun w : ℝ ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
      (Set.Iio 0) volume := by
    have hneg_eq : Set.Iio (0 : ℝ) = -Set.Ioi 0 := by ext w; simp
    rw [hneg_eq]
    exact (h2_int.comp_neg).congr_fun (fun w _ ↦ by simp [abs_neg]) measurableSet_Ioi.neg
  have h4_int : IntegrableOn (fun w : ℝ ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
      (Set.Iic 0) volume :=
    h3_int.congr_set_ae Iio_ae_eq_Iic.symm
  have heven : ∫ w : ℝ, |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
      2 * ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) := by
    have hcomp : ∫ w : ℝ, |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
        (∫ w in Set.Iic (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) +
        (∫ w in Set.Ioi (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h4_int h2_int,
        Set.Iic_union_Ioi, setIntegral_univ]
    have hpos_eq : ∫ w in Set.Ioi (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
        ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by rw [abs_of_pos hw]
    have hneg_eq : ∫ w in Set.Iic (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
        ∫ w in Set.Ioi (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) := by
      have hsub := integral_comp_neg_Ioi
        (f := fun w : ℝ ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) 0
      simp only [neg_zero, abs_neg, neg_sq] at hsub
      exact hsub.symm
    rw [hcomp, hneg_eq, hpos_eq]; ring
  rw [heven, hpos_int]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi * (t : ℝ)) * Real.sqrt (2 * (t : ℝ) / Real.pi) =
      2 * (t : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * Real.pi * (t : ℝ) * (2 * (t : ℝ) / Real.pi) = (2 * (t : ℝ)) ^ 2 := by
      field_simp [hpi.ne']
    rw [this, Real.sqrt_sq (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (t : ℝ))).ne']
  linarith

/-- **Exact second moment of reflected Brownian motion:** `∫ |w|² ∂gaussianReal 0 t = t`. -/
theorem half_normal_second_moment (t : ℝ≥0) :
    ∫ w : ℝ, |w| ^ 2 ∂(gaussianReal 0 t) = (t : ℝ) := by
  simp_rw [sq_abs]
  have hv := variance_id_gaussianReal (μ := 0) (v := t)
  rw [variance_eq_integral aemeasurable_id] at hv
  change ∫ w : ℝ, (w - ∫ x : ℝ, x ∂gaussianReal 0 t) ^ 2 ∂gaussianReal 0 t = _ at hv
  rw [integral_id_gaussianReal] at hv
  simpa using hv

/-! ### 4. Harrison–Reiman (1981) 2D oblique reflection operator -/

/-- The 2D Harrison–Reiman oblique reflection operator for `R = I - Q` with
`Q = [[0, q₁], [q₂, 0]]`. -/
def hrMap2 (q₁ q₂ : ℝ) (y₁ y₂ : ℝ≥0 → ℝ) (k : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :
    (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) :=
  (fun t ↦ skReg (fun s ↦ y₁ s - q₁ * k.2 s) t,
   fun t ↦ skReg (fun s ↦ y₂ s - q₂ * k.1 s) t)

/-- **Harrison–Reiman two-step contraction** with exact factor `q₁ * q₂` on `[0, T]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (Harrison–Reiman two-step contraction for 2D oblique reflection)"
  (relation := adapted)]
theorem hrMap2_two_step_contraction {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    {y₁ y₂ : ℝ≥0 → ℝ} (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    {k k' : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)}
    (hk₁ : Continuous k.1) (hk₂ : Continuous k.2)
    (hk'₁ : Continuous k'.1) (hk'₂ : Continuous k'.2)
    {T : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ s ∈ Set.Icc 0 T, |k.1 s - k'.1 s| ≤ B)
    (h2 : ∀ s ∈ Set.Icc 0 T, |k.2 s - k'.2 s| ≤ B) :
    ∀ t ∈ Set.Icc 0 T,
      |(hrMap2 q₁ q₂ y₁ y₂ (hrMap2 q₁ q₂ y₁ y₂ k)).1 t -
        (hrMap2 q₁ q₂ y₁ y₂ (hrMap2 q₁ q₂ y₁ y₂ k')).1 t| ≤ q₁ * q₂ * B ∧
      |(hrMap2 q₁ q₂ y₁ y₂ (hrMap2 q₁ q₂ y₁ y₂ k)).2 t -
        (hrMap2 q₁ q₂ y₁ y₂ (hrMap2 q₁ q₂ y₁ y₂ k')).2 t| ≤ q₁ * q₂ * B := by
  have hstep1_1 : ∀ s ∈ Set.Icc 0 T,
      |(hrMap2 q₁ q₂ y₁ y₂ k).1 s - (hrMap2 q₁ q₂ y₁ y₂ k').1 s| ≤ q₁ * B := fun s hs ↦
    skReg_one_lipschitz (hy₁.sub (continuous_const.mul hk₂)) (hy₁.sub (continuous_const.mul hk'₂))
      (mul_nonneg hq₁ hB) fun u hu ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        rw [show (y₁ u - q₁ * k.2 u) - (y₁ u - q₁ * k'.2 u) = -q₁ * (k.2 u - k'.2 u) by ring,
          abs_mul, abs_neg, abs_of_nonneg hq₁]
        exact mul_le_mul_of_nonneg_left (h2 u ⟨bot_le, hu.2.trans hs.2⟩) hq₁
  have hstep1_2 : ∀ s ∈ Set.Icc 0 T,
      |(hrMap2 q₁ q₂ y₁ y₂ k).2 s - (hrMap2 q₁ q₂ y₁ y₂ k').2 s| ≤ q₂ * B := fun s hs ↦
    skReg_one_lipschitz (hy₂.sub (continuous_const.mul hk₁)) (hy₂.sub (continuous_const.mul hk'₁))
      (mul_nonneg hq₂ hB) fun u hu ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        rw [show (y₂ u - q₂ * k.1 u) - (y₂ u - q₂ * k'.1 u) = -q₂ * (k.1 u - k'.1 u) by ring,
          abs_mul, abs_neg, abs_of_nonneg hq₂]
        exact mul_le_mul_of_nonneg_left (h1 u ⟨bot_le, hu.2.trans hs.2⟩) hq₂
  intro t ht
  constructor
  · have := skReg_one_lipschitz
      (hy₁.sub (continuous_const.mul (skReg_continuous (hy₂.sub (continuous_const.mul hk₁)))))
      (hy₁.sub (continuous_const.mul (skReg_continuous (hy₂.sub (continuous_const.mul hk'₁)))))
      (mul_nonneg hq₁ (mul_nonneg hq₂ hB)) fun u hu ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, hrMap2]
        rw [show (y₁ u - q₁ * skReg (y₂ - (fun _ ↦ q₂) * k.1) u) -
            (y₁ u - q₁ * skReg (y₂ - (fun _ ↦ q₂) * k'.1) u) =
            -q₁ * (skReg (y₂ - (fun _ ↦ q₂) * k.1) u -
              skReg (y₂ - (fun _ ↦ q₂) * k'.1) u) by ring,
          abs_mul, abs_neg, abs_of_nonneg hq₁]
        exact mul_le_mul_of_nonneg_left (hstep1_2 u ⟨bot_le, hu.2.trans ht.2⟩) hq₁
    dsimp only [hrMap2]
    exact this.trans_eq (by ring)
  · have := skReg_one_lipschitz
      (hy₂.sub (continuous_const.mul (skReg_continuous (hy₁.sub (continuous_const.mul hk₂)))))
      (hy₂.sub (continuous_const.mul (skReg_continuous (hy₁.sub (continuous_const.mul hk'₂)))))
      (mul_nonneg hq₂ (mul_nonneg hq₁ hB)) fun u hu ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, hrMap2]
        rw [show (y₂ u - q₂ * skReg (y₁ - (fun _ ↦ q₁) * k.2) u) -
            (y₂ u - q₂ * skReg (y₁ - (fun _ ↦ q₁) * k'.2) u) =
            -q₂ * (skReg (y₁ - (fun _ ↦ q₁) * k.2) u -
              skReg (y₁ - (fun _ ↦ q₁) * k'.2) u) by ring,
          abs_mul, abs_neg, abs_of_nonneg hq₂]
        exact mul_le_mul_of_nonneg_left (hstep1_1 u ⟨bot_le, hu.2.trans ht.2⟩) hq₂
    dsimp only [hrMap2]
    exact this.trans_eq (by ring)

/-- **Sharp counterexample — non-uniqueness of oblique reflection at `ρ(Q) = 1`:**
for `q₁ = q₂ = 1` and `y₁ = y₂ = 0`, EVERY constant pair `(c, c)` with `c ≥ 0` is a fixed
point of `hrMap2 1 1 0 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.6 (Non-uniqueness of 2D oblique reflection when ρ(Q) = 1)" (relation := adapted)]
theorem hrMap2_nonunique_at_one {c : ℝ} (hc : 0 ≤ c) :
    hrMap2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ c, fun _ ↦ c) =
      (fun _ ↦ c, fun _ ↦ c) := by
  have hsk : ∀ t : ℝ≥0, skReg (fun _ ↦ -c) t = c := fun t ↦ by
    unfold skReg
    have himg : ((fun _ : ℝ≥0 ↦ -(-c)) '' Set.Icc 0 t) = {c} := by
      ext r; simp only [Set.mem_image, Set.mem_Icc, neg_neg, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · intro hr; exact ⟨0, ⟨le_rfl, bot_le⟩, hr.symm⟩
    rw [himg, csSup_singleton, max_eq_right hc]
  ext t <;> simp [hrMap2, hsk]

end OptimizationDynamics.Probability.SkorokhodReflection
