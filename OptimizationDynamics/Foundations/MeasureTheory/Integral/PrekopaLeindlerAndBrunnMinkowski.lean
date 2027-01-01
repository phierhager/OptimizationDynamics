/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Prékopa–Leindler, Brunn–Minkowski, Minkowski Content Isoperimetric & Marginal Log-Concavity

Unconditional convex-geometric integral inequalities at maximal Mathlib generality:
arbitrary finite-dimensional real normed space `E`, arbitrary Borel σ-algebra, and arbitrary
additive Haar measure `μ : Measure E` (`[μ.IsAddHaarMeasure]`), with ZERO `C¹`, quantile,
or sum-set measurability hypotheses!

1. **1D Brunn–Minkowski & Prékopa–Leindler** (Gardner's level-set proof):
   - `brunn_minkowski_1d`: `volume A + volume B ≤ volume (A + B)` for all nonempty measurable
     `A, B : Set ℝ` (outer measure `volume (A + B)` — no measurability of `A + B` needed).
   - `prekopa_leindler_1d`: `(∫⁻ f) ^ (1 - lam) * (∫⁻ g) ^ lam ≤ ∫⁻ h` for all measurable
     `f, g, h : ℝ → ℝ≥0∞` and `lam ∈ Ioo 0 1`.

2. **`d`-Dimensional Prékopa–Leindler on Any `(E, μ)`**:
   - `prekopa_leindler_pi`: induction on `d : ℕ` via `volume_preserving_piFinSuccAbove`.
   - `prekopa_leindler`: transported to any `[NormedAddCommGroup E] [NormedSpace ℝ E]
     [FiniteDimensional ℝ E]` and any `[μ.IsAddHaarMeasure]`.

3. **Multiplicative & Additive Brunn–Minkowski on Any `(E, μ)`**:
   - `brunn_minkowski_mul`: `μ A ^ (1 - lam) * μ B ^ lam ≤ μ ((1 - lam) • A + lam • B)`.
   - `brunn_minkowski_add`: `μ A ^ (1 / d : ℝ) + μ B ^ (1 / d : ℝ) ≤ μ (A + B) ^ (1 / d : ℝ)`
     for ALL nonempty measurable `A, B : Set E` (including `μ = 0` and `μ = ⊤`).

4. **Sharp Minkowski Content Isoperimetric Inequality & Prékopa Marginal Log-Concavity**:
   - `minkowski_isoperimetric_lower_bound`: for every `ε > 0`,
     `d * μ (Metric.ball 0 1)^(1/d) * μ A^((d-1)/d) ≤ (μ (A + Metric.ball 0 ε) - μ A) / ε`.
   - `minkowski_content_isoperimetric`: `liminf_{ε → 0⁺}` lower bound.
   - `prekopa_marginal_logConcave`: marginals of measurable log-concave functions on `E × F`
     are log-concave on `E`.

## References
* Existing keys in `docs/references.bib`: `evans2010`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace OptimizationDynamics.Foundations.MeasureTheory.PrekopaLeindlerAndBrunnMinkowski

/-! ### Part 1: 1D Brunn–Minkowski & Prékopa–Leindler (Gardner 2002) -/

private lemma exists_isCompact_subset_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hA : MeasurableSet A) {r : ℝ≥0∞} (hr : r < μ A) :
    ∃ K ⊆ A, IsCompact K ∧ r < μ K := by
  have hunion : A = ⋃ k : ℕ, A ∩ Metric.closedBall (0 : E) k := by
    ext x; simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hx ↦ ⟨Nat.ceil ‖x‖, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hmono : Monotone fun k : ℕ ↦ A ∩ Metric.closedBall (0 : E) k := fun m n hmn _ hx ↦
    ⟨hx.1, Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hx.2⟩
  have hsup : ⨆ k : ℕ, μ (A ∩ Metric.closedBall (0 : E) k) = μ A := by
    rw [← hmono.measure_iUnion, ← hunion]
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp (hsup.symm ▸ hr)
  set B := A ∩ Metric.closedBall (0 : E) k
  have hB_meas : MeasurableSet B := hA.inter Metric.isClosed_closedBall.measurableSet
  have hB_fin : μ B ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right)
      (isCompact_closedBall (0 : E) k).measure_lt_top).ne
  set ε : ℝ≥0∞ := (μ B - r) / 2
  have hε0 : ε ≠ 0 := by
    have hpos : 0 < μ B - r := tsub_pos_of_lt hk
    exact (ENNReal.div_pos hpos.ne' (by norm_num)).ne'
  obtain ⟨K, hKB, hKc, hK_lt⟩ := hB_meas.exists_isClosed_lt_add hB_fin hε0
  refine ⟨K, hKB.trans inter_subset_left,
    (isCompact_closedBall (0 : E) k).of_isClosed_subset hKc (hKB.trans inter_subset_right), ?_⟩
  by_contra hle; push Not at hle
  have hsum : μ K + ε ≤ μ B := by
    have hr_fin : r ≠ ⊤ := (lt_of_lt_of_le hk le_top).ne
    calc μ K + ε ≤ r + (μ B - r) :=
          add_le_add hle (by
            calc (μ B - r) / 2 ≤ (μ B - r) / 1 := ENNReal.div_le_div_left (by norm_num) _
              _ = μ B - r := div_one _)
      _ = μ B := add_tsub_cancel_of_le hk.le
  exact not_lt_of_ge hsum hK_lt

private lemma brunn_minkowski_1d_compact {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) := by
  set a : ℝ := sSup K
  set b : ℝ := sInf L
  have ha_mem : a ∈ K := hK.isClosed.csSup_mem hKne hK.bddAbove
  have hb_mem : b ∈ L := hL.isClosed.csInf_mem hLne hL.bddBelow
  let K' : Set ℝ := (fun x ↦ x + (-a)) '' K
  let L' : Set ℝ := (fun y ↦ y + (-b)) '' L
  have h0K : (0 : ℝ) ∈ K' := ⟨a, ha_mem, by ring⟩
  have h0L : (0 : ℝ) ∈ L' := ⟨b, hb_mem, by ring⟩
  have hK'_le : ∀ x ∈ K', x ≤ 0 := by
    rintro _ ⟨u, hu, rfl⟩; linarith [le_csSup hK.bddAbove hu]
  have hL'_ge : ∀ y ∈ L', 0 ≤ y := by
    rintro _ ⟨v, hv, rfl⟩; linarith [csInf_le hL.bddBelow hv]
  have hunion_sub : K' ∪ L' ⊆ K' + L' := by
    rintro z (hz | hz)
    · exact ⟨z, hz, 0, h0L, add_zero z⟩
    · exact ⟨0, h0K, z, hz, zero_add z⟩
  have hinter_sub : K' ∩ L' ⊆ {0} := fun z ⟨hzK, hzL⟩ ↦
    le_antisymm (hK'_le z hzK) (hL'_ge z hzL)
  have hinter_zero : volume (K' ∩ L') = 0 :=
    measure_mono_null hinter_sub (measure_singleton 0)
  have hKL'_eq : K' + L' = (fun z ↦ z + (-(a + b))) '' (K + L) := by
    ext z; constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨u + (-a), ⟨u, hu, rfl⟩, v + (-b), ⟨v, hv, rfl⟩, by ring⟩
  have hvol_K' : volume K' = volume K := by
    rw [show K' = (· + (-a)) '' K from rfl, Set.image_add_right, measure_preimage_add_right]
  have hvol_L' : volume L' = volume L := by
    rw [show L' = (· + (-b)) '' L from rfl, Set.image_add_right, measure_preimage_add_right]
  have hvol_sum : volume (K' + L') = volume (K + L) := by
    rw [hKL'_eq, Set.image_add_right, measure_preimage_add_right]
  have hL'_meas : MeasurableSet L' :=
    (hL.image (continuous_id.add continuous_const)).isClosed.measurableSet
  have hadd_eq : volume (K' ∪ L') + volume (K' ∩ L') = volume K' + volume L' :=
    measure_union_add_inter K' hL'_meas
  rw [hinter_zero, add_zero] at hadd_eq
  calc volume K + volume L
      = volume K' + volume L' := by rw [hvol_K', hvol_L']
    _ = volume (K' ∪ L') := hadd_eq.symm
    _ ≤ volume (K' + L') := measure_mono hunion_sub
    _ = volume (K + L) := hvol_sum

/-- **1D Brunn–Minkowski Inequality** for ALL nonempty measurable `A, B : Set ℝ`
(no measurability assumption on `A + B`, handles `volume = 0` and `volume = ⊤`).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Brunn–Minkowski inequality in ℝ)"]
theorem brunn_minkowski_1d {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  by_cases hA0 : volume A = 0
  · obtain ⟨a, ha⟩ := hAne
    rw [hA0, zero_add]
    calc volume B = volume ((fun y ↦ a + y) '' B) := by
            rw [Set.image_add_left, measure_preimage_add]
      _ ≤ volume (A + B) := measure_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨a, ha, y, hy, rfl⟩)
  by_cases hB0 : volume B = 0
  · obtain ⟨b, hb⟩ := hBne
    rw [hB0, add_zero]
    calc volume A = volume ((fun x ↦ x + b) '' A) := by
            rw [Set.image_add_right, measure_preimage_add_right]
      _ ≤ volume (A + B) := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hb, rfl⟩)
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_cases : ∃ r₁ r₂ : ℝ≥0∞, r₁ < volume A ∧ r₂ < volume B ∧ r ≤ r₁ + r₂ := by
    by_cases hAinf : volume A = ⊤
    · exact ⟨r, 0, hAinf ▸ lt_top_iff_ne_top.mpr (lt_of_lt_of_le hr le_top).ne,
        pos_iff_ne_zero.mpr hB0, by simp⟩
    by_cases hBinf : volume B = ⊤
    · exact ⟨0, r, pos_iff_ne_zero.mpr hA0,
        hBinf ▸ lt_top_iff_ne_top.mpr (lt_of_lt_of_le hr le_top).ne, by simp⟩
    set a := (volume A).toReal
    set b := (volume B).toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hA0 hAinf
    have hb_pos : 0 < b := ENNReal.toReal_pos hB0 hBinf
    have hr_lt : r.toReal < a + b := by
      have hfin : volume A + volume B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hAinf, hBinf⟩
      have h := ENNReal.toReal_strict_mono hfin hr
      rwa [ENNReal.toReal_add hAinf hBinf] at h
    set δ := (a + b - r.toReal) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hr_lt)
    refine ⟨ENNReal.ofReal (max 0 (a - δ)), ENNReal.ofReal (max 0 (b - δ)), ?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hAinf]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (max_lt ha_pos (by linarith))
    · rw [← ENNReal.ofReal_toReal hBinf]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (max_lt hb_pos (by linarith))
    · rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
          ← ENNReal.ofReal_toReal (lt_of_lt_of_le hr le_top).ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : a - δ ≤ max 0 (a - δ) := le_max_right 0 (a - δ)
      have h2 : b - δ ≤ max 0 (b - δ) := le_max_right 0 (b - δ)
      dsimp [δ] at h1 h2; linarith
  obtain ⟨r₁, r₂, hr₁, hr₂, hrle⟩ := hr_cases
  obtain ⟨K, hKA, hKc, hKr⟩ := exists_isCompact_subset_lt volume hA hr₁
  obtain ⟨L, hLB, hLc, hLr⟩ := exists_isCompact_subset_lt volume hB hr₂
  have hKne' : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hKr; exact not_lt_bot hKr
  have hLne' : L.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hLr; exact not_lt_bot hLr
  calc r ≤ r₁ + r₂ := hrle
    _ ≤ volume K + volume L := add_le_add hKr.le hLr.le
    _ ≤ volume (K + L) := brunn_minkowski_1d_compact hKc hLc hKne' hLne'
    _ ≤ volume (A + B) := measure_mono (add_subset_add hKA hLB)

private lemma lintegral_Ioo_meas_lt_eq {φ : ℝ → ℝ≥0∞} {k : ℝ}
    (hφ : Measurable φ) (hk : 0 < k) (hφ_le : ∀ x, φ x ≤ ENNReal.ofReal k) :
    ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x : ℝ | ENNReal.ofReal (k * τ) < φ x} =
      ENNReal.ofReal k⁻¹ * ∫⁻ x : ℝ, φ x := by
  let ψ : ℝ → ℝ := fun x ↦ (ENNReal.ofReal k⁻¹ * φ x).toReal
  have hψ_fin : ∀ x, ENNReal.ofReal k⁻¹ * φ x ≠ ⊤ := fun x ↦
    (lt_of_le_of_lt (mul_le_mul_right (hφ_le x) _)
      (by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne',
              ENNReal.ofReal_one]; exact ENNReal.one_lt_top)).ne
  have hψ_le1 : ∀ x, ψ x ≤ 1 := fun x ↦ by
    dsimp [ψ]
    have h1 : ENNReal.ofReal k⁻¹ * φ x ≤ 1 := by
      calc ENNReal.ofReal k⁻¹ * φ x ≤ ENNReal.ofReal k⁻¹ * ENNReal.ofReal k :=
            mul_le_mul_right (hφ_le x) _
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne',
                ENNReal.ofReal_one]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hset_eq : ∀ τ ∈ Ioi (0 : ℝ),
      {x : ℝ | ENNReal.ofReal (k * τ) < φ x} = {x : ℝ | τ < ψ x} := fun τ hτ ↦ by
    ext x; simp only [mem_ofPred_eq, ψ]
    rw [show τ = (ENNReal.ofReal τ).toReal from (ENNReal.toReal_ofReal hτ.le).symm]
    rw [ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hψ_fin x)]
    constructor
    · intro h
      have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk)).ne'
        ENNReal.ofReal_ne_top h
      simpa [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel_left₀ hk.ne'] using hmul
    · intro h
      have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hk).ne'
        ENNReal.ofReal_ne_top h
      have hl : ENNReal.ofReal k * ENNReal.ofReal τ = ENNReal.ofReal (k * τ) :=
        (ENNReal.ofReal_mul hk.le).symm
      have hr : ENNReal.ofReal k * (ENNReal.ofReal k⁻¹ * φ x) = φ x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne',
            ENNReal.ofReal_one, one_mul]
      rw [hl, hr] at hmul; rwa [ENNReal.toReal_ofReal hτ.le]
  have htail_zero : ∀ τ : ℝ, 1 ≤ τ → volume {x : ℝ | τ < ψ x} = 0 := fun τ hτ ↦ by
    have hemp : {x : ℝ | τ < ψ x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hψ_le1 x).trans hτ
    rw [hemp, measure_empty]
  have hlc := lintegral_eq_lintegral_meas_lt volume (f := ψ)
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (hφ.const_mul _).ennreal_toReal.aemeasurable
  have hlhs_eq : ∫⁻ x : ℝ, ENNReal.ofReal (ψ x) = ENNReal.ofReal k⁻¹ * ∫⁻ x : ℝ, φ x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_toReal (hψ_fin x)
  rw [hlhs_eq] at hlc
  rw [hlc]
  have hcongr : ∫⁻ τ in Ioi (0 : ℝ), volume {x : ℝ | τ < ψ x} =
      ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x : ℝ | τ < ψ x} := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext τ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ by
                by_cases h1 : τ < 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (le_of_not_gt h1)],
             fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_of_lt_of_le zero_lt_one h)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have h0 : ∫⁻ τ in Ici (1 : ℝ), volume {x : ℝ | τ < ψ x} = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici (fun τ hτ ↦ htail_zero τ hτ)]
      simp
    rw [h0, add_zero]
  rw [hcongr]
  exact setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hset_eq τ hτ.1]

private lemma lintegral_Ioo_meas_lt_le {φ : ℝ → ℝ≥0∞} {k : ℝ}
    (hφ : Measurable φ) (hk : 0 < k) :
    ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x : ℝ | ENNReal.ofReal (k * τ) < φ x} ≤
      ENNReal.ofReal k⁻¹ * ∫⁻ x : ℝ, φ x := by
  let φ' : ℝ → ℝ≥0∞ := fun x ↦ min (φ x) (ENNReal.ofReal k)
  have hφ'_meas : Measurable φ' := hφ.min measurable_const
  have hsub : ∀ τ ∈ Ioo (0 : ℝ) 1,
      {x : ℝ | ENNReal.ofReal (k * τ) < φ x} = {x : ℝ | ENNReal.ofReal (k * τ) < φ' x} :=
    fun τ hτ ↦ by
      ext x; simp only [mem_ofPred_eq, φ', lt_min_iff]
      refine ⟨fun h ↦ ⟨h, (ENNReal.ofReal_lt_ofReal_iff hk).mpr (by nlinarith [hτ.2])⟩,
              fun h ↦ h.1⟩
  calc ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x : ℝ | ENNReal.ofReal (k * τ) < φ x}
      = ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x : ℝ | ENNReal.ofReal (k * τ) < φ' x} :=
        setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hsub τ hτ]
    _ = ENNReal.ofReal k⁻¹ * ∫⁻ x : ℝ, φ' x :=
        lintegral_Ioo_meas_lt_eq hφ'_meas hk fun x ↦ min_le_right _ _
    _ ≤ ENNReal.ofReal k⁻¹ * ∫⁻ x : ℝ, φ x :=
        mul_le_mul_right (lintegral_mono fun x ↦ min_le_left _ _) _

private lemma prekopa_leindler_1d_bounded {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {Mf Mg : ℝ} (_hMf : 0 < Mf) (_hMg : 0 < Mg)
    (hf_le : ∀ x, f x ≤ ENNReal.ofReal Mf) (hg_le : ∀ y, g y ≤ ENNReal.ofReal Mg)
    (hf_pos : 0 < ∫⁻ x, f x) (hg_pos : 0 < ∫⁻ y, g y)
    (hf_fin : ∫⁻ x, f x < ⊤) (hg_fin : ∫⁻ y, g y < ⊤)
    (hpt : ∀ x y : ℝ, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) * x + lam * y)) :
    (∫⁻ x, f x) ^ (1 - lam) * (∫⁻ y, g y) ^ lam ≤ ∫⁻ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  set sf : ℝ≥0∞ := eLpNormEssSup f volume
  set sg : ℝ≥0∞ := eLpNormEssSup g volume
  have hsf_le : sf ≤ ENNReal.ofReal Mf := essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ by
    simpa only [enorm_eq_self] using hf_le x)
  have hsg_le : sg ≤ ENNReal.ofReal Mg := essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ by
    simpa only [enorm_eq_self] using hg_le y)
  have hsf_pos : 0 < sf := by
    by_contra h0; push Not at h0
    have hae : ∀ᵐ x, f x = 0 := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
      exact le_antisymm (by simpa only [enorm_eq_self] using hx.trans h0) bot_le
    exact hf_pos.ne' ((lintegral_eq_zero_iff hf).mpr hae)
  have hsg_pos : 0 < sg := by
    by_contra h0; push Not at h0
    have hae : ∀ᵐ y, g y = 0 := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
      exact le_antisymm (by simpa only [enorm_eq_self] using hy.trans h0) bot_le
    exact hg_pos.ne' ((lintegral_eq_zero_iff hg).mpr hae)
  set a : ℝ := sf.toReal
  set b : ℝ := sg.toReal
  have ha_pos : 0 < a :=
    ENNReal.toReal_pos hsf_pos.ne' (lt_of_le_of_lt hsf_le ENNReal.ofReal_lt_top).ne
  have hb_pos : 0 < b :=
    ENNReal.toReal_pos hsg_pos.ne' (lt_of_le_of_lt hsg_le ENNReal.ofReal_lt_top).ne
  set c : ℝ := a ^ (1 - lam) * b ^ lam
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
  -- Replace `f, g` by `min f sf, min g sg` so `f' ≤ a` and `g' ≤ b` EVERYWHERE with same integrals
  let f' : ℝ → ℝ≥0∞ := fun x ↦ min (f x) sf
  let g' : ℝ → ℝ≥0∞ := fun y ↦ min (g y) sg
  have hf'_meas : Measurable f' := hf.min measurable_const
  have hg'_meas : Measurable g' := hg.min measurable_const
  have hf'_eq : f' =ᵐ[volume] f := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    exact min_eq_left (by simpa only [enorm_eq_self] using hx)
  have hg'_eq : g' =ᵐ[volume] g := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
    exact min_eq_left (by simpa only [enorm_eq_self] using hy)
  have hf'_le : ∀ x, f' x ≤ ENNReal.ofReal a := fun x ↦ by
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt hsf_le ENNReal.ofReal_lt_top).ne]
    exact min_le_right _ _
  have hg'_le : ∀ y, g' y ≤ ENNReal.ofReal b := fun y ↦ by
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt hsg_le ENNReal.ofReal_lt_top).ne]
    exact min_le_right _ _
  have hlevel : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - lam) * volume {x | ENNReal.ofReal (a * τ) < f' x} +
      ENNReal.ofReal lam * volume {y | ENNReal.ofReal (b * τ) < g' y} ≤
        volume {z | ENNReal.ofReal (c * τ) < h z} := fun τ hτ ↦ by
    set A := {x : ℝ | ENNReal.ofReal (a * τ) < f' x}
    set B := {y : ℝ | ENNReal.ofReal (b * τ) < g' y}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hf'_meas
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hg'_meas
    have hAne : A.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hle : sf ≤ ENNReal.ofReal (a * τ) := essSup_le_of_ae_le _ (by
        filter_upwards [hf'_eq] with x hx
        simp only [enorm_eq_self]
        rw [← hx]; by_contra hlt; push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp x hlt)
      have hlt : ENNReal.ofReal (a * τ) < sf := by
        rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt hsf_le ENNReal.ofReal_lt_top).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (by nlinarith [hτ.2])
      exact not_lt_of_ge hle hlt
    have hBne : B.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hle : sg ≤ ENNReal.ofReal (b * τ) := essSup_le_of_ae_le _ (by
        filter_upwards [hg'_eq] with y hy
        simp only [enorm_eq_self]
        rw [← hy]; by_contra hlt; push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp y hlt)
      have hlt : ENNReal.ofReal (b * τ) < sg := by
        rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt hsg_le ENNReal.ofReal_lt_top).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (by nlinarith [hτ.2])
      exact not_lt_of_ge hle hlt
    have hsub : (1 - lam) • A + lam • B ⊆ {z : ℝ | ENNReal.ofReal (c * τ) < h z} := by
      rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have h1 := ENNReal.rpow_lt_rpow (lt_of_lt_of_le hx (min_le_left _ _)) h1lam
      have h2 := ENNReal.rpow_lt_rpow (lt_of_lt_of_le hy (min_le_left _ _)) hlam0
      have hprod : ENNReal.ofReal (a * τ) ^ (1 - lam) * ENNReal.ofReal (b * τ) ^ lam <
          f x ^ (1 - lam) * g y ^ lam :=
        calc ENNReal.ofReal (a * τ) ^ (1 - lam) * ENNReal.ofReal (b * τ) ^ lam
            < ENNReal.ofReal (a * τ) ^ (1 - lam) * g y ^ lam :=
              ENNReal.mul_lt_mul_right
                (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (mul_pos ha_pos hτ.1))
                  ENNReal.ofReal_ne_top).ne'
                (ENNReal.rpow_lt_top_of_nonneg h1lam.le ENNReal.ofReal_ne_top).ne h2
          _ ≤ f x ^ (1 - lam) * g y ^ lam := mul_le_mul_left h1.le _
      have heq_l : ENNReal.ofReal (a * τ) ^ (1 - lam) * ENNReal.ofReal (b * τ) ^ lam =
          ENNReal.ofReal (c * τ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos ha_pos hτ.1).le h1lam.le,
            ENNReal.ofReal_rpow_of_nonneg (mul_pos hb_pos hτ.1).le hlam0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos ha_pos hτ.1).le _)]
        congr 1; dsimp [c]
        rw [Real.mul_rpow ha_pos.le hτ.1.le, Real.mul_rpow hb_pos.le hτ.1.le]
        calc (a ^ (1 - lam) * τ ^ (1 - lam)) * (b ^ lam * τ ^ lam)
            = (a ^ (1 - lam) * b ^ lam) * (τ ^ (1 - lam) * τ ^ lam) := by ring
          _ = (a ^ (1 - lam) * b ^ lam) * τ := by
              rw [← Real.rpow_add hτ.1, sub_add_cancel, Real.rpow_one]
      exact (heq_l ▸ hprod).trans_le (hpt x y)
    have hsmA : volume ((1 - lam) • A) = ENNReal.ofReal (1 - lam) * volume A := by
      rw [Measure.addHaar_smul_of_nonneg volume h1lam.le, Module.finrank_self, pow_one]
    have hsmB : volume (lam • B) = ENNReal.ofReal lam * volume B := by
      rw [Measure.addHaar_smul_of_nonneg volume hlam0.le, Module.finrank_self, pow_one]
    have hAm : MeasurableSet ((1 - lam) • A) :=
      (Homeomorph.smulOfNeZero (1 - lam) h1lam.ne').measurableEmbedding.measurableSet_image.mpr
        hA_meas
    have hBm : MeasurableSet (lam • B) :=
      (Homeomorph.smulOfNeZero lam hlam0.ne').measurableEmbedding.measurableSet_image.mpr hB_meas
    calc ENNReal.ofReal (1 - lam) * volume A + ENNReal.ofReal lam * volume B
        = volume ((1 - lam) • A) + volume (lam • B) := by rw [hsmA, hsmB]
      _ ≤ volume ((1 - lam) • A + lam • B) :=
          brunn_minkowski_1d hAm hBm hAne.smul_set hBne.smul_set
      _ ≤ volume {z : ℝ | ENNReal.ofReal (c * τ) < h z} := measure_mono hsub
  -- Integrate `hlevel` over `τ ∈ (0, 1)`
  have hanti_meas : ∀ (φ : ℝ → ℝ≥0∞) (k : ℝ), 0 ≤ k →
      Measurable (fun τ : ℝ ↦ volume {x : ℝ | ENNReal.ofReal (k * τ) < φ x}) := fun φ k hk ↦
    Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hst hk)) hx
  have hint_le :
      ENNReal.ofReal (1 - lam) * (ENNReal.ofReal a⁻¹ * ∫⁻ x, f x) +
      ENNReal.ofReal lam * (ENNReal.ofReal b⁻¹ * ∫⁻ y, g y) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ z, h z := by
    calc ENNReal.ofReal (1 - lam) * (ENNReal.ofReal a⁻¹ * ∫⁻ x, f x) +
          ENNReal.ofReal lam * (ENNReal.ofReal b⁻¹ * ∫⁻ y, g y)
        = ENNReal.ofReal (1 - lam) * (ENNReal.ofReal a⁻¹ * ∫⁻ x, f' x) +
          ENNReal.ofReal lam * (ENNReal.ofReal b⁻¹ * ∫⁻ y, g' y) := by
          rw [lintegral_congr_ae hf'_eq, lintegral_congr_ae hg'_eq]
      _ = (ENNReal.ofReal (1 - lam) *
            ∫⁻ τ in Ioo (0 : ℝ) 1, volume {x | ENNReal.ofReal (a * τ) < f' x}) +
          (ENNReal.ofReal lam *
            ∫⁻ τ in Ioo (0 : ℝ) 1, volume {y | ENNReal.ofReal (b * τ) < g' y}) := by
          rw [← lintegral_Ioo_meas_lt_eq hf'_meas ha_pos hf'_le,
              ← lintegral_Ioo_meas_lt_eq hg'_meas hb_pos hg'_le]
      _ = ∫⁻ τ in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (1 - lam) * volume {x | ENNReal.ofReal (a * τ) < f' x} +
             ENNReal.ofReal lam * volume {y | ENNReal.ofReal (b * τ) < g' y}) := by
          rw [lintegral_add_left ((hanti_meas f' a ha_pos.le).const_mul _)]
          rw [lintegral_const_mul' (μ := volume.restrict (Ioo (0 : ℝ) 1)) _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' (μ := volume.restrict (Ioo (0 : ℝ) 1)) _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ τ in Ioo (0 : ℝ) 1, volume {z | ENNReal.ofReal (c * τ) < h z} :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hlevel)
      _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z, h z := lintegral_Ioo_meas_lt_le hh hc_pos
  -- Multiply by `c` and apply weighted AM–GM
  have hmul_c : ENNReal.ofReal c *
      (ENNReal.ofReal (1 - lam) * (ENNReal.ofReal a⁻¹ * ∫⁻ x, f x) +
       ENNReal.ofReal lam * (ENNReal.ofReal b⁻¹ * ∫⁻ y, g y)) ≤ ∫⁻ z, h z := by
    have h1 := mul_le_mul_right hint_le (ENNReal.ofReal c)
    rw [show ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ z, h z) =
          (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) * ∫⁻ z, h z by ring,
        ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one, one_mul] at h1
    exact h1
  set If : ℝ := (∫⁻ x, f x).toReal
  set Ig : ℝ := (∫⁻ y, g y).toReal
  have hIf_pos : 0 < If := ENNReal.toReal_pos hf_pos.ne' hf_fin.ne
  have hIg_pos : 0 < Ig := ENNReal.toReal_pos hg_pos.ne' hg_fin.ne
  have hamgm : (a⁻¹ * If) ^ (1 - lam) * (b⁻¹ * Ig) ^ lam ≤
      (1 - lam) * (a⁻¹ * If) + lam * (b⁻¹ * Ig) :=
    Real.geom_mean_le_arith_mean2_weighted h1lam.le hlam0.le
      (mul_nonneg (inv_nonneg.mpr ha_pos.le) hIf_pos.le)
      (mul_nonneg (inv_nonneg.mpr hb_pos.le) hIg_pos.le) (sub_add_cancel 1 lam)
  have hreal_eq : If ^ (1 - lam) * Ig ^ lam = c * ((a⁻¹ * If) ^ (1 - lam) * (b⁻¹ * Ig) ^ lam) := by
    dsimp [c]
    rw [Real.mul_rpow (inv_nonneg.mpr ha_pos.le) hIf_pos.le,
        Real.mul_rpow (inv_nonneg.mpr hb_pos.le) hIg_pos.le,
        Real.inv_rpow ha_pos.le, Real.inv_rpow hb_pos.le]
    have ha0 : a ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
    have hb0 : b ^ lam ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    field_simp [ha0, hb0]
  calc (∫⁻ x, f x) ^ (1 - lam) * (∫⁻ y, g y) ^ lam
      = ENNReal.ofReal (If ^ (1 - lam) * Ig ^ lam) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hIf_pos.le _),
            ← ENNReal.ofReal_rpow_of_nonneg hIf_pos.le h1lam.le,
            ← ENNReal.ofReal_rpow_of_nonneg hIg_pos.le hlam0.le,
            ENNReal.ofReal_toReal hf_fin.ne, ENNReal.ofReal_toReal hg_fin.ne]
    _ ≤ ENNReal.ofReal (c * ((1 - lam) * (a⁻¹ * If) + lam * (b⁻¹ * Ig))) :=
        ENNReal.ofReal_le_ofReal (hreal_eq ▸ mul_le_mul_of_nonneg_left hamgm hc_pos.le)
    _ = ENNReal.ofReal c *
          (ENNReal.ofReal (1 - lam) * (ENNReal.ofReal a⁻¹ * ∫⁻ x, f x) +
           ENNReal.ofReal lam * (ENNReal.ofReal b⁻¹ * ∫⁻ y, g y)) := by
        rw [ENNReal.ofReal_mul hc_pos.le,
            ENNReal.ofReal_add (mul_nonneg h1lam.le (mul_nonneg (inv_nonneg.mpr ha_pos.le)
              hIf_pos.le)) (mul_nonneg hlam0.le (mul_nonneg (inv_nonneg.mpr hb_pos.le)
              hIg_pos.le)),
            ENNReal.ofReal_mul h1lam.le, ENNReal.ofReal_mul hlam0.le,
            ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le),
            ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le),
            ENNReal.ofReal_toReal hf_fin.ne, ENNReal.ofReal_toReal hg_fin.ne]
    _ ≤ ∫⁻ z, h z := hmul_c

/-- **1D Prékopa–Leindler Inequality** on `(ℝ, volume)` for ALL measurable
`f, g, h : ℝ → ℝ≥0∞` and ALL `lam ∈ Ioo 0 1`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Prékopa–Leindler inequality in ℝ)"]
theorem prekopa_leindler_1d {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hpt : ∀ x y : ℝ, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) * x + lam * y)) :
    (∫⁻ x, f x) ^ (1 - lam) * (∫⁻ y, g y) ^ lam ≤ ∫⁻ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases hf0 : ∫⁻ x, f x = 0
  · rw [hf0, ENNReal.zero_rpow_of_pos h1lam, zero_mul]; exact bot_le
  by_cases hg0 : ∫⁻ y, g y = 0
  · rw [hg0, ENNReal.zero_rpow_of_pos hlam0, mul_zero]; exact bot_le
  let fk : ℕ → ℝ → ℝ≥0∞ := fun k x ↦ (Icc (-(k : ℝ)) k).indicator (fun x ↦ min (f x) k) x
  let gk : ℕ → ℝ → ℝ≥0∞ := fun k y ↦ (Icc (-(k : ℝ)) k).indicator (fun y ↦ min (g y) k) y
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦
    (hf.min measurable_const).indicator measurableSet_Icc
  have hgk_meas : ∀ k, Measurable (gk k) := fun k ↦
    (hg.min measurable_const).indicator measurableSet_Icc
  have hfk_mono : Monotone fk := fun m n hmn x ↦ by
    dsimp [fk]
    by_cases hxm : x ∈ Icc (-(m : ℝ)) m
    · have hxn : x ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [hxm.1, (Nat.cast_le (α := ℝ)).mpr hmn],
         hxm.2.trans ((Nat.cast_le (α := ℝ)).mpr hmn)⟩
      simp [hxm, hxn, min_le_min_left _ ((Nat.cast_le (α := ℝ≥0∞)).mpr hmn)]
    · simp [hxm]
  have hgk_mono : Monotone gk := fun m n hmn y ↦ by
    dsimp [gk]
    by_cases hym : y ∈ Icc (-(m : ℝ)) m
    · have hyn : y ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [hym.1, (Nat.cast_le (α := ℝ)).mpr hmn],
         hym.2.trans ((Nat.cast_le (α := ℝ)).mpr hmn)⟩
      simp [hym, hyn, min_le_min_left _ ((Nat.cast_le (α := ℝ≥0∞)).mpr hmn)]
    · simp [hym]
  have hsup_eq : ∀ (φ : ℝ → ℝ≥0∞) (x : ℝ),
      ⨆ k : ℕ, (Icc (-(k : ℝ)) k).indicator (fun u ↦ min (φ u) k) x = φ x := fun φ x ↦ by
    refine le_antisymm (iSup_le fun k ↦ by
      by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx]) ?_
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨k₁, hk₁⟩ := ENNReal.exists_nat_gt (lt_of_lt_of_le hr le_top).ne
    set k := max k₁ (Nat.ceil |x|)
    refine le_iSup_of_le k ?_
    have hxk : x ∈ Icc (-(k : ℝ)) k :=
      abs_le.mp ((Nat.le_ceil |x|).trans (by exact_mod_cast le_max_right k₁ (Nat.ceil |x|)))
    have hkr : r ≤ (k : ℝ≥0∞) :=
      hk₁.le.trans (by exact_mod_cast le_max_left k₁ (Nat.ceil |x|))
    simp [hxk, le_min hr.le hkr]
  have hIf_sup : ⨆ k, ∫⁻ x, fk k x = ∫⁻ x, f x := by
    rw [← lintegral_iSup hfk_meas hfk_mono]; exact lintegral_congr (hsup_eq f)
  have hIg_sup : ⨆ k, ∫⁻ y, gk k y = ∫⁻ y, g y := by
    rw [← lintegral_iSup hgk_meas hgk_mono]; exact lintegral_congr (hsup_eq g)
  have hfk_fin : ∀ k, ∫⁻ x, fk k x < ⊤ := fun k ↦ by
    have hle : ∫⁻ x, fk k x ≤ ∫⁻ _x in Icc (-(k : ℝ)) k, (k : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Icc]
      exact lintegral_mono fun x ↦ by
        dsimp [fk]; by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx]
    rw [setLIntegral_const, Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top k))
      ENNReal.ofReal_lt_top)
  have hgk_fin : ∀ k, ∫⁻ y, gk k y < ⊤ := fun k ↦ by
    have hle : ∫⁻ y, gk k y ≤ ∫⁻ _y in Icc (-(k : ℝ)) k, (k : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Icc]
      exact lintegral_mono fun y ↦ by
        dsimp [gk]; by_cases hy : y ∈ Icc (-(k : ℝ)) k <;> simp [hy]
    rw [setLIntegral_const, Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top k))
      ENNReal.ofReal_lt_top)
  have hstep : ∀ k : ℕ, 1 ≤ k → 0 < ∫⁻ x, fk k x → 0 < ∫⁻ y, gk k y →
      (∫⁻ x, fk k x) ^ (1 - lam) * (∫⁻ y, gk k y) ^ lam ≤ ∫⁻ z, h z := fun k hk hfp hgp ↦ by
    have hkr_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    refine prekopa_leindler_1d_bounded hlam0 hlam1 (hfk_meas k) (hgk_meas k) hh hkr_pos hkr_pos
      (fun x ↦ by
        rw [ENNReal.ofReal_natCast]; dsimp [fk]
        by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx])
      (fun y ↦ by
        rw [ENNReal.ofReal_natCast]; dsimp [gk]
        by_cases hy : y ∈ Icc (-(k : ℝ)) k <;> simp [hy])
      hfp hgp (hfk_fin k) (hgk_fin k)
      (fun x y ↦ (mul_le_mul'
        (ENNReal.rpow_le_rpow (by
          dsimp [fk]; by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx]) h1lam.le)
        (ENNReal.rpow_le_rpow (by
          dsimp [gk]; by_cases hy : y ∈ Icc (-(k : ℝ)) k <;> simp [hy])
          hlam0.le)).trans (hpt x y))
  have hIf_lim : Tendsto (fun k ↦ ∫⁻ x, fk k x) atTop (𝓝 (∫⁻ x, f x)) :=
    hIf_sup ▸ tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hfk_mono hmn)
  have hIg_lim : Tendsto (fun k ↦ ∫⁻ y, gk k y) atTop (𝓝 (∫⁻ y, g y)) :=
    hIg_sup ▸ tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hgk_mono hmn)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp <|
    (hIf_lim.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hf0))).and
    ((hIg_lim.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hg0))).and (eventually_ge_atTop 1))
  have hpair_le : ∀ m n : ℕ, k₀ ≤ m → k₀ ≤ n →
      (∫⁻ x, fk m x) ^ (1 - lam) * (∫⁻ y, gk n y) ^ lam ≤ ∫⁻ z, h z := fun m n hm hn ↦ by
    set k := max m n
    have h1 := hstep k ((hk₀ k (hm.trans (le_max_left m n))).2.2)
      (hk₀ k (hm.trans (le_max_left m n))).1 (hk₀ k (hn.trans (le_max_right m n))).2.1
    exact (mul_le_mul'
      (ENNReal.rpow_le_rpow (lintegral_mono (hfk_mono (le_max_left m n))) h1lam.le)
      (ENNReal.rpow_le_rpow (lintegral_mono (hgk_mono (le_max_right m n))) hlam0.le)).trans h1
  have hsup_rpow : ∀ (u : ℕ → ℝ≥0∞) (r : ℝ), 0 < r → Monotone u →
      (⨆ k, u k) ^ r = ⨆ k, (u k) ^ r := fun u r hr hm ↦
    tendsto_nhds_unique
      (((ENNReal.continuous_rpow_const (y := r)).tendsto (⨆ k, u k)).comp (tendsto_atTop_iSup hm))
      (tendsto_atTop_iSup fun a b hab ↦ ENNReal.rpow_le_rpow (hm hab) hr.le)
  have hfix_n : ∀ n : ℕ, k₀ ≤ n →
      (∫⁻ x, f x) ^ (1 - lam) * (∫⁻ y, gk n y) ^ lam ≤ ∫⁻ z, h z := fun n hn ↦ by
    have hm_eq : ⨆ m : ℕ, ∫⁻ x, fk (m + k₀) x = ∫⁻ x, f x :=
      le_antisymm (iSup_le fun m ↦ hIf_sup ▸ le_iSup (fun k ↦ ∫⁻ x, fk k x) _)
        (hIf_sup ▸ iSup_le fun k ↦
          le_iSup_of_le k (lintegral_mono (hfk_mono (Nat.le_add_right k k₀))))
    rw [← hm_eq, hsup_rpow _ (1 - lam) h1lam
      (fun a b hab ↦ lintegral_mono (hfk_mono (Nat.add_le_add_right hab k₀))), ENNReal.iSup_mul]
    exact iSup_le fun m ↦ hpair_le (m + k₀) n (Nat.le_add_left k₀ m) hn
  have hn_eq : ⨆ n : ℕ, ∫⁻ y, gk (n + k₀) y = ∫⁻ y, g y :=
    le_antisymm (iSup_le fun n ↦ hIg_sup ▸ le_iSup (fun k ↦ ∫⁻ y, gk k y) _)
      (hIg_sup ▸ iSup_le fun k ↦
        le_iSup_of_le k (lintegral_mono (hgk_mono (Nat.le_add_right k k₀))))
  rw [← hn_eq, hsup_rpow _ lam hlam0
    (fun a b hab ↦ lintegral_mono (hgk_mono (Nat.add_le_add_right hab k₀))), ENNReal.mul_iSup]
  exact iSup_le fun n ↦ hfix_n (n + k₀) (Nat.le_add_left k₀ n)

/-! ### Part 2: `d`-Dimensional Prékopa–Leindler on Any `(E, μ)` -/

/-- **`d`-Dimensional Prékopa–Leindler Inequality** on `(Fin d → ℝ, volume)` for ALL `d : ℕ`,
ALL measurable `f, g, h : (Fin d → ℝ) → ℝ≥0∞`, and ALL `lam ∈ Ioo 0 1`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Prékopa–Leindler inequality in ℝ^d)"]
theorem prekopa_leindler_pi : ∀ (d : ℕ) {lam : ℝ} (_ : 0 < lam) (_ : lam < 1)
    {f g h : (Fin d → ℝ) → ℝ≥0∞} (_ : Measurable f) (_ : Measurable g) (_ : Measurable h),
    (∀ x y, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) • x + lam • y)) →
    (∫⁻ x, f x) ^ (1 - lam) * (∫⁻ y, g y) ^ lam ≤ ∫⁻ z, h z
  | 0, lam, hlam0, hlam1, f, g, h, _, _, _, hpt => by
    have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]; simp
    have hl : ∀ φ : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, φ x = φ 0 := fun φ ↦ by
      have : φ = fun _ ↦ φ 0 := funext fun x ↦ congrArg φ (Subsingleton.elim x 0)
      rw [this, lintegral_const, hvol, mul_one]
    rw [hl f, hl g, hl h]
    simpa [Subsingleton.elim ((1 - lam) • (0 : Fin 0 → ℝ) + lam • 0) 0] using hpt 0 0
  | d + 1, lam, hlam0, hlam1, f, g, h, hf, hg, hh, hpt => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let F : ℝ → ℝ≥0∞ := fun x₀ ↦ ∫⁻ x', f (Fin.cons x₀ x')
    let G : ℝ → ℝ≥0∞ := fun y₀ ↦ ∫⁻ y', g (Fin.cons y₀ y')
    let H : ℝ → ℝ≥0∞ := fun z₀ ↦ ∫⁻ z', h (Fin.cons z₀ z')
    have hcons : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        Measurable (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x')) := fun φ hφ ↦ by
      have heq : (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x')) = φ ∘ e.symm :=
        funext fun ⟨x₀, x'⟩ ↦ by
          change φ (Fin.cons x₀ x') = φ (e.symm (x₀, x'))
          congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      rw [heq]; exact hφ.comp e.symm.measurable
    have hF_meas : Measurable F := (hcons f hf).lintegral_prod_right'
    have hG_meas : Measurable G := (hcons g hg).lintegral_prod_right'
    have hH_meas : Measurable H := (hcons h hh).lintegral_prod_right'
    have hslice : ∀ x₀ y₀ : ℝ, F x₀ ^ (1 - lam) * G y₀ ^ lam ≤ H ((1 - lam) * x₀ + lam * y₀) :=
      fun x₀ y₀ ↦
        prekopa_leindler_pi d hlam0 hlam1
          ((hcons f hf).comp (measurable_const.prodMk measurable_id))
          ((hcons g hg).comp (measurable_const.prodMk measurable_id))
          ((hcons h hh).comp (measurable_const.prodMk measurable_id))
          (fun x' y' ↦ by
            have heq : (1 - lam) • Fin.cons x₀ x' + lam • Fin.cons y₀ y' =
                Fin.cons ((1 - lam) * x₀ + lam * y₀) ((1 - lam) • x' + lam • y') := by
              ext i; refine Fin.cases ?_ ?_ i <;> simp
            exact heq ▸ hpt (Fin.cons x₀ x') (Fin.cons y₀ y'))
    have hton : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        ∫⁻ x, φ x = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin d → ℝ, φ (Fin.cons x₀ x') := fun φ hφ ↦ by
      have hcomp : ∫⁻ p : ℝ × (Fin d → ℝ), φ (e.symm p) ∂(volume.prod volume) =
          ∫⁻ x : Fin (d + 1) → ℝ, φ x ∂volume :=
        (by simpa [Function.comp_def] using
          hmp.lintegral_comp_emb e.measurableEmbedding (φ ∘ e.symm) :
          ∫⁻ x, φ x ∂volume = ∫⁻ p, φ (e.symm p) ∂(volume.prod volume)).symm
      have heq_p : (fun p : ℝ × (Fin d → ℝ) ↦ φ (e.symm p)) =
          Function.uncurry (fun x₀ x' ↦ φ (Fin.cons x₀ x')) :=
        funext fun ⟨x₀, x'⟩ ↦ by
          change φ (e.symm (x₀, x')) = φ (Fin.cons x₀ x')
          congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      rw [← hcomp, heq_p]
      exact lintegral_prod (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x'))
        (hcons φ hφ).aemeasurable
    rw [hton f hf, hton g hg, hton h hh]
    exact prekopa_leindler_1d hlam0 hlam1 hF_meas hG_meas hH_meas hslice

private lemma addHaar_map_linearEquiv_eq_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    let e := (Module.finBasis ℝ E).equivFun
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map e μ = c • volume := by
  intro e
  have hCe : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hCes : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have : (Measure.map e μ).IsAddHaarMeasure :=
    (e : E ≃+ (Fin (Module.finrank ℝ E) → ℝ)).isAddHaarMeasure_map μ hCe hCes
  refine ⟨Measure.addHaarScalarFactor (Measure.map e μ) volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul_of_regular (Measure.map e μ) volume

/-- **Prékopa–Leindler Inequality on ANY Finite-Dimensional Real Normed Space `E` and ANY
Additive Haar Measure `μ`**, for ALL measurable `f, g, h : E → ℝ≥0∞` and ALL `lam ∈ Ioo 0 1`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (General Prékopa–Leindler inequality)"]
theorem prekopa_leindler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hpt : ∀ x y : E, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) • x + lam • y)) :
    (∫⁻ x, f x ∂μ) ^ (1 - lam) * (∫⁻ y, g y ∂μ) ^ lam ≤ ∫⁻ z, h z ∂μ := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let e := (Module.finBasis ℝ E).equivFun
  have hCe : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hCes : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨c, _, hc_eq⟩ := addHaar_map_linearEquiv_eq_smul μ
  have htr : ∀ φ : E → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ x ∂μ = (c : ℝ≥0∞) * ∫⁻ u, φ (e.symm u) ∂volume := fun φ hφ ↦ by
    have hmap : ∫⁻ x, φ x ∂μ = ∫⁻ u, φ (e.symm u) ∂(Measure.map e μ) := by
      have hm := lintegral_map (μ := μ) (hφ.comp hCes.measurable) hCe.measurable
      simpa [Function.comp_def] using hm.symm
    rw [hmap, hc_eq, lintegral_smul_measure]; rfl
  have hmul_f : (∫⁻ x, f x ∂μ) ^ (1 - lam) =
      (c : ℝ≥0∞) ^ (1 - lam) * (∫⁻ u, f (e.symm u) ∂volume) ^ (1 - lam) := by
    rw [htr f hf, ENNReal.mul_rpow_of_nonneg _ _ h1lam.le]
  have hmul_g : (∫⁻ y, g y ∂μ) ^ lam =
      (c : ℝ≥0∞) ^ lam * (∫⁻ v, g (e.symm v) ∂volume) ^ lam := by
    rw [htr g hg, ENNReal.mul_rpow_of_nonneg _ _ hlam0.le]
  rw [hmul_f, hmul_g, htr h hh]
  have hc_comb : (c : ℝ≥0∞) ^ (1 - lam) * (c : ℝ≥0∞) ^ lam = (c : ℝ≥0∞) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1lam.le hlam0.le, sub_add_cancel, ENNReal.rpow_one]
  calc ((c : ℝ≥0∞) ^ (1 - lam) * (∫⁻ u, f (e.symm u)) ^ (1 - lam)) *
          ((c : ℝ≥0∞) ^ lam * (∫⁻ v, g (e.symm v)) ^ lam)
      = ((c : ℝ≥0∞) ^ (1 - lam) * (c : ℝ≥0∞) ^ lam) *
          ((∫⁻ u, f (e.symm u)) ^ (1 - lam) * (∫⁻ v, g (e.symm v)) ^ lam) := by ring
    _ = (c : ℝ≥0∞) * ((∫⁻ u, f (e.symm u)) ^ (1 - lam) * (∫⁻ v, g (e.symm v)) ^ lam) := by
        rw [hc_comb]
    _ ≤ (c : ℝ≥0∞) * ∫⁻ w, h (e.symm w) :=
        mul_le_mul_right (prekopa_leindler_pi (Module.finrank ℝ E) hlam0 hlam1
          (hf.comp hCes.measurable) (hg.comp hCes.measurable) (hh.comp hCes.measurable)
          fun u v ↦ by
            simp only [Function.comp_apply]
            have heq : e.symm ((1 - lam) • u + lam • v) =
                (1 - lam) • e.symm u + lam • e.symm v := by simp [map_add, map_smul]
            rw [heq]; exact hpt (e.symm u) (e.symm v)) _

/-! ### Part 3: Multiplicative & Additive Brunn–Minkowski on Any `(E, μ)` -/

/-- **Multiplicative Brunn–Minkowski Inequality** on ANY finite-dimensional real normed space
`E` and ANY additive Haar measure `μ` — holds for ALL measurable `A, B : Set E` (even empty!)
with ZERO sum-set measurability hypothesis! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Multiplicative Brunn–Minkowski inequality)"]
theorem brunn_minkowski_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ A ^ (1 - lam) * μ B ^ lam ≤ μ ((1 - lam) • A + lam • B) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases hA0 : μ A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos h1lam, zero_mul]; exact bot_le
  by_cases hB0 : μ B = 0
  · rw [hB0, ENNReal.zero_rpow_of_pos hlam0, mul_zero]; exact bot_le
  have hcomp : ∀ {K L : Set E}, IsCompact K → IsCompact L →
      μ K ^ (1 - lam) * μ L ^ lam ≤ μ ((1 - lam) • K + lam • L) := fun {K L} hK hL ↦ by
    have hsum_c : IsCompact ((1 - lam) • K + lam • L) :=
      (hK.smul (1 - lam)).add (hL.smul lam)
    have h := prekopa_leindler μ hlam0 hlam1
      (measurable_const.indicator hK.isClosed.measurableSet)
      (measurable_const.indicator hL.isClosed.measurableSet)
      (measurable_const.indicator hsum_c.isClosed.measurableSet)
      (f := K.indicator fun _ ↦ (1 : ℝ≥0∞))
      (g := L.indicator fun _ ↦ (1 : ℝ≥0∞))
      (h := ((1 - lam) • K + lam • L).indicator fun _ ↦ (1 : ℝ≥0∞))
      fun x y ↦ by
        by_cases hx : x ∈ K
        · by_cases hy : y ∈ L
          · have hz : (1 - lam) • x + lam • y ∈ (1 - lam) • K + lam • L :=
              ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
            simp [hx, hy, hz]
          · simp [hy, ENNReal.zero_rpow_of_pos hlam0]
        · simp [hx, ENNReal.zero_rpow_of_pos h1lam]
    simpa [lintegral_indicator hK.isClosed.measurableSet,
      lintegral_indicator hL.isClosed.measurableSet,
      lintegral_indicator hsum_c.isClosed.measurableSet, setLIntegral_one] using h
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hex : ∃ r₁ r₂ : ℝ≥0∞, r₁ < μ A ∧ r₂ < μ B ∧ r ≤ r₁ ^ (1 - lam) * r₂ ^ lam := by
    by_cases hAinf : μ A = ⊤
    · obtain ⟨r₂, hr₂0, hr₂lt⟩ : ∃ r₂, 0 < r₂ ∧ r₂ < μ B :=
        exists_between (pos_iff_ne_zero.mpr hB0)
      have hr₂_fin : r₂ ≠ ⊤ := (lt_of_lt_of_le hr₂lt le_top).ne
      have hpos : 0 < r₂ ^ lam := ENNReal.rpow_pos hr₂0 hr₂_fin
      refine ⟨(r / r₂ ^ lam) ^ (1 / (1 - lam)), r₂, ?_, hr₂lt, ?_⟩
      · rw [hAinf]; exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one h1lam.le)
          (ENNReal.div_ne_top (lt_of_lt_of_le hr le_top).ne hpos.ne')
      · rw [← ENNReal.rpow_mul, one_div_mul_cancel h1lam.ne', ENNReal.rpow_one,
            ENNReal.div_mul_cancel hpos.ne' (ENNReal.rpow_lt_top_of_nonneg hlam0.le hr₂_fin).ne]
    by_cases hBinf : μ B = ⊤
    · obtain ⟨r₁, hr₁0, hr₁lt⟩ : ∃ r₁, 0 < r₁ ∧ r₁ < μ A :=
        exists_between (pos_iff_ne_zero.mpr hA0)
      have hr₁_fin : r₁ ≠ ⊤ := (lt_of_lt_of_le hr₁lt le_top).ne
      have hpos : 0 < r₁ ^ (1 - lam) := ENNReal.rpow_pos hr₁0 hr₁_fin
      refine ⟨r₁, (r / r₁ ^ (1 - lam)) ^ (1 / lam), hr₁lt, ?_, ?_⟩
      · rw [hBinf]; exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hlam0.le)
          (ENNReal.div_ne_top (lt_of_lt_of_le hr le_top).ne hpos.ne')
      · rw [← ENNReal.rpow_mul, one_div_mul_cancel hlam0.ne', ENNReal.rpow_one, mul_comm,
            ENNReal.div_mul_cancel hpos.ne' (ENNReal.rpow_lt_top_of_nonneg h1lam.le hr₁_fin).ne]
    have hA_p : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAinf
    have hB_p : 0 < (μ B).toReal := ENNReal.toReal_pos hB0 hBinf
    have ht_c : Tendsto (fun t : ℝ ↦ (t * (μ A).toReal) ^ (1 - lam) * (t * (μ B).toReal) ^ lam)
        (𝓝[<] 1) (𝓝 ((μ A).toReal ^ (1 - lam) * (μ B).toReal ^ lam)) := by
      have hc : Continuous (fun t : ℝ ↦ (t * (μ A).toReal) ^ (1 - lam) *
          (t * (μ B).toReal) ^ lam) :=
        ((continuous_id.mul continuous_const).rpow_const fun _ ↦ Or.inr h1lam.le).mul
          ((continuous_id.mul continuous_const).rpow_const fun _ ↦ Or.inr hlam0.le)
      have h1 := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [one_mul] using h1
    have hfin_p : μ A ^ (1 - lam) * μ B ^ lam ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg h1lam.le hAinf).ne
        (ENNReal.rpow_lt_top_of_nonneg hlam0.le hBinf).ne
    have hr_lt : r.toReal < (μ A).toReal ^ (1 - lam) * (μ B).toReal ^ lam := by
      have h := ENNReal.toReal_strict_mono hfin_p hr
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
    have hev := (ht_c.eventually (lt_mem_nhds hr_lt)).and
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
    obtain ⟨t, ht_ge, ht0, ht1⟩ := hev.exists
    refine ⟨ENNReal.ofReal (t * (μ A).toReal), ENNReal.ofReal (t * (μ B).toReal), ?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hAinf]
      exact (ENNReal.ofReal_lt_ofReal_iff hA_p).mpr (by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; nlinarith)
    · rw [← ENNReal.ofReal_toReal hBinf]
      exact (ENNReal.ofReal_lt_ofReal_iff hB_p).mpr (by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; nlinarith)
    · rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos ht0 hA_p).le h1lam.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_pos ht0 hB_p).le hlam0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos ht0 hA_p).le _),
          ← ENNReal.ofReal_toReal (lt_of_lt_of_le hr le_top).ne]
      exact ENNReal.ofReal_le_ofReal ht_ge.le
  obtain ⟨r₁, r₂, hr₁, hr₂, hrle⟩ := hex
  obtain ⟨K, hKA, hKc, hKr⟩ := exists_isCompact_subset_lt μ hA hr₁
  obtain ⟨L, hLB, hLc, hLr⟩ := exists_isCompact_subset_lt μ hB hr₂
  calc r ≤ r₁ ^ (1 - lam) * r₂ ^ lam := hrle
    _ ≤ μ K ^ (1 - lam) * μ L ^ lam :=
        mul_le_mul' (ENNReal.rpow_le_rpow hKr.le h1lam.le) (ENNReal.rpow_le_rpow hLr.le hlam0.le)
    _ ≤ μ ((1 - lam) • K + lam • L) := hcomp hKc hLc
    _ ≤ μ ((1 - lam) • A + lam • B) :=
        measure_mono (add_subset_add (smul_set_mono hKA) (smul_set_mono hLB))

/-- **Additive Brunn–Minkowski Inequality** on ANY nontrivial finite-dimensional real normed
space `E` and ANY additive Haar measure `μ` — holds for ALL nonempty measurable `A, B : Set E`
(including `μ = 0`, `μ = ⊤`, and non-Borel `A + B`!). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Additive Brunn–Minkowski inequality)"]
theorem brunn_minkowski_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    μ A ^ (1 / (Module.finrank ℝ E : ℝ)) + μ B ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      μ (A + B) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hd
  have h1d_pos : 0 < 1 / d := div_pos one_pos hd_pos
  by_cases hA0 : μ A = 0
  · obtain ⟨a, ha⟩ := hAne
    rw [hA0, ENNReal.zero_rpow_of_pos h1d_pos, zero_add]
    exact ENNReal.rpow_le_rpow (by
      calc μ B = μ ((fun y ↦ a + y) '' B) := by
              rw [Set.image_add_left, measure_preimage_add]
        _ ≤ μ (A + B) := measure_mono (by
              rintro _ ⟨y, hy, rfl⟩; exact ⟨a, ha, y, hy, rfl⟩)) h1d_pos.le
  by_cases hB0 : μ B = 0
  · obtain ⟨b, hb⟩ := hBne
    rw [hB0, ENNReal.zero_rpow_of_pos h1d_pos, add_zero]
    exact ENNReal.rpow_le_rpow (by
      calc μ A = μ ((fun x ↦ x + b) '' A) := by
              rw [Set.image_add_right, measure_preimage_add_right]
        _ ≤ μ (A + B) := measure_mono (by
              rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hb, rfl⟩)) h1d_pos.le
  by_cases hAinf : μ A = ⊤
  · obtain ⟨b, hb⟩ := hBne
    have hinf : μ (A + B) = ⊤ := eq_top_iff.mpr <| by
      rw [← hAinf]
      calc μ A = μ ((fun x ↦ x + b) '' A) := by
              rw [Set.image_add_right, measure_preimage_add_right]
        _ ≤ μ (A + B) := measure_mono (by
              rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hb, rfl⟩)
    rw [hinf, ENNReal.top_rpow_of_pos h1d_pos]; exact le_top
  by_cases hBinf : μ B = ⊤
  · obtain ⟨a, ha⟩ := hAne
    have hinf : μ (A + B) = ⊤ := eq_top_iff.mpr <| by
      rw [← hBinf]
      calc μ B = μ ((fun y ↦ a + y) '' B) := by
              rw [Set.image_add_left, measure_preimage_add]
        _ ≤ μ (A + B) := measure_mono (by
              rintro _ ⟨y, hy, rfl⟩; exact ⟨a, ha, y, hy, rfl⟩)
    rw [hinf, ENNReal.top_rpow_of_pos h1d_pos]; exact le_top
  set a : ℝ := (μ A).toReal ^ (1 / d)
  set b : ℝ := (μ B).toReal ^ (1 / d)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA0 hAinf) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hB0 hBinf) _
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  set lam : ℝ := b / (a + b)
  have hlam0 : 0 < lam := div_pos hb_pos hab_pos
  have hlam1 : lam < 1 := (div_lt_one hab_pos).mpr (by linarith)
  have h1lam : 1 - lam = a / (a + b) := by dsimp [lam]; field_simp [hab_pos.ne']; ring
  let A' : Set E := a⁻¹ • A
  let B' : Set E := b⁻¹ • B
  have hA'_vol : μ A' = 1 := by
    rw [show A' = a⁻¹ • A from rfl, Measure.addHaar_smul_of_nonneg μ (inv_nonneg.mpr ha_pos.le)]
    have hpow : a⁻¹ ^ Module.finrank ℝ E = (μ A).toReal⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast a, show (Module.finrank ℝ E : ℝ) = d from rfl,
          show a = (μ A).toReal ^ (1 / d) from rfl,
          ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [hpow, ← ENNReal.ofReal_toReal hAinf,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        inv_mul_cancel₀ (ENNReal.toReal_pos hA0 hAinf).ne', ENNReal.ofReal_one]
  have hB'_vol : μ B' = 1 := by
    rw [show B' = b⁻¹ • B from rfl, Measure.addHaar_smul_of_nonneg μ (inv_nonneg.mpr hb_pos.le)]
    have hpow : b⁻¹ ^ Module.finrank ℝ E = (μ B).toReal⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast b, show (Module.finrank ℝ E : ℝ) = d from rfl,
          show b = (μ B).toReal ^ (1 / d) from rfl,
          ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [hpow, ← ENNReal.ofReal_toReal hBinf,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        inv_mul_cancel₀ (ENNReal.toReal_pos hB0 hBinf).ne', ENNReal.ofReal_one]
  have hset_eq : (1 - lam) • A' + lam • B' = (a + b)⁻¹ • (A + B) := by
    ext z; constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
      rw [h1lam]; dsimp [lam]
      rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ ha_pos.ne',
          div_mul_eq_mul_div, mul_inv_cancel₀ hb_pos.ne', one_div, smul_add]
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      refine ⟨(1 - lam) • (a⁻¹ • x), ⟨a⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩,
              lam • (b⁻¹ • y), ⟨b⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      rw [h1lam]; dsimp [lam]
      rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ ha_pos.ne',
          div_mul_eq_mul_div, mul_inv_cancel₀ hb_pos.ne', one_div, smul_add]
  have hA'_m : MeasurableSet A' :=
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha_pos.ne')).measurableEmbedding
      |>.measurableSet_image.mpr hA
  have hB'_m : MeasurableSet B' :=
    (Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero hb_pos.ne')).measurableEmbedding
      |>.measurableSet_image.mpr hB
  have hbm := brunn_minkowski_mul μ hlam0 hlam1 hA'_m hB'_m
  rw [hA'_vol, hB'_vol, ENNReal.one_rpow, ENNReal.one_rpow, mul_one, hset_eq,
      Measure.addHaar_smul_of_nonneg μ (inv_nonneg.mpr hab_pos.le)] at hbm
  have hpow_le : ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) ≤ μ (A + B) := by
    have hmul := mul_le_mul_right hbm (ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E))
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hab_pos.le _),
        inv_pow, mul_inv_cancel₀ (pow_pos hab_pos _).ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hrpow := ENNReal.rpow_le_rpow hpow_le h1d_pos.le
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hab_pos.le _) h1d_pos.le,
      ← Real.rpow_natCast (a + b), show (Module.finrank ℝ E : ℝ) = d from rfl,
      ← Real.rpow_mul hab_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
  calc μ A ^ (1 / d) + μ B ^ (1 / d)
      = ENNReal.ofReal a + ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1d_pos.le,
            ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1d_pos.le,
            ENNReal.ofReal_toReal hAinf, ENNReal.ofReal_toReal hBinf]
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha_pos.le hb_pos.le).symm
    _ ≤ μ (A + B) ^ (1 / d) := hrpow

/-! ### Part 4: Sharp Minkowski Content Isoperimetric Inequality & Marginal Log-Concavity -/

/-- **Sharp Minkowski Isoperimetric Lower Bound (all `ε > 0`)** on ANY nontrivial
finite-dimensional real normed space `E` and ANY additive Haar measure `μ`:
`d * μ (Metric.ball 0 1) ^ (1 / d) * μ A ^ ((d - 1) / d) ≤ (μ (A + Metric.ball 0 ε) - μ A) / ε`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Isoperimetric inequality via Brunn–Minkowski)"]
theorem minkowski_isoperimetric_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    {A : Set E} (hA : MeasurableSet A) (hAne : A.Nonempty) (hA_fin : μ A < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    (Module.finrank ℝ E : ℝ≥0∞) *
      μ (Metric.ball (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) *
      μ A ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
      (μ (A + Metric.ball (0 : E) ε) - μ A) / ENNReal.ofReal ε := by
  set n : ℕ := Module.finrank ℝ E
  set d : ℝ := (n : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hd
  have h1d_pos : 0 < 1 / d := div_pos one_pos hd_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  have hball_vol : μ (Metric.ball (0 : E) ε) = ENNReal.ofReal (ε ^ n) * ω :=
    Measure.addHaar_ball_of_pos μ 0 hε
  have hbm := brunn_minkowski_add μ hd hA Metric.isOpen_ball.measurableSet hAne
    ⟨0, Metric.mem_ball_self hε⟩
  change μ A ^ (1 / d) + μ (Metric.ball (0 : E) ε) ^ (1 / d) ≤
    μ (A + Metric.ball (0 : E) ε) ^ (1 / d) at hbm
  rw [hball_vol, ENNReal.mul_rpow_of_nonneg _ _ h1d_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hε.le _) h1d_pos.le,
      ← Real.rpow_natCast ε, show (n : ℝ) = d from rfl,
      ← Real.rpow_mul hε.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hbm
  have hpow_le : (μ A ^ (1 / d) + ENNReal.ofReal ε * ω ^ (1 / d)) ^ n ≤
      μ (A + Metric.ball (0 : E) ε) := by
    have h := pow_le_pow_left' hbm n
    rwa [← ENNReal.rpow_natCast (μ _ ^ _), show (n : ℝ) = d from rfl,
        ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one] at h
  have hbern : ∀ (m : ℕ) (x y : ℝ≥0∞), x ^ m + (m : ℝ≥0∞) * x ^ (m - 1) * y ≤ (x + y) ^ m :=
    fun m x y ↦ by
      cases m with
      | zero => simp
      | succ k =>
        rw [add_pow]
        have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
        calc x ^ (k + 1) + (↑(k + 1) : ℝ≥0∞) * x ^ k * y
            = x ^ k * y ^ (k + 1 - k) * ↑((k + 1).choose k) +
              x ^ (k + 1) * y ^ (k + 1 - (k + 1)) * ↑((k + 1).choose (k + 1)) := by
              simp [Nat.choose_succ_self_right, Nat.choose_self]; ring
          _ = ∑ i ∈ ({k, k + 1} : Finset ℕ),
                x ^ i * y ^ (k + 1 - i) * ↑((k + 1).choose i) := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ i ∈ Finset.range (k + 2),
                x ^ i * y ^ (k + 1 - i) * ↑((k + 1).choose i) :=
              Finset.sum_le_sum_of_subset fun i hi ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_range]; rcases hi with rfl | rfl <;> omega
  have hmain := (hbern n (μ A ^ (1 / d)) (ENNReal.ofReal ε * ω ^ (1 / d))).trans hpow_le
  have hx_pow : (μ A ^ (1 / d)) ^ n = μ A := by
    rw [← ENNReal.rpow_natCast, show (n : ℝ) = d from rfl,
        ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]
  have hx_m1 : (μ A ^ (1 / d)) ^ (n - 1) = μ A ^ ((d - 1) / d) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_sub hd, Nat.cast_one]
    congr 1; ring
  rw [hx_pow, hx_m1] at hmain
  have hsub : (n : ℝ≥0∞) * ω ^ (1 / d) * μ A ^ ((d - 1) / d) * ENNReal.ofReal ε ≤
      μ (A + Metric.ball (0 : E) ε) - μ A :=
    ENNReal.le_sub_of_add_le_left hA_fin.ne (by
      calc μ A + (n : ℝ≥0∞) * ω ^ (1 / d) * μ A ^ ((d - 1) / d) * ENNReal.ofReal ε
          = μ A + (n : ℝ≥0∞) * μ A ^ ((d - 1) / d) * (ENNReal.ofReal ε * ω ^ (1 / d)) := by ring
        _ ≤ μ (A + Metric.ball (0 : E) ε) := hmain)
  exact ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
    (Or.inl ENNReal.ofReal_ne_top) |>.mpr hsub

/-- **Sharp Minkowski Content Isoperimetric Inequality (`liminf_{ε → 0⁺}`)** for ANY nonempty
measurable finite-measure set `A : Set E` in ANY nontrivial finite-dimensional real normed space
`E` with ANY additive Haar measure `μ`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Minkowski content isoperimetric inequality)"]
theorem minkowski_content_isoperimetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    {A : Set E} (hA : MeasurableSet A) (hAne : A.Nonempty) (hA_fin : μ A < ⊤) :
    (Module.finrank ℝ E : ℝ≥0∞) *
      μ (Metric.ball (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) *
      μ A ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
      Filter.liminf (fun ε : ℝ ↦ (μ (A + Metric.ball (0 : E) ε) - μ A) / ENNReal.ofReal ε)
        (𝓝[>] 0) :=
  le_liminf_of_le (⟨⊤, fun _ _ ↦ le_top⟩)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      minkowski_isoperimetric_lower_bound μ hd hA hAne hA_fin hε)

/-- **Prékopa's Theorem (Marginal Log-Concavity)**: if `φ : E × F → ℝ≥0∞` is measurable and
log-concave on `E × F` (`E, F` arbitrary finite-dimensional real normed spaces with arbitrary
additive Haar measures `μ, ν`), then `x ↦ ∫⁻ y, φ (x, y) ∂ν` is log-concave on `E`!
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Prékopa marginal log-concavity theorem)",
  nolint unusedArguments]
theorem prekopa_marginal_logConcave {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure]
    {φ : E × F → ℝ≥0∞} (hφ : Measurable φ)
    (hlog : ∀ (x₁ x₂ : E) (y₁ y₂ : F) (lam : ℝ), 0 < lam → lam < 1 →
      φ (x₁, y₁) ^ (1 - lam) * φ (x₂, y₂) ^ lam ≤
        φ ((1 - lam) • x₁ + lam • x₂, (1 - lam) • y₁ + lam • y₂))
    {x₁ x₂ : E} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∫⁻ y, φ (x₁, y) ∂ν) ^ (1 - lam) * (∫⁻ y, φ (x₂, y) ∂ν) ^ lam ≤
      ∫⁻ y, φ ((1 - lam) • x₁ + lam • x₂, y) ∂ν :=
  prekopa_leindler ν hlam0 hlam1
    (hφ.comp (measurable_const.prodMk measurable_id))
    (hφ.comp (measurable_const.prodMk measurable_id))
    (hφ.comp (measurable_const.prodMk measurable_id))
    (fun y₁ y₂ ↦ hlog x₁ x₂ y₁ y₂ lam hlam0 hlam1)

end OptimizationDynamics.Foundations.MeasureTheory.PrekopaLeindlerAndBrunnMinkowski
