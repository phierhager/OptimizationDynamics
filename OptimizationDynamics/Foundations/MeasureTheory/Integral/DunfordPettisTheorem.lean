/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance

/-!
# de la Vallée-Poussin, Vitali Convergence, and Dunford–Pettis Theorems

Three fundamental compactness and convergence theorems in `L¹(α, ℝ; μ)` on an arbitrary
finite measure space `[MeasurableSpace α] [IsFiniteMeasure μ]` (zero separability assumptions):

1. **de la Vallée-Poussin Criterion (`delaValleePoussin_iff`)**:
   A family `F : ι → α → ℝ` is `UniformIntegrable F 1 μ` iff every `F i` is
   `AEStronglyMeasurable` and there exists a nonnegative, monotone, convex, superlinear function
   `φ : ℝ → ℝ` (`φ t / t → +∞`) with `sup_i ∫ φ |F i| < ∞`.
   Proved via the elementary piecewise-linear increasing-slope function
   `φ t := ∑' k : ℕ, max (t - c k) 0` (with `c 0 = 0`, `c k ≥ k`).

2. **Vitali Convergence Theorem (`vitali_convergence_iff`)**:
   For `f : ℕ → α → ℝ` and `g : α → ℝ` (`AEStronglyMeasurable`),
   `(∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧ ∫ |f n - g| → 0`
   iff `TendstoInMeasure μ f atTop g ∧ UniformIntegrable f 1 μ`.

3. **Vitali–Hahn–Saks Uniform Absolute Continuity (`vhs_unifIntegrable_of_setIntegral_tendsto`)**:
   If `h : ℕ → Lp ℝ 1 μ` has convergent set integrals `∫_s h n → ∫_s g` for every measurable `s`,
   then `h` is uniformly integrable (proved via `BaireSpace` on the closed subspace of
   `{0, 1}`-valued functions in `Lp ℝ 1 μ`).

4. **Dunford–Pettis Theorem (`dunford_pettis_iff`, 1939)**:
   A subset `S : Set (Lp ℝ 1 μ)` is relatively weakly sequentially compact iff it is `L¹`-bounded
   and uniformly integrable. Forward direction uses truncation into the reflexive Hilbert space
   `Lp ℝ 2 μ` + diagonalization + `boundedSequence_weakly_convergent_subsequence` (no `L^∞` dual
   identification needed). Converse uses Uniform Boundedness (`banach_steinhaus`) and
   `vhs_unifIntegrable_of_setIntegral_tendsto`.

5. **Set-Integral Characterization (`dunford_pettis_set_integral_iff`)**:
   For a uniformly integrable sequence in `Lp ℝ 1 μ`, weak convergence to `g` is equivalent to
   convergence of `∫_s f k → ∫_s g` for every measurable set `s`.

## References
* Existing keys in `docs/references.bib`: `brezis2011`, `kallenberg2021`.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Foundations.MeasureTheory.DunfordPettisTheorem

/-! ### Private Helpers -/

private lemma lp_one_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : Integrable (f : α → ℝ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

private lemma ui_comp {α ι ι' : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ι → α → ℝ} (hUI : UniformIntegrable F 1 μ) (σ : ι' → ι) :
    UniformIntegrable (fun j ↦ F (σ j)) 1 μ :=
  ⟨hUI.1.comp σ, let ⟨C, hC⟩ := hUI.2; ⟨C, fun j ↦ hC (σ j)⟩⟩

private lemma eLpNorm_one_eq_ofReal_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hf.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  simp_rw [Real.enorm_eq_ofReal_abs]

private lemma eLpNorm_one_restrict_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s : Set α} (hf : Integrable f μ) :
    eLpNorm f 1 (μ.restrict s) = ENNReal.ofReal (∫ x in s, |f x| ∂μ) :=
  eLpNorm_one_eq_ofReal_integral_abs hf.integrableOn

private lemma exists_pos_setIntegral_lt_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set α, μ.real s < δ → ∫ x in s, |f x| ∂μ < ε := by
  have h1 := unifIntegrable_iff.mp
    (uniformIntegrable_const (ι := Unit) (le_refl 1) ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hf)).1 (ENNReal.ofReal (ε / 2)) 
      (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨δ, hδ, hbd⟩ := h1
  by_cases hδt : δ = ⊤
  · refine ⟨1, one_pos, fun s _ ↦ ?_⟩
    have := hbd () s (by rw [hδt]; exact le_top)
    rw [eLpNorm_one_restrict_eq hf] at this
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this]
  · refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hδt, fun s hs ↦ ?_⟩
    have hμs : μ s ≤ δ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ s), ← ENNReal.ofReal_toReal hδt]
      exact ENNReal.ofReal_le_ofReal hs.le
    have := hbd () s hμs
    rw [eLpNorm_one_restrict_eq hf] at this
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this]

private lemma lp_one_norm_eq_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : ‖f‖ = ∫ x, |f x| ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_ofReal_integral_abs (lp_one_integrable f),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

private noncomputable def setIntegralCLM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) : StrongDual ℝ (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in s, (f : α → ℝ) x ∂μ
      map_add' := fun f g ↦ by
        have h := integral_congr_ae ((Lp.coeFn_add f g).restrict (s := s))
        rw [h]
        exact integral_add (lp_one_integrable f).integrableOn (lp_one_integrable g).integrableOn
      map_smul' := fun c f ↦ by
        have h := integral_congr_ae ((Lp.coeFn_smul c f).restrict (s := s))
        rw [h]; simp [integral_const_mul] }
    1 fun f ↦ by
      rw [one_mul, lp_one_norm_eq_integral_abs]
      calc ‖∫ x in s, (f : α → ℝ) x ∂μ‖
          ≤ ∫ x in s, |(f : α → ℝ) x| ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, |(f : α → ℝ) x| ∂μ :=
            setIntegral_le_integral (lp_one_integrable f).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)

private lemma norm_setIntegralCLM_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) : ‖setIntegralCLM (μ := μ) s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def lpTwoToOne {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp
          ((Lp.memLp (f + g)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        have h2 := MemLp.coeFn_toLp
          ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        have h3 := MemLp.coeFn_toLp
          ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        have h4 := Lp.coeFn_add
          (((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f)
          (((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp g)
        filter_upwards [h1, h2, h3, h4, Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hfg
        rw [hx1, hfg, Pi.add_apply, hx4, Pi.add_apply, hx2, hx3]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp
          ((Lp.memLp (c • f)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        have h2 := MemLp.coeFn_toLp
          ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        have h3 := Lp.coeFn_smul c
          (((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f)
        filter_upwards [h1, h2, h3, Lp.coeFn_smul c f] with x hx1 hx2 hx3 hcf
        rw [hx1, hcf, RingHom.id_apply, Pi.smul_apply, hx3, Pi.smul_apply, hx2] }
    (Real.sqrt (μ.real univ)) fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      have hf_eq : eLpNorm
          (((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) 1 μ =
          eLpNorm f 1 μ := eLpNorm_congr_ae (MemLp.coeFn_toLp _)
      change (eLpNorm (((Lp.memLp f).mono_exponent
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) 1 μ).toReal ≤ _
      rw [hf_eq]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
      have hfin : eLpNorm f 2 μ * (μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠
          ⊤ := ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htr
      have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow, mul_comm] at htr
      exact htr

private lemma lpTwoToOne_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    (lpTwoToOne f : α → ℝ) =ᵐ[μ] (f : α → ℝ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private def truncReal (M : ℝ) (t : ℝ) : ℝ := max (-M) (min M t)

private lemma abs_truncReal_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |truncReal M t| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_truncReal_le_ind {α : Type*} {M : ℝ} (hM : 0 ≤ M) (f : α → ℝ) (x : α) :
    |f x - truncReal M (f x)| ≤ ({y : α | M ≤ |f y|}.indicator (fun y ↦ |f y|) x) := by
  by_cases h1 : M ≤ |f x|
  · rw [Set.indicator_of_mem (show x ∈ {y : α | M ≤ |f y|} from h1)]
    by_cases hm : M ≤ f x
    · have h1' : 0 ≤ f x - M := by linarith
      have h2' : -M ≤ M := by linarith
      rw [truncReal, min_eq_left hm, max_eq_right h2', abs_of_nonneg h1',
          abs_of_nonneg (hM.trans hm)]; linarith
    · push Not at hm
      have htn : f x ≤ -M := by
        have hnp : f x ≤ 0 := by
          by_contra hp; push Not at hp; rw [abs_of_pos hp] at h1; linarith
        rw [abs_of_nonpos hnp] at h1; linarith
      have h1' : f x - -M ≤ 0 := by linarith
      have h2' : f x ≤ 0 := by linarith
      rw [truncReal, min_eq_right hm.le, max_eq_left htn, abs_of_nonpos h1', abs_of_nonpos h2']
      linarith
  · push Not at h1
    have ⟨hl, hu⟩ := abs_lt.mp h1
    rw [truncReal, min_eq_right hu.le, max_eq_right hl.le, sub_self, abs_zero]
    rw [Set.indicator_of_notMem (show x ∉ {y : α | M ≤ |f y|} from
      by simp only [mem_ofPred_eq, not_le]; exact h1)]

/-! ### Part 1: de la Vallée-Poussin Criterion -/

/-- **de la Vallée-Poussin Criterion**: on any finite measure space `[IsFiniteMeasure μ]`,
a family `F : ι → α → ℝ` is `UniformIntegrable F 1 μ` if and only if each `F i` is
`AEStronglyMeasurable` and there exists a nonnegative, monotone, convex, superlinear function
`φ : ℝ → ℝ` (`φ t / t → +∞`) with uniformly bounded `∫ φ |F i|`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 4 (de la Vallée-Poussin uniform integrability)"]
theorem delaValleePoussin_iff {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (F : ι → α → ℝ) :
    UniformIntegrable F 1 μ ↔
      (∀ i, AEStronglyMeasurable (F i) μ) ∧
      ∃ φ : ℝ → ℝ,
        MonotoneOn φ (Ici 0) ∧
        ConvexOn ℝ (Ici 0) φ ∧
        (∀ t ≥ 0, 0 ≤ φ t) ∧
        Tendsto (fun t : ℝ ↦ φ t / t) atTop atTop ∧
        ∃ M : ℝ, ∀ i, Integrable (fun x ↦ φ |F i x|) μ ∧ ∫ x, φ |F i x| ∂μ ≤ M := by
  constructor
  · intro hUI
    have hUI_m := UniformIntegrable.aestronglyMeasurable hUI
    refine ⟨hUI_m, ?_⟩
    have hUI_copy := hUI
    obtain ⟨_, C, hC⟩ := hUI
    have htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0,
        ∀ i, eLpNorm ({x | R ≤ ‖F i x‖₊}.indicator (F i)) 1 μ ≤ ENNReal.ofReal ε := fun ε hε ↦ by
      have hp := (uniformIntegrable_iff (le_refl 1) ENNReal.one_ne_top).mp hUI_copy
      obtain ⟨R, hR⟩ := hp.2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
      exact ⟨R, hR⟩
    have hex_c : ∀ k : ℕ, ∃ r : ℝ, (k : ℝ) ≤ r ∧
        ∀ i, ∫ x in {y | r ≤ |F i y|}, |F i x| ∂μ ≤ ((1 / 2 : ℝ) ^ k) := fun k ↦ by
      obtain ⟨R, hR⟩ := htail ((1 / 2 : ℝ) ^ k) (by positivity)
      refine ⟨max (R : ℝ) (k : ℝ), le_max_right _ _, fun i ↦ ?_⟩
      have hFi : Integrable (F i) μ :=
        memLp_one_iff_integrable.mp (UniformIntegrable.memLp hUI_copy i)
      have hset_eq : {y | (R : ℝ) ≤ |F i y|} = {y | R ≤ ‖F i y‖₊} := by
        ext y; simp [← NNReal.coe_le_coe]
      have hmk := hFi.aestronglyMeasurable.ae_eq_mk
      set S : Set α := {y | R ≤ ‖hFi.aestronglyMeasurable.mk (F i) y‖₊}
      have hS_m : MeasurableSet S := measurableSet_le measurable_const
        hFi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.nnnorm
      have hind_ae : ({x | R ≤ ‖F i x‖₊}.indicator (F i)) =ᵐ[μ] S.indicator (F i) :=
        hmk.mono fun x hx ↦ by
          by_cases h : x ∈ S
          · have h' : x ∈ {y | R ≤ ‖F i y‖₊} := by
              change _ ≤ ‖_‖₊ at h; rwa [← hx] at h
            simp [h, h']
          · have h' : x ∉ {y | R ≤ ‖F i y‖₊} := fun hm ↦ h (by change _ ≤ ‖_‖₊; rwa [← hx])
            simp [h, h']
      have hind_i : Integrable ({x | R ≤ ‖F i x‖₊}.indicator (F i)) μ :=
        (hFi.indicator hS_m).congr hind_ae.symm
      have hbd := hR i
      rw [eLpNorm_one_eq_ofReal_integral_abs hind_i] at hbd
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd
      calc ∫ x in {y | max (R : ℝ) (k : ℝ) ≤ |F i y|}, |F i x| ∂μ
          ≤ ∫ x in {y | (R : ℝ) ≤ |F i y|}, |F i x| ∂μ :=
            setIntegral_mono_set hFi.abs.integrableOn
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun x hx ↦ (le_max_left (R : ℝ) (k : ℝ)).trans hx)
        _ = ∫ x, |({y | R ≤ ‖F i y‖₊}.indicator (F i)) x| ∂μ := by
            have hset_ae : {y | (R : ℝ) ≤ |F i y|} =ᵐ[μ] S :=
              hmk.mono fun x hx ↦ by
                change ((R : ℝ) ≤ |F i x|) = (R ≤ ‖hFi.aestronglyMeasurable.mk (F i) x‖₊)
                rw [← hx, ← NNReal.coe_le_coe]; simp [Real.norm_eq_abs]
            rw [setIntegral_congr_set hset_ae, ← integral_indicator hS_m]
            exact integral_congr_ae (hind_ae.mono fun x hx ↦ by
              dsimp only; rw [hx]; by_cases h : x ∈ S <;> simp [h])
        _ ≤ (1 / 2 : ℝ) ^ k := hle
    choose c hc_ge hc_bd using hex_c
    -- Define increasing-slope piecewise-linear convex function `φ t := ∑' k, max (t - c k) 0`.
    let φ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, max (t - c k) 0
    have hfin_supp : ∀ t : ℝ, ∀ k : ℕ, Nat.floor (max t 0) + 1 ≤ k → max (t - c k) 0 = 0 := by
      intro t k hk
      refine max_eq_right ?_
      have h1 : max t 0 < (k : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one (max t 0)) (by exact_mod_cast hk)
      linarith [le_max_left t 0, hc_ge k]
    have hφ_sum : ∀ (t : ℝ) (N : ℕ), Nat.floor (max t 0) + 1 ≤ N →
        φ t = ∑ k ∈ Finset.range N, max (t - c k) 0 := fun t N hN ↦
      tsum_eq_sum fun k hk ↦ hfin_supp t k (by simp only [Finset.mem_range, not_lt] at hk; omega)
    have hφ_mono : MonotoneOn φ (Ici 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
      let N := Nat.floor (max t₂ 0) + 1
      rw [hφ_sum t₁ N (Nat.add_le_add_right (Nat.floor_mono (max_le_max_right 0 hle)) 1),
          hφ_sum t₂ N le_rfl]
      exact Finset.sum_le_sum fun k _ ↦ max_le_max_right 0 (by linarith)
    have hφ_conv : ConvexOn ℝ (Ici 0) φ := by
      refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
      let N := Nat.floor (max (max t₁ t₂) 0) + 1
      have h1 : Nat.floor (max t₁ 0) + 1 ≤ N :=
        Nat.add_le_add_right (Nat.floor_mono (max_le_max_right 0 (le_max_left _ _))) 1
      have h2 : Nat.floor (max t₂ 0) + 1 ≤ N :=
        Nat.add_le_add_right (Nat.floor_mono (max_le_max_right 0 (le_max_right _ _))) 1
      have h12 : Nat.floor (max (a • t₁ + b • t₂) 0) + 1 ≤ N := by
        refine Nat.add_le_add_right (Nat.floor_mono (max_le_max_right 0 ?_)) 1
        simp only [smul_eq_mul]
        calc a * t₁ + b * t₂ ≤ a * max t₁ t₂ + b * max t₁ t₂ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max t₁ t₂ := by rw [← add_mul, hab, one_mul]
      rw [hφ_sum (a • t₁ + b • t₂) N h12, hφ_sum t₁ N h1, hφ_sum t₂ N h2]
      simp only [smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      calc a * t₁ + b * t₂ - c k
          = a * (t₁ - c k) + b * (t₂ - c k) := by linear_combination c k * hab
        _ ≤ a * max (t₁ - c k) 0 + b * max (t₂ - c k) 0 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hφ_nn : ∀ t ≥ 0, 0 ≤ φ t := fun t _ ↦
      tsum_nonneg fun _ ↦ le_max_right _ _
    have hφ_super : Tendsto (fun t : ℝ ↦ φ t / t) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      let K : ℕ := Nat.ceil (2 * max B 0)
      let R : ℝ := 2 * (Finset.range (K + 1)).sup' ⟨0, by simp⟩ c + 1
      refine ⟨max R 1, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans ht)
      have hterm : ∀ k ∈ Finset.range (K + 1), t / 2 ≤ max (t - c k) 0 := fun k hk ↦ by
        have hck : c k ≤ (Finset.range (K + 1)).sup' ⟨0, by simp⟩ c :=
          Finset.le_sup' c hk
        have htR : R ≤ t := (le_max_left R 1).trans ht
        exact (show t / 2 ≤ t - c k by dsimp [R] at htR; linarith).trans (le_max_left _ _)
      have hsum_le : ((K + 1 : ℕ) : ℝ) * (t / 2) ≤ φ t := by
        let N := max (Nat.floor (max t 0) + 1) (K + 1)
        rw [hφ_sum t N (le_max_left _ _)]
        calc ((K + 1 : ℕ) : ℝ) * (t / 2)
            = ∑ _k ∈ Finset.range (K + 1), (t / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range (K + 1), max (t - c k) 0 := Finset.sum_le_sum hterm
          _ ≤ ∑ k ∈ Finset.range N, max (t - c k) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (le_max_right _ _)) (fun _ _ _ ↦ le_max_right _ _)
      have hdiv : ((K + 1 : ℕ) : ℝ) / 2 ≤ φ t / t := by
        rw [le_div_iff₀ ht_pos]; linarith
      have hKB : B ≤ ((K + 1 : ℕ) : ℝ) / 2 := by
        have := Nat.le_ceil (2 * max B 0)
        push_cast; linarith [le_max_left B 0]
      exact hKB.trans hdiv
    have hterm_bd : ∀ i k, ∫⁻ x, ENNReal.ofReal (max (|F i x| - c k) 0) ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun i k ↦ by
      have hFi : Integrable (F i) μ :=
        memLp_one_iff_integrable.mp (UniformIntegrable.memLp hUI_copy i)
      have hle_ind : ∀ x, ENNReal.ofReal (max (|F i x| - c k) 0) ≤
          ENNReal.ofReal (({y | c k ≤ |F i y|}.indicator (fun y ↦ |F i y|) x)) := fun x ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hx : c k ≤ |F i x|
        · rw [Set.indicator_of_mem (show x ∈ {y | c k ≤ |F i y|} from hx)]
          exact max_le (by linarith [hc_ge k]) (by linarith [abs_nonneg (F i x)])
        · push Not at hx
          rw [Set.indicator_of_notMem (show x ∉ {y | c k ≤ |F i y|} from
              by simp only [mem_ofPred_eq, not_le]; exact hx),
              max_eq_right (by linarith)]
      calc ∫⁻ x, ENNReal.ofReal (max (|F i x| - c k) 0) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (({y | c k ≤ |F i y|}.indicator (fun y ↦ |F i y|) x)) ∂μ :=
            lintegral_mono hle_ind
        _ = ENNReal.ofReal (∫ x in {y | c k ≤ |F i y|}, |F i x| ∂μ) := by
            -- Handle null-measurability cleanly using `lintegral_indicator` on `mk (F i)`
            have hmk := hFi.aestronglyMeasurable.ae_eq_mk
            set S : Set α := {y | c k ≤ |hFi.aestronglyMeasurable.mk (F i) y|}
            have hS_m : MeasurableSet S := measurableSet_le measurable_const
              hFi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm
            have hae_eq : (fun x ↦ ENNReal.ofReal
                  ({y | c k ≤ |F i y|}.indicator (fun y ↦ |F i y|) x)) =ᵐ[μ]
                S.indicator (fun x ↦ ENNReal.ofReal |F i x|) :=
              hmk.mono fun x hx ↦ by
                by_cases h : c k ≤ |F i x|
                · have h' : x ∈ S := by simp [S, ← hx, h]
                  simp [h, h']
                · have h' : x ∉ S := by simp [S, ← hx, h]
                  simp [h, h']
            rw [lintegral_congr_ae hae_eq, lintegral_indicator hS_m,
                ← ofReal_integral_eq_lintegral_ofReal hFi.abs.integrableOn
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)]
            have hset_ae : S =ᵐ[μ] {y | c k ≤ |F i y|} :=
              hmk.mono fun x hx ↦ by simp [S, ← hx]
            rw [setIntegral_congr_set hset_ae]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hc_bd k i)
    refine ⟨φ, hφ_mono, hφ_conv, hφ_nn, hφ_super, 2, fun i ↦ ?_⟩
    have hφ_meas : Measurable φ := by
      have hcont : Continuous φ := by
        refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
        let N := Nat.floor (max (t₀ + 1) 0) + 1
        have heq : φ =ᶠ[𝓝 t₀] fun t ↦ ∑ k ∈ Finset.range N, max (t - c k) 0 := by
          filter_upwards [gt_mem_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
          exact hφ_sum t N (Nat.add_le_add_right
            (Nat.floor_mono (max_le_max_right 0 ht.le)) 1)
        exact (continuous_finsetSum _ fun k _ ↦
          (continuous_id.sub continuous_const).sup continuous_const).continuousAt.congr heq.symm
      exact hcont.measurable
    have hφ_aem : AEStronglyMeasurable (fun x ↦ φ |F i x|) μ :=
      (hφ_meas.comp_aemeasurable (hUI_m i).aemeasurable.norm).aestronglyMeasurable
    have hlint : ∫⁻ x, ENNReal.ofReal (φ |F i x|) ∂μ ≤ ENNReal.ofReal 2 := by
      have hsum_er : ∀ x, ENNReal.ofReal (φ |F i x|) =
          ∑' k : ℕ, ENNReal.ofReal (max (|F i x| - c k) 0) := fun x ↦ by
        let N := Nat.floor (max |F i x| 0) + 1
        rw [hφ_sum |F i x| N le_rfl, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)]
        exact (tsum_eq_sum fun k hk ↦ by
          rw [hfin_supp |F i x| k (by simp only [Finset.mem_range, not_lt] at hk; omega),
              ENNReal.ofReal_zero]).symm
      simp_rw [hsum_er]
      have hma : ∀ k : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal (max (|F i x| - c k) 0)) μ :=
        fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
          (((hUI_m i).aemeasurable.norm.sub aemeasurable_const).sup aemeasurable_const)
      rw [lintegral_tsum hma]
      calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (max (|F i x| - c k) 0) ∂μ
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum (hterm_bd i)
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ = ENNReal.ofReal 2 := by congr 1; exact tsum_geometric_two
    have hInt : Integrable (fun x ↦ φ |F i x|) μ := by
      refine ⟨hφ_aem, ?_⟩
      have heq : (fun x ↦ ‖φ |F i x|‖ₑ) = fun x ↦ ENNReal.ofReal (φ |F i x|) := funext fun x ↦ by
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn |F i x| (abs_nonneg _))]
      rw [HasFiniteIntegral, heq]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    refine ⟨hInt, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun x ↦ hφ_nn |F i x| (abs_nonneg _))
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (hof.trans_le hlint)
  · -- Backward direction: Markov inequality!
    rintro ⟨hmeas, φ, _, _, hφ_nn, hφ_super, M, hM⟩
    refine (uniformIntegrable_iff (le_refl 1) ENNReal.one_ne_top).mpr ⟨hmeas, fun ε hε ↦ ?_⟩
    by_cases hεtop : ε = ⊤
    · subst hεtop; exact ⟨0, fun _ ↦ le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let Mp : ℝ := max M 0 + 1
    have hMp_pos : 0 < Mp := by positivity
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (hφ_super.eventually_ge_atTop (Mp / ε.toReal))
    let R0 : ℝ := max R 1
    refine ⟨Real.toNNReal R0, fun i ↦ ?_⟩
    have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hpt : ∀ x, ‖({y | Real.toNNReal R0 ≤ ‖F i y‖₊}.indicator (F i)) x‖ₑ ≤
        ENNReal.ofReal ((ε.toReal / Mp) * φ |F i x|) := fun x ↦ by
      by_cases hx : Real.toNNReal R0 ≤ ‖F i x‖₊
      · rw [Set.indicator_of_mem (show x ∈ {y | Real.toNNReal R0 ≤ ‖F i y‖₊} from hx),
            Real.enorm_eq_ofReal_abs]
        have hax : R0 ≤ |F i x| := by
          have : (Real.toNNReal R0 : ℝ) ≤ (‖F i x‖₊ : ℝ) := NNReal.coe_le_coe.mpr hx
          simpa [Real.coe_toNNReal R0 hR0_pos.le, Real.norm_eq_abs] using this
        have hpos_x : 0 < |F i x| := lt_of_lt_of_le hR0_pos hax
        have hrat : Mp / ε.toReal ≤ φ |F i x| / |F i x| := hR |F i x| ((le_max_left R 1).trans hax)
        have hle : |F i x| ≤ (ε.toReal / Mp) * φ |F i x| := by
          rw [div_le_div_iff₀ hεr hpos_x] at hrat
          rw [show (ε.toReal / Mp) * φ |F i x| = ε.toReal * φ |F i x| / Mp by ring,
              le_div_iff₀ hMp_pos]
          linarith
        exact ENNReal.ofReal_le_ofReal hle
      · rw [Set.indicator_of_notMem (show x ∉ {y | Real.toNNReal R0 ≤ ‖F i y‖₊} from hx),
            enorm_zero]
        exact zero_le
    have hmk := (hmeas i).ae_eq_mk
    set S : Set α := {y | Real.toNNReal R0 ≤ ‖(hmeas i).mk (F i) y‖₊}
    have hS_m : MeasurableSet S := measurableSet_le measurable_const
      (hmeas i).stronglyMeasurable_mk.measurable.nnnorm
    have hind_ae : ({y | Real.toNNReal R0 ≤ ‖F i y‖₊}.indicator (F i)) =ᵐ[μ] S.indicator (F i) :=
      hmk.mono fun x hx ↦ by
        by_cases h : x ∈ S
        · have h' : x ∈ {y | Real.toNNReal R0 ≤ ‖F i y‖₊} := by
              change _ ≤ ‖_‖₊ at h; rwa [← hx] at h
          simp [h, h']
        · have h' : x ∉ {y | Real.toNNReal R0 ≤ ‖F i y‖₊} := fun hm ↦
            h (by change _ ≤ ‖_‖₊; rwa [← hx])
          simp [h, h']
    rw [eLpNorm_congr_ae hind_ae, eLpNorm_one_eq_lintegral_enorm ((hmeas i).indicator hS_m),
        lintegral_congr_ae (hind_ae.symm.mono fun x hx ↦ congrArg (fun t ↦ ‖t‖ₑ) hx)]
    calc ∫⁻ x, ‖({y | Real.toNNReal R0 ≤ ‖F i y‖₊}.indicator (F i)) x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((ε.toReal / Mp) * φ |F i x|) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ x, (ε.toReal / Mp) * φ |F i x| ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((hM i).1.const_mul _)
            (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
              (hφ_nn |F i x| (abs_nonneg _)))).symm
      _ = ENNReal.ofReal ((ε.toReal / Mp) * ∫ x, φ |F i x| ∂μ) := by rw [integral_const_mul]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
          have h1 : ∫ x, φ |F i x| ∂μ ≤ Mp :=
            (hM i).2.trans (by dsimp [Mp]; linarith [le_max_left M 0])
          calc (ε.toReal / Mp) * ∫ x, φ |F i x| ∂μ
              ≤ (ε.toReal / Mp) * Mp := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ε.toReal := div_mul_cancel₀ _ hMp_pos.ne')
      _ = ε := ENNReal.ofReal_toReal hεtop

/-! ### Part 2: Vitali Convergence Theorem (`L¹` Form) -/

/-- **Vitali Convergence Theorem (`L¹` form)**: on any finite measure space `[IsFiniteMeasure μ]`,
a sequence of measurable functions `f : ℕ → α → ℝ` converges in `L¹(μ)` to a measurable `g` if
and only if `f → g` in measure and `f` is uniformly integrable. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 4 (Vitali convergence theorem)"]
theorem vitali_convergence_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_m : ∀ n, AEStronglyMeasurable (f n) μ) (hg_m : AEStronglyMeasurable g μ) :
    ((∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
      Tendsto (fun n : ℕ ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0)) ↔
    TendstoInMeasure μ f atTop g ∧ UniformIntegrable f 1 μ := by
  constructor
  · rintro ⟨hf_i, hg_i, ht⟩
    have hf_lp : ∀ n, MemLp (f n) 1 μ := fun n ↦ memLp_one_iff_integrable.mpr (hf_i n)
    have hg_lp : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_i
    have hnorm : Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
      have heq : (fun n ↦ eLpNorm (f n - g) 1 μ) =
          fun n ↦ ENNReal.ofReal (∫ x, |f n x - g x| ∂μ) := funext fun n ↦
        eLpNorm_one_eq_ofReal_integral_abs ((hf_i n).sub hg_i)
      rw [heq, ← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp ht
    have ⟨htm, hui⟩ := (tendstoInMeasure_iff_tendsto_Lp_finite (le_refl 1) ENNReal.one_ne_top
      hf_lp hg_lp).mpr hnorm
    have hbdd : ∃ C : ℝ≥0, ∀ n, eLpNorm (f n) 1 μ ≤ C := by
      have ht_bd : Tendsto (fun n ↦ ∫ x, |f n x| ∂μ) atTop (𝓝 (∫ x, |g x| ∂μ)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) ht)
        rw [Real.norm_eq_abs, ← integral_sub (hf_i n).abs hg_i.abs]
        exact (abs_integral_le_integral_abs).trans
          (integral_mono (((hf_i n).abs.sub hg_i.abs).abs) ((hf_i n).sub hg_i).abs
            fun x ↦ abs_abs_sub_abs_le_abs_sub (f n x) (g x))
      obtain ⟨R, hR⟩ :=
        (Metric.isBounded_range_of_tendsto (fun n ↦ ∫ x, |f n x| ∂μ) ht_bd).subset_closedBall 0
      refine ⟨Real.toNNReal R, fun n ↦ ?_⟩
      rw [eLpNorm_one_eq_ofReal_integral_abs (hf_i n)]
      have hRn : ∫ x, |f n x| ∂μ ≤ R := by
        have h := hR (mem_range_self n)
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
        exact h
      exact (ENNReal.ofReal_le_ofReal hRn).trans_eq (by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal R
          ((integral_nonneg fun _ ↦ abs_nonneg _).trans hRn)])
    exact ⟨htm, hui, hbdd⟩
  · rintro ⟨htm, hUI⟩
    obtain ⟨hui, C, hC⟩ := hUI
    have hf_lp : ∀ n, MemLp (f n) 1 μ := fun n ↦ (hC n).trans_lt ENNReal.coe_lt_top
    have hg_lp : MemLp g 1 μ := by
      obtain ⟨ms, _, hms⟩ := htm.exists_seq_tendsto_ae
      refine (?_ : eLpNorm g 1 μ ≤ C).trans_lt ENNReal.coe_lt_top
      calc eLpNorm g 1 μ
          = ∫⁻ x, ‖g x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_enorm hg_m
        _ = ∫⁻ x, Filter.liminf (fun k ↦ ‖f (ms k) x‖ₑ) atTop ∂μ := by
            refine lintegral_congr_ae (hms.mono fun x hx ↦ ?_)
            exact ((continuous_enorm.tendsto _).comp hx).liminf_eq.symm
        _ ≤ Filter.liminf (fun k ↦ ∫⁻ x, ‖f (ms k) x‖ₑ ∂μ) atTop :=
            lintegral_liminf_le' fun k ↦ (hf_m (ms k)).aemeasurable.enorm
        _ ≤ (C : ℝ≥0∞) := Filter.liminf_le_of_frequently_le
            (Eventually.of_forall fun k ↦ by
              rw [← eLpNorm_one_eq_lintegral_enorm (hf_m (ms k))]; exact hC (ms k)).frequently
    have hnorm := (tendstoInMeasure_iff_tendsto_Lp_finite (le_refl 1) ENNReal.one_ne_top
      hf_lp hg_lp).mp ⟨htm, hui⟩
    have hf_i : ∀ n, Integrable (f n) μ := fun n ↦ memLp_one_iff_integrable.mp (hf_lp n)
    have hg_i : Integrable g μ := memLp_one_iff_integrable.mp hg_lp
    refine ⟨hf_i, hg_i, ?_⟩
    have heq : (fun n ↦ ∫ x, |f n x - g x| ∂μ) = fun n ↦ (eLpNorm (f n - g) 1 μ).toReal :=
      funext fun n ↦ by
        rw [eLpNorm_one_eq_ofReal_integral_abs ((hf_i n).sub hg_i),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]; rfl
    rw [heq]
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm

/-! ### Part 3: Vitali–Hahn–Saks Uniform Absolute Continuity -/

/-- **Vitali–Hahn–Saks Theorem**: on any finite measure space `[IsFiniteMeasure μ]`, if a
sequence `h : ℕ → Lp ℝ 1 μ` has convergent set integrals `∫_s h n → ∫_s g` for every measurable
set `s`, then `h` is uniformly integrable in `L¹(μ)`. Proved via Baire category on the closed
subspace of `{0, 1}`-valued functions in `Lp ℝ 1 μ`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Vitali–Hahn–Saks theorem)"]
theorem vhs_unifIntegrable_of_setIntegral_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : ℕ → Lp ℝ 1 μ} {g : Lp ℝ 1 μ}
    (ht : ∀ s : Set α, MeasurableSet s →
      Tendsto (fun n : ℕ ↦ ∫ x in s, (h n : α → ℝ) x ∂μ) atTop (𝓝 (∫ x in s, (g : α → ℝ) x ∂μ))) :
    UnifIntegrable (fun n ↦ (h n : α → ℝ)) 1 μ := by
  let X : Set (Lp ℝ 1 μ) := {φ | ∀ᵐ x ∂μ, (φ : α → ℝ) x = 0 ∨ (φ : α → ℝ) x = 1}
  have hX_closed : IsClosed X := by
    refine IsSeqClosed.isClosed fun φ ψ hφ hlim ↦ ?_
    have htm : TendstoInMeasure μ (fun n ↦ (φ n : α → ℝ)) atTop (ψ : α → ℝ) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by
        have heq : (fun n ↦ eLpNorm ((φ n : α → ℝ) - (ψ : α → ℝ)) 1 μ) =
            fun n ↦ ENNReal.ofReal ‖φ n - ψ‖ := funext fun n ↦ by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (φ n - ψ)).eLpNorm_ne_top]
          exact eLpNorm_congr_ae (Lp.coeFn_sub (φ n) ψ).symm
        rw [heq, ← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_iff_norm_sub_tendsto_zero.mp hlim))
    obtain ⟨ms, _, hms⟩ := htm.exists_seq_tendsto_ae
    filter_upwards [hms, ae_all_iff.mpr fun k ↦ hφ (ms k)] with x hx hall
    have hclosed : IsClosed ({(0 : ℝ), 1} : Set ℝ) := by simp
    exact hclosed.mem_of_tendsto hx (Eventually.of_forall hall)
  have : CompleteSpace X := hX_closed.completeSpace_coe
  have hmem_ind : ∀ (s : Set α) (hs : MeasurableSet s),
      (memLp_indicator_const (1 : ℝ≥0∞) hs (1 : ℝ) (Or.inr (measure_ne_top μ s))).toLp
        (s.indicator fun _ ↦ (1 : ℝ)) ∈ X := fun s hs ↦ by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_indicator_const (1 : ℝ≥0∞) hs (1 : ℝ) (Or.inr (measure_ne_top μ s)))] with x hx
    rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
  have hcont_pair : ∀ m n : ℕ,
      Continuous (fun φ : X ↦ ∫ x, (φ.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ) := by
    intro m n
    let d : α → ℝ := fun x ↦ (h m : α → ℝ) x - (h n : α → ℝ) x
    have hd_i : Integrable d μ := (lp_one_integrable (h m)).sub (lp_one_integrable (h n))
    refine continuous_iff_continuousAt.mpr fun φ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_ac⟩ := exists_pos_setIntegral_lt_of_integrable hd_i hε
    refine ⟨δ, hδ, fun φ hφ ↦ ?_⟩
    rw [Real.dist_eq]
    have hφ_ae : ∀ᵐ x ∂μ, (φ.1 : α → ℝ) x = 0 ∨ (φ.1 : α → ℝ) x = 1 := φ.2
    have hbd_φ : ∀ᵐ x ∂μ, |(φ.1 : α → ℝ) x| ≤ 1 := hφ_ae.mono fun x hx ↦ by
      rcases hx with h0 | h1
      · simp [h0]
      · simp [h1]
    have hφ₀_ae : ∀ᵐ x ∂μ, (φ₀.1 : α → ℝ) x = 0 ∨ (φ₀.1 : α → ℝ) x = 1 := φ₀.2
    have hbd_φ₀ : ∀ᵐ x ∂μ, |(φ₀.1 : α → ℝ) x| ≤ 1 := hφ₀_ae.mono fun x hx ↦ by
      rcases hx with h0 | h1
      · simp [h0]
      · simp [h1]
    have hi1 : Integrable (fun x ↦ (φ.1 : α → ℝ) x * d x) μ :=
      hd_i.bdd_mul (Lp.aestronglyMeasurable φ.1) (hbd_φ.mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hx)
    have hi2 : Integrable (fun x ↦ (φ₀.1 : α → ℝ) x * d x) μ :=
      hd_i.bdd_mul (Lp.aestronglyMeasurable φ₀.1) (hbd_φ₀.mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hx)
    rw [← integral_sub hi1 hi2]
    have hdiff_ae : ∀ᵐ x ∂μ, (φ.1 : α → ℝ) x ≠ (φ₀.1 : α → ℝ) x →
        |(φ.1 : α → ℝ) x - (φ₀.1 : α → ℝ) x| = 1 := by
      filter_upwards [φ.2, φ₀.2] with x hx1 hx2 hne
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> simp [h1, h2] at hne ⊢
    let D : Set α := {x | (φ.1 : α → ℝ) x ≠ (φ₀.1 : α → ℝ) x}
    have hμD : μ.real D < δ := by
      have hdist : ‖φ.1 - φ₀.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hφ
      rw [lp_one_norm_eq_integral_abs] at hdist
      have heq_I : ∫ x, |(φ.1 - φ₀.1 : Lp ℝ 1 μ) x| ∂μ = μ.real D := by
        have h1 := integral_congr_ae (Lp.coeFn_sub φ.1 φ₀.1)
        have hmk1 := (Lp.aestronglyMeasurable φ.1).ae_eq_mk
        have hmk2 := (Lp.aestronglyMeasurable φ₀.1).ae_eq_mk
        set D' : Set α := {x | (Lp.aestronglyMeasurable φ.1).mk φ.1 x ≠
            (Lp.aestronglyMeasurable φ₀.1).mk φ₀.1 x}
        have hD'_m : MeasurableSet D' :=
          (measurableSet_eq_fun (Lp.aestronglyMeasurable φ.1).stronglyMeasurable_mk.measurable
            (Lp.aestronglyMeasurable φ₀.1).stronglyMeasurable_mk.measurable).compl
        have hD_ae : D' =ᵐ[μ] D := by
          filter_upwards [hmk1, hmk2] with x hx1 hx2; simp [D, D', ← hx1, ← hx2]
        have hae : (fun x ↦ |(φ.1 - φ₀.1 : Lp ℝ 1 μ) x|) =ᵐ[μ]
            D'.indicator fun _ ↦ (1 : ℝ) := by
          filter_upwards [Lp.coeFn_sub φ.1 φ₀.1, hdiff_ae, hD_ae] with x hsub hdiff hda
          rw [hsub]; change |(φ.1 : α → ℝ) x - (φ₀.1 : α → ℝ) x| = _
          by_cases hxD : x ∈ D
          · have hxD' : x ∈ D' := hda.mpr hxD
            rw [Set.indicator_of_mem hxD', hdiff hxD]
          · have hxD' : x ∉ D' := fun h ↦ hxD (hda.mp h)
            rw [Set.indicator_of_notMem hxD']
            simp only [D, mem_ofPred_eq, not_not] at hxD; rw [hxD, sub_self, abs_zero]
        rw [integral_congr_ae hae, integral_indicator hD'_m, setIntegral_const, smul_eq_mul,
            mul_one, measureReal_congr hD_ae]
      rwa [heq_I] at hdist
    have hD_int_bd : ∫ x, |(φ.1 : α → ℝ) x * d x - (φ₀.1 : α → ℝ) x * d x| ∂μ =
        ∫ x in D, |d x| ∂μ := by
      have hmk1 := (Lp.aestronglyMeasurable φ.1).ae_eq_mk
      have hmk2 := (Lp.aestronglyMeasurable φ₀.1).ae_eq_mk
      set D' : Set α := {x | (Lp.aestronglyMeasurable φ.1).mk φ.1 x ≠
          (Lp.aestronglyMeasurable φ₀.1).mk φ₀.1 x}
      have hD'_m : MeasurableSet D' :=
        (measurableSet_eq_fun (Lp.aestronglyMeasurable φ.1).stronglyMeasurable_mk.measurable
          (Lp.aestronglyMeasurable φ₀.1).stronglyMeasurable_mk.measurable).compl
      have hD_ae : D' =ᵐ[μ] D := by
        filter_upwards [hmk1, hmk2] with x hx1 hx2; simp [D, D', ← hx1, ← hx2]
      have hae : (fun x ↦ |(φ.1 : α → ℝ) x * d x - (φ₀.1 : α → ℝ) x * d x|) =ᵐ[μ]
          D'.indicator (fun x ↦ |d x|) := by
        filter_upwards [hdiff_ae, hD_ae] with x hdiff hda
        rw [← sub_mul, abs_mul]
        by_cases hxD : x ∈ D
        · have hxD' : x ∈ D' := hda.mpr hxD
          rw [Set.indicator_of_mem hxD', hdiff hxD, one_mul]
        · have hxD' : x ∉ D' := fun h ↦ hxD (hda.mp h)
          rw [Set.indicator_of_notMem hxD']
          simp only [D, mem_ofPred_eq, not_not] at hxD; rw [hxD, sub_self, abs_zero, zero_mul]
      rw [integral_congr_ae hae, integral_indicator hD'_m, setIntegral_congr_set hD_ae]
    calc |∫ x, ((φ.1 : α → ℝ) x * d x - (φ₀.1 : α → ℝ) x * d x) ∂μ|
        ≤ ∫ x, |(φ.1 : α → ℝ) x * d x - (φ₀.1 : α → ℝ) x * d x| ∂μ :=
          abs_integral_le_integral_abs
      _ = ∫ x in D, |d x| ∂μ := hD_int_bd
      _ < ε := hδ_ac D hμD
  -- Apply Baire category to prove uniform absolute continuity of `s ↦ ∫_s h n`.
  have hset_uac : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, ∀ s : Set α, MeasurableSet s → μ.real s < δ →
        |∫ x in s, (h n : α → ℝ) x ∂μ| ≤ ε := by
    intro ε hε
    let ε₀ : ℝ := ε / 3
    have hε₀ : 0 < ε₀ := by positivity
    let F : ℕ → Set X := fun N ↦
      ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
        {φ : X | |∫ x, (φ.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ| ≤ ε₀}
    have hF_closed : ∀ N, IsClosed (F N) := fun N ↦
      isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
          isClosed_le (hcont_pair m n).abs continuous_const
    have hF_cover : ⋃ N : ℕ, F N = univ := by
      refine eq_univ_of_forall fun φ ↦ ?_
      set S : Set α := {x | (Lp.aestronglyMeasurable φ.1).mk φ.1 x = 1}
      have hS_m : MeasurableSet S :=
        measurableSet_eq_fun (Lp.aestronglyMeasurable φ.1).stronglyMeasurable_mk.measurable
          measurable_const
      have hφ_ind : (φ.1 : α → ℝ) =ᵐ[μ] S.indicator fun _ ↦ (1 : ℝ) := by
        filter_upwards [φ.2, (Lp.aestronglyMeasurable φ.1).ae_eq_mk] with x hx hmk
        rcases hx with h0 | h1
        · have : x ∉ S := by simp [S, ← hmk, h0]
          simp [h0, this]
        · have : x ∈ S := by simp [S, ← hmk, h1]
          simp [h1, this]
      have hI_eq : ∀ n, ∫ x, (φ.1 : α → ℝ) x * (h n : α → ℝ) x ∂μ =
          ∫ x in S, (h n : α → ℝ) x ∂μ := fun n ↦ by
        rw [← integral_indicator hS_m]
        exact integral_congr_ae (hφ_ind.mono fun x hx ↦ by
          dsimp only; rw [hx]; by_cases hxs : x ∈ S <;> simp [hxs])
      have hcauchy : CauchySeq (fun n ↦ ∫ x in S, (h n : α → ℝ) x ∂μ) := (ht S hS_m).cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε₀ hε₀
      refine mem_iUnion.mpr ⟨N, ?_⟩
      simp only [F, mem_iInter, mem_ofPred_eq]
      intro m hm n hn
      have hsub : ∫ x, (φ.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ =
          (∫ x in S, (h m : α → ℝ) x ∂μ) - ∫ x in S, (h n : α → ℝ) x ∂μ := by
        have hφ_ae : ∀ᵐ x ∂μ, (φ.1 : α → ℝ) x = 0 ∨ (φ.1 : α → ℝ) x = 1 := φ.2
        have hbd : ∀ᵐ x ∂μ, |(φ.1 : α → ℝ) x| ≤ 1 := hφ_ae.mono fun x hx ↦ by
          rcases hx with h0 | h1
          · simp [h0]
          · simp [h1]
        have hi1 : Integrable (fun x ↦ (φ.1 : α → ℝ) x * (h m : α → ℝ) x) μ :=
          (lp_one_integrable (h m)).bdd_mul (Lp.aestronglyMeasurable φ.1)
            (hbd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
        have hi2 : Integrable (fun x ↦ (φ.1 : α → ℝ) x * (h n : α → ℝ) x) μ :=
          (lp_one_integrable (h n)).bdd_mul (Lp.aestronglyMeasurable φ.1)
            (hbd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
        simp_rw [mul_sub]; rw [integral_sub hi1 hi2, hI_eq m, hI_eq n]
      rw [hsub]; exact (by simpa [Real.dist_eq] using hN m hm n hn : _ < ε₀).le
    have : Nonempty X := ⟨⟨(0 : Lp ℝ 1 μ), (Lp.coeFn_zero ℝ 1 μ).mono fun _ h ↦ Or.inl h⟩⟩
    obtain ⟨N₀, hN₀_ne⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
    obtain ⟨φ₀, hφ₀⟩ := hN₀_ne
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hφ₀)
    -- Extract `S₀` representing `φ₀` and show `μ.real s < r ⇒ |∫_s (h m - h n)| ≤ 2 ε₀`.
    set S₀ : Set α := {x | (Lp.aestronglyMeasurable φ₀.1).mk φ₀.1 x = 1}
    have hS₀_m : MeasurableSet S₀ :=
      measurableSet_eq_fun (Lp.aestronglyMeasurable φ₀.1).stronglyMeasurable_mk.measurable
        measurable_const
    have hφ₀_ind : (φ₀.1 : α → ℝ) =ᵐ[μ] S₀.indicator fun _ ↦ (1 : ℝ) := by
      filter_upwards [φ₀.2, (Lp.aestronglyMeasurable φ₀.1).ae_eq_mk] with x hx hmk
      rcases hx with h0 | h1
      · have hns : x ∉ S₀ := by simp [S₀, ← hmk, h0]
        simp [h0, hns]
      · have hs : x ∈ S₀ := by simp [S₀, ← hmk, h1]
        simp [h1, hs]
    have htail_bd : ∀ s : Set α, MeasurableSet s → μ.real s < r →
        ∀ n : ℕ, N₀ ≤ n → |∫ x in s, (h n : α → ℝ) x ∂μ| ≤
          2 * ε₀ + |∫ x in s, (g : α → ℝ) x ∂μ| := by
      intro s hs hsr n hn
      let S₁ : Set α := S₀ ∪ s
      let S₂ : Set α := S₀ \ s
      have hS₁_m : MeasurableSet S₁ := hS₀_m.union hs
      have hS₂_m : MeasurableSet S₂ := hS₀_m.diff hs
      let φ₁ : X := ⟨(memLp_indicator_const 1 hS₁_m (1 : ℝ) (Or.inr (measure_ne_top μ S₁))).toLp
        (S₁.indicator fun _ ↦ (1 : ℝ)), hmem_ind S₁ hS₁_m⟩
      let φ₂ : X := ⟨(memLp_indicator_const 1 hS₂_m (1 : ℝ) (Or.inr (measure_ne_top μ S₂))).toLp
        (S₂.indicator fun _ ↦ (1 : ℝ)), hmem_ind S₂ hS₂_m⟩
      have hd1 : dist φ₁ φ₀ < r := by
        rw [Subtype.dist_eq, dist_eq_norm, lp_one_norm_eq_integral_abs]
        have hae : (fun x ↦ |(φ₁.1 - φ₀.1 : Lp ℝ 1 μ) x|) =ᵐ[μ]
            (s \ S₀).indicator fun _ ↦ (1 : ℝ) := by
          filter_upwards [Lp.coeFn_sub φ₁.1 φ₀.1,
            MemLp.coeFn_toLp (memLp_indicator_const 1 hS₁_m (1 : ℝ)
              (Or.inr (measure_ne_top μ S₁))),
            hφ₀_ind] with x hsub h1 h0
          rw [hsub]; change |(φ₁.1 : α → ℝ) x - (φ₀.1 : α → ℝ) x| = _
          rw [h1, h0]
          by_cases hxs : x ∈ s <;> by_cases hx0 : x ∈ S₀ <;> simp [S₁, hxs, hx0]
        rw [integral_congr_ae hae, integral_indicator (hs.diff hS₀_m),
            setIntegral_const, smul_eq_mul, mul_one]
        exact lt_of_le_of_lt (measureReal_mono Set.sdiff_subset) hsr
      have hd2 : dist φ₂ φ₀ < r := by
        rw [Subtype.dist_eq, dist_eq_norm, lp_one_norm_eq_integral_abs]
        have hae : (fun x ↦ |(φ₂.1 - φ₀.1 : Lp ℝ 1 μ) x|) =ᵐ[μ]
            (S₀ ∩ s).indicator fun _ ↦ (1 : ℝ) := by
          filter_upwards [Lp.coeFn_sub φ₂.1 φ₀.1,
            MemLp.coeFn_toLp (memLp_indicator_const 1 hS₂_m (1 : ℝ)
              (Or.inr (measure_ne_top μ S₂))),
            hφ₀_ind] with x hsub h2 h0
          rw [hsub]; change |(φ₂.1 : α → ℝ) x - (φ₀.1 : α → ℝ) x| = _
          rw [h2, h0]
          by_cases hxs : x ∈ s <;> by_cases hx0 : x ∈ S₀ <;> simp [S₂, hxs, hx0]
        rw [integral_congr_ae hae, integral_indicator (hS₀_m.inter hs),
            setIntegral_const, smul_eq_mul, mul_one]
        exact lt_of_le_of_lt (measureReal_mono inter_subset_right) hsr
      have hmn_bd : ∀ m : ℕ, N₀ ≤ m →
          |∫ x in s, ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ| ≤ 2 * ε₀ := fun m hm ↦ by
        have h1 := hball hd1; have h2 := hball hd2
        simp only [F, mem_iInter, mem_ofPred_eq] at h1 h2
        have h1' := h1 m hm n hn; have h2' := h2 m hm n hn
        have hi_eq : ∫ x in s, ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ =
            (∫ x, (φ₁.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ) -
            (∫ x, (φ₂.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ) := by
          have hd_i : Integrable (fun x ↦ (h m : α → ℝ) x - (h n : α → ℝ) x) μ :=
            (lp_one_integrable (h m)).sub (lp_one_integrable (h n))
          have hφ₁_ae : ∀ᵐ x ∂μ, (φ₁.1 : α → ℝ) x = 0 ∨ (φ₁.1 : α → ℝ) x = 1 := φ₁.2
          have hbd1 : ∀ᵐ x ∂μ, |(φ₁.1 : α → ℝ) x| ≤ 1 := hφ₁_ae.mono fun x hx ↦ by
            rcases hx with h0 | h1
            · simp [h0]
            · simp [h1]
          have hφ₂_ae : ∀ᵐ x ∂μ, (φ₂.1 : α → ℝ) x = 0 ∨ (φ₂.1 : α → ℝ) x = 1 := φ₂.2
          have hbd2 : ∀ᵐ x ∂μ, |(φ₂.1 : α → ℝ) x| ≤ 1 := hφ₂_ae.mono fun x hx ↦ by
            rcases hx with h0 | h1
            · simp [h0]
            · simp [h1]
          have hi1 := hd_i.bdd_mul (Lp.aestronglyMeasurable φ₁.1)
            (hbd1.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
          have hi2 := hd_i.bdd_mul (Lp.aestronglyMeasurable φ₂.1)
            (hbd2.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
          rw [← integral_sub hi1 hi2, ← integral_indicator hs]
          refine integral_congr_ae ?_
          filter_upwards [
            MemLp.coeFn_toLp (memLp_indicator_const 1 hS₁_m (1 : ℝ)
              (Or.inr (measure_ne_top μ S₁))),
            MemLp.coeFn_toLp (memLp_indicator_const 1 hS₂_m (1 : ℝ)
              (Or.inr (measure_ne_top μ S₂)))] with x hx1 hx2
          change _ = (φ₁.1 : α → ℝ) x * _ - (φ₂.1 : α → ℝ) x * _
          rw [hx1, hx2]
          by_cases hxs : x ∈ s <;> by_cases hx0 : x ∈ S₀ <;> simp [S₁, S₂, hxs, hx0]
        rw [hi_eq]; linarith [abs_sub (∫ x, (φ₁.1 : α → ℝ) x *
          ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ)
          (∫ x, (φ₂.1 : α → ℝ) x * ((h m : α → ℝ) x - (h n : α → ℝ) x) ∂μ)]
      have hgm_bd : |∫ x in s, (g : α → ℝ) x ∂μ - ∫ x in s, (h n : α → ℝ) x ∂μ| ≤ 2 * ε₀ := by
        have ht_sub : Tendsto (fun m : ℕ ↦
            |∫ x in s, (h m : α → ℝ) x ∂μ - ∫ x in s, (h n : α → ℝ) x ∂μ|)
            atTop (𝓝 |∫ x in s, (g : α → ℝ) x ∂μ - ∫ x in s, (h n : α → ℝ) x ∂μ|) :=
          (continuous_abs.tendsto _).comp ((ht s hs).sub_const _)
        exact le_of_tendsto ht_sub ((eventually_ge_atTop N₀).mono fun m hm ↦ by
          rw [← integral_sub (lp_one_integrable (h m)).integrableOn
            (lp_one_integrable (h n)).integrableOn]
          exact hmn_bd m hm)
      have htri : |∫ x in s, (h n : α → ℝ) x ∂μ| ≤
          |∫ x in s, (g : α → ℝ) x ∂μ - ∫ x in s, (h n : α → ℝ) x ∂μ| +
          |∫ x in s, (g : α → ℝ) x ∂μ| := by
        have := abs_sub_le (∫ x in s, (h n : α → ℝ) x ∂μ) (∫ x in s, (g : α → ℝ) x ∂μ) 0
        simp only [sub_zero] at this
        rwa [abs_sub_comm] at this
      linarith
    -- Shrink `δ` for `g` and finitely many `h n` (`n < N₀`).
    obtain ⟨δg, hδg, hδg_ac⟩ := exists_pos_setIntegral_lt_of_integrable (lp_one_integrable g) hε₀
    have hex_fin : ∀ n : ℕ, ∃ δn : ℝ, 0 < δn ∧
        ∀ s : Set α, MeasurableSet s → μ.real s < δn →
          ∫ x in s, |(h n : α → ℝ) x| ∂μ ≤ ε := fun n ↦ by
      obtain ⟨δn, hδn, hac⟩ := exists_pos_setIntegral_lt_of_integrable (lp_one_integrable (h n)) hε
      exact ⟨δn, hδn, fun s _ hμs ↦ (hac s hμs).le⟩
    choose δn hδn_pos hδn_ac using hex_fin
    let δ : ℝ := min (min r δg) ((Finset.range (N₀ + 1)).inf' ⟨0, by simp⟩ δn)
    have hδ_pos : 0 < δ := lt_min (lt_min hr hδg)
      ((Finset.lt_inf'_iff _).mpr fun n _ ↦ hδn_pos n)
    refine ⟨δ, hδ_pos, fun n s hs hμs ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have h1 := htail_bd s hs (lt_of_lt_of_le hμs ((min_le_left _ _).trans (min_le_left _ _))) n hn
      have h2 : |∫ x in s, (g : α → ℝ) x ∂μ| ≤ ε₀ := by
        calc |∫ x in s, (g : α → ℝ) x ∂μ|
            ≤ ∫ x in s, |(g : α → ℝ) x| ∂μ := abs_integral_le_integral_abs
          _ ≤ ε₀ := (hδg_ac s (lt_of_lt_of_le hμs ((min_le_left _ _).trans (min_le_right _ _)))).le
      dsimp [ε₀] at h1 h2; linarith
    · have hn_mem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hμn : μ.real s < δn n :=
        lt_of_lt_of_le hμs ((min_le_right _ _).trans (Finset.inf'_le _ hn_mem))
      exact (abs_integral_le_integral_abs).trans (hδn_ac n s hs hμn)
  refine unifIntegrable_iff'.mpr fun ε hε ↦ ?_
  by_cases hεtop : ε = ⊤
  · subst hεtop; exact ⟨1, one_pos, fun _ _ _ _ ↦ le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨δ, hδ, hδ_bd⟩ := hset_uac (ε.toReal / 2) (by positivity)
  refine ⟨ENNReal.ofReal (δ / 2), ENNReal.ofReal_pos.mpr (by positivity), fun n s hs hμs ↦ ?_⟩
  rw [eLpNorm_one_restrict_eq (lp_one_integrable (h n))]
  have hμr : μ.real s < δ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμs
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    change μ.real s ≤ δ / 2 at h1; linarith
  set sp : Set α := s ∩ {x | 0 ≤ (Lp.aestronglyMeasurable (h n)).mk (h n) x}
  set sn : Set α := s ∩ {x | (Lp.aestronglyMeasurable (h n)).mk (h n) x < 0}
  have hsp_m : MeasurableSet sp := hs.inter (measurableSet_le measurable_const
    (Lp.aestronglyMeasurable (h n)).stronglyMeasurable_mk.measurable)
  have hsn_m : MeasurableSet sn := hs.inter (measurableSet_lt
    (Lp.aestronglyMeasurable (h n)).stronglyMeasurable_mk.measurable measurable_const)
  have hsplit : ∫ x in s, |(h n : α → ℝ) x| ∂μ =
      (∫ x in sp, (h n : α → ℝ) x ∂μ) - (∫ x in sn, (h n : α → ℝ) x ∂μ) := by
    have hdisj : Disjoint sp sn := Set.disjoint_left.mpr fun x ⟨_, h1⟩ ⟨_, h2⟩ ↦
      not_lt_of_ge (show (0 : ℝ) ≤ (Lp.aestronglyMeasurable (h n)).mk (h n) x from h1) h2
    have hunion : sp ∪ sn = s := by ext x; by_cases hx : x ∈ s <;> simp [sp, sn, hx, le_or_gt]
    have h1 : ∫ x in sp, |(h n : α → ℝ) x| ∂μ = ∫ x in sp, (h n : α → ℝ) x ∂μ :=
      integral_congr_ae (by
        filter_upwards [(Lp.aestronglyMeasurable (h n)).ae_eq_mk.restrict,
          ae_restrict_mem hsp_m] with x hmk ⟨_, hnn⟩
        rw [abs_of_nonneg (by rwa [hmk])])
    have h2 : ∫ x in sn, |(h n : α → ℝ) x| ∂μ = -(∫ x in sn, (h n : α → ℝ) x ∂μ) := by
      rw [← integral_neg]
      exact integral_congr_ae (by
        filter_upwards [(Lp.aestronglyMeasurable (h n)).ae_eq_mk.restrict,
          ae_restrict_mem hsn_m] with x hmk ⟨_, hlt⟩
        rw [abs_of_neg (by rwa [hmk])])
    rw [← hunion, setIntegral_union hdisj hsn_m
      (lp_one_integrable (h n)).abs.integrableOn (lp_one_integrable (h n)).abs.integrableOn, h1, h2]
    ring
  have hbdp := hδ_bd n sp hsp_m (lt_of_le_of_lt (measureReal_mono inter_subset_left) hμr)
  have hbdn := hδ_bd n sn hsn_m (lt_of_le_of_lt (measureReal_mono inter_subset_left) hμr)
  rw [← ENNReal.ofReal_toReal hεtop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsplit]
  linarith [(le_abs_self _).trans hbdp, (neg_le_abs _).trans hbdn]

/-! ### Part 4: Dunford–Pettis Theorem (1939) -/

/-- **Dunford–Pettis Theorem (forward direction)**: every sequence in a uniformly integrable
(and `L¹`-bounded) subset of `Lp ℝ 1 μ` on a finite measure space has a weakly convergent
subsequence in `Lp ℝ 1 μ` (no separability assumption on `α` or `μ`). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Dunford–Pettis theorem)"]
theorem ui_imp_weakly_seq_compact {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hUI : UniformIntegrable (fun n ↦ (f n : α → ℝ)) 1 μ) :
    ∃ g : Lp ℝ 1 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ Λ : StrongDual ℝ (Lp ℝ 1 μ), Tendsto (fun k ↦ Λ (f (φ k))) atTop (𝓝 (Λ g)) := by
  -- Step 1: Truncate `f n` at height `M : ℕ` into the reflexive Hilbert space `Lp ℝ 2 μ`.
  let fM : ℕ → ℕ → Lp ℝ 2 μ := fun M n ↦
    (MemLp.of_bound
      (((aestronglyMeasurable_const (b := -(M : ℝ))).sup
        ((aestronglyMeasurable_const (b := (M : ℝ))).inf (Lp.aestronglyMeasurable (f n)))))
      (M : ℝ) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_truncReal_le (Nat.cast_nonneg M) _)).toLp
      (fun x ↦ truncReal (M : ℝ) (f n x))
  have hfM_bdd : ∀ M : ℕ, IsBounded (range (fM M)) := fun M ↦ by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨(M : ℝ) * Real.sqrt (μ.real univ), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
    have hle : eLpNorm (fM M n) 2 μ ≤ ENNReal.ofReal (M : ℝ) * (μ univ) ^ (1 / 2 : ℝ) := by
      calc eLpNorm (fM M n) 2 μ
          = eLpNorm (fun x ↦ truncReal (M : ℝ) (f n x)) 2 μ := eLpNorm_congr_ae (MemLp.coeFn_toLp _)
        _ ≤ eLpNorm (fun _ : α ↦ (M : ℝ)) 2 μ :=
            eLpNorm_mono_ae
              ((aestronglyMeasurable_const (b := -(M : ℝ))).sup
                ((aestronglyMeasurable_const (b := (M : ℝ))).inf (Lp.aestronglyMeasurable (f n))))
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg M)]
                exact abs_truncReal_le (Nat.cast_nonneg M) _)
        _ = ENNReal.ofReal (M : ℝ) * (μ univ) ^ (1 / 2 : ℝ) := by
            by_cases hμ0 : μ = 0
            · rw [hμ0]; simp [eLpNorm_measure_zero]
            · rw [eLpNorm_const (M : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ0]
              simp
    have hfin : ENNReal.ofReal (M : ℝ) * (μ univ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
    have htr := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg M),
         ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at htr
  -- Step 2: Cantor diagonalization via `boundedSequence_weakly_convergent_subsequence`.
  have hdiag : ∀ M : ℕ, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (gM : Lp ℝ 2 μ) (θ : ℕ → ℕ), StrictMono θ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (fM M (ψ (θ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) gM)) := fun M ψ hψ ↦
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence
      ((hfM_bdd M).subset (range_comp_subset_range ψ (fM M)))
  let recStep : (M : ℕ) → { p : (ℕ → ℕ) × (Lp ℝ 2 μ) // StrictMono p.1 } :=
    Nat.rec
      (by
        have h := hdiag 0 id strictMono_id
        exact ⟨(Classical.choose (Classical.choose_spec h), Classical.choose h),
          (Classical.choose_spec (Classical.choose_spec h)).1⟩)
      (fun M prev ↦ by
        have h := hdiag (M + 1) prev.1.1 prev.2
        let θ := Classical.choose (Classical.choose_spec h)
        let gM := Classical.choose h
        exact ⟨(prev.1.1 ∘ θ, gM), prev.2.comp (Classical.choose_spec (Classical.choose_spec h)).1⟩)
  let φ : ℕ → ℕ := fun k ↦ (recStep k).1.1 k
  have hrec_step : ∀ M : ℕ, ∃ θ : ℕ → ℕ, StrictMono θ ∧
      (recStep (M + 1)).1.1 = (recStep M).1.1 ∘ θ := fun M ↦
    ⟨Classical.choose (Classical.choose_spec (hdiag (M + 1) (recStep M).1.1 (recStep M).2)),
     (Classical.choose_spec
       (Classical.choose_spec (hdiag (M + 1) (recStep M).1.1 (recStep M).2))).1,
     rfl⟩
  have hφ_sub : ∀ M k : ℕ, M ≤ k → ∃ j : ℕ, φ k = (recStep M).1.1 j ∧ k ≤ j := by
    intro M k hMk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMk
    have hiter : ∀ (d' j : ℕ), ∃ t : ℕ, (recStep (M + d')).1.1 j = (recStep M).1.1 t ∧ j ≤ t := by
      intro d'
      induction d' with
      | zero => intro j; exact ⟨j, rfl, le_rfl⟩
      | succ d' ih' =>
        intro j
        obtain ⟨θ', hθ', heq'⟩ := hrec_step (M + d')
        obtain ⟨t, ht, hjt⟩ := ih' (θ' j)
        exact ⟨t, by rw [show M + (d' + 1) = M + d' + 1 by omega, heq']; exact ht,
          (hθ'.id_le j).trans hjt⟩
    exact hiter d (M + d)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨θ, hθ, heq⟩ := hrec_step k
    dsimp [φ]; rw [heq]
    exact (recStep k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hθ.id_le (k + 1)))
  let gM : ℕ → Lp ℝ 2 μ := fun M ↦ (recStep M).1.2
  have hweak_M : ∀ M : ℕ, ∀ Λ : StrongDual ℝ (Lp ℝ 1 μ),
      Tendsto (fun k ↦ Λ (lpTwoToOne (fM M (φ k)))) atTop (𝓝 (Λ (lpTwoToOne (gM M)))) := by
    intro M Λ
    have hconv_base : Tendsto (fun j ↦ (Λ.comp lpTwoToOne) (fM M ((recStep M).1.1 j)))
        atTop (𝓝 ((Λ.comp lpTwoToOne) (gM M))) := by
      have hw : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (fM M ((recStep M).1.1 j)))
          atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (gM M))) := by
        cases M with
        | zero => exact (Classical.choose_spec (Classical.choose_spec (hdiag 0 id strictMono_id))).2
        | succ M' =>
          exact (Classical.choose_spec
            (Classical.choose_spec (hdiag (M' + 1) (recStep M').1.1 (recStep M').2))).2
      have hflip : Function.Injective ((topDualPairing ℝ (Lp ℝ 2 μ)).flip) := fun x y hxy ↦
        sub_eq_zero.mp (by
          by_contra hne
          obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr hne)
          have h0 : ((topDualPairing ℝ (Lp ℝ 2 μ)).flip x) ψ =
              ((topDualPairing ℝ (Lp ℝ 2 μ)).flip y) ψ := by rw [hxy]
          have h1 : ψ (x - y) = 0 := by simpa [topDualPairing, map_sub] using sub_eq_zero.mpr h0
          rw [hψ] at h1; exact (norm_ne_zero_iff.mpr hne) h1)
      exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ (Lp ℝ 2 μ)).flip
        hflip).mp hw (Λ.comp lpTwoToOne)
    have htail_idx : ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K,
        dist ((Λ.comp lpTwoToOne) (fM M (φ k))) ((Λ.comp lpTwoToOne) (gM M)) < (N + 1 : ℝ)⁻¹ :=
      fun N ↦ by
        obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hconv_base ((N + 1 : ℝ)⁻¹) (by positivity)
        refine ⟨max M J, fun k hk ↦ ?_⟩
        obtain ⟨j, hj, hkj⟩ := hφ_sub M k ((le_max_left M J).trans hk)
        rw [hj]; exact hJ j (((le_max_right M J).trans hk).trans hkj)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    obtain ⟨K, hK⟩ := htail_idx N
    refine ⟨K, fun k hk ↦ (hK k hk).trans ?_⟩
    exact (inv_lt_comm₀ (by positivity) hε).mpr (by linarith)
  -- Step 3: Uniform truncation tail bound `sup_n ‖f n - lpTwoToOne (fM M n)‖₁ → 0`.
  have htrunc_unif : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ n : ℕ,
      ‖f n - lpTwoToOne (fM M n)‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨R, hR⟩ := ((uniformIntegrable_iff (le_refl 1) ENNReal.one_ne_top).mp hUI).2
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨Nat.ceil (R : ℝ), fun M hM n ↦ ?_⟩
    have hRM : (R : ℝ) ≤ (M : ℝ) := (Nat.le_ceil (R : ℝ)).trans (Nat.cast_le.mpr hM)
    rw [lp_one_norm_eq_integral_abs]
    have hfM_coe : (fM M n : α → ℝ) =ᵐ[μ] fun x ↦ truncReal (M : ℝ) (f n x) :=
      MemLp.coeFn_toLp _
    have hae : (fun x ↦ |(f n - lpTwoToOne (fM M n) : Lp ℝ 1 μ) x|) =ᵐ[μ]
        fun x ↦ |f n x - truncReal (M : ℝ) (f n x)| := by
      filter_upwards [Lp.coeFn_sub (f n) (lpTwoToOne (fM M n)),
        lpTwoToOne_coeFn (fM M n), hfM_coe] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [integral_congr_ae hae]
    have hfi := lp_one_integrable (f n)
    have hmk := hfi.aestronglyMeasurable.ae_eq_mk
    set S : Set α := {y | R ≤ ‖hfi.aestronglyMeasurable.mk (f n) y‖₊}
    have hS_m : MeasurableSet S := measurableSet_le measurable_const
      hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.nnnorm
    have hind_ae : ({y : α | R ≤ ‖f n y‖₊}.indicator (f n : α → ℝ)) =ᵐ[μ]
        S.indicator (f n : α → ℝ) :=
      hmk.mono fun x hx ↦ by
        by_cases h : x ∈ S
        · have h' : x ∈ {y : α | R ≤ ‖f n y‖₊} := by
            change R ≤ ‖hfi.aestronglyMeasurable.mk (f n) x‖₊ at h
            rwa [← hx] at h
          simp [h, h']
        · have h' : x ∉ {y : α | R ≤ ‖f n y‖₊} := fun hmem ↦ h (by
            change R ≤ ‖hfi.aestronglyMeasurable.mk (f n) x‖₊
            rwa [← hx])
          simp [h, h']
    have hind_R : Integrable ({y : α | R ≤ ‖f n y‖₊}.indicator (f n : α → ℝ)) μ :=
      (hfi.indicator hS_m).congr hind_ae.symm
    have hbd := hR n
    rw [eLpNorm_one_eq_ofReal_integral_abs hind_R] at hbd
    have hle := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hbd
    have htrunc_i : Integrable (fun x ↦ |f n x - truncReal (M : ℝ) (f n x)|) μ :=
      ((hfi.sub (lp_one_integrable (lpTwoToOne (fM M n)))).congr (by
        filter_upwards [lpTwoToOne_coeFn (fM M n), hfM_coe] with x h1 h2
        change (f n : α → ℝ) x - (lpTwoToOne (fM M n) : α → ℝ) x = _
        rw [h1, h2])).abs
    calc ∫ x, |f n x - truncReal (M : ℝ) (f n x)| ∂μ
        ≤ ∫ x, |({y : α | R ≤ ‖f n y‖₊}.indicator (f n : α → ℝ)) x| ∂μ := by
          refine integral_mono htrunc_i hind_R.abs fun x ↦ ?_
          have h1 := abs_sub_truncReal_le_ind (Nat.cast_nonneg M) (f n) x
          refine h1.trans ?_
          by_cases hxR : R ≤ ‖f n x‖₊
          · rw [Set.indicator_of_mem (show x ∈ {y : α | R ≤ ‖f n y‖₊} from hxR)]
            by_cases hxM : (M : ℝ) ≤ |f n x|
            · rw [Set.indicator_of_mem (show x ∈ {y : α | (M : ℝ) ≤ |f n y|} from hxM)]
            · rw [Set.indicator_of_notMem (show x ∉ {y : α | (M : ℝ) ≤ |f n y|} from hxM)]
              exact abs_nonneg _
          · have hxM : ¬ (M : ℝ) ≤ |f n x| := fun h ↦ hxR (by
              have : (R : ℝ) ≤ (‖f n x‖₊ : ℝ) := by simpa [Real.norm_eq_abs] using hRM.trans h
              exact NNReal.coe_le_coe.mp this)
            rw [Set.indicator_of_notMem (show x ∉ {y : α | R ≤ ‖f n y‖₊} from hxR),
                Set.indicator_of_notMem (show x ∉ {y : α | (M : ℝ) ≤ |f n y|} from hxM), abs_zero]
      _ ≤ ε := hle
  -- Step 4: `(lpTwoToOne (gM M))` is Cauchy in complete `Lp ℝ 1 μ` by Hahn–Banach!
  have hcauchy : CauchySeq (fun M : ℕ ↦ lpTwoToOne (gM M)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := htrunc_unif (ε / 3) (by positivity)
    refine ⟨M₀, fun M₁ h1 M₂ h2 ↦ ?_⟩
    rw [dist_eq_norm]
    let d : Lp ℝ 1 μ := lpTwoToOne (gM M₁) - lpTwoToOne (gM M₂)
    obtain ⟨Λ, hΛ_le, hΛ_val⟩ := exists_dual_vector'' ℝ d
    have hlim : Tendsto (fun k ↦ Λ (lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k))))
        atTop (𝓝 (Λ d)) := by
      simpa [d, map_sub] using (hweak_M M₁ Λ).sub (hweak_M M₂ Λ)
    have hbd_k : ∀ k, Λ (lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k))) ≤ 2 * (ε / 3) :=
      fun k ↦ by
        calc Λ (lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k)))
          ≤ ‖Λ (lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k)))‖ := le_abs_self _
        _ ≤ ‖Λ‖ * ‖lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k))‖ := Λ.le_opNorm _
        _ ≤ 1 * ‖lpTwoToOne (fM M₁ (φ k)) - lpTwoToOne (fM M₂ (φ k))‖ :=
            mul_le_mul_of_nonneg_right hΛ_le (norm_nonneg _)
        _ = ‖(lpTwoToOne (fM M₁ (φ k)) - f (φ k)) + (f (φ k) - lpTwoToOne (fM M₂ (φ k)))‖ := by
            rw [one_mul]; congr 1; abel
        _ ≤ ‖lpTwoToOne (fM M₁ (φ k)) - f (φ k)‖ + ‖f (φ k) - lpTwoToOne (fM M₂ (φ k))‖ :=
            norm_add_le _ _
        _ = ‖f (φ k) - lpTwoToOne (fM M₁ (φ k))‖ + ‖f (φ k) - lpTwoToOne (fM M₂ (φ k))‖ := by
            rw [norm_sub_rev]
        _ ≤ ε / 3 + ε / 3 := add_le_add (hM₀ M₁ h1 (φ k)) (hM₀ M₂ h2 (φ k))
        _ = 2 * (ε / 3) := by ring
    have hΛ_bd : Λ d ≤ 2 * (ε / 3) := le_of_tendsto hlim (Eventually.of_forall hbd_k)
    rw [hΛ_val] at hΛ_bd; change ‖d‖ ≤ 2 * (ε / 3) at hΛ_bd; linarith
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 5: Conclude `f (φ k) ⇀ g` in `Lp ℝ 1 μ` by `ε / 3`!
  refine ⟨g, φ, hφ_mono, fun Λ ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let CΛ : ℝ := ‖Λ‖ + 1
  have hCΛ : 0 < CΛ := by positivity
  obtain ⟨M₁, hM₁⟩ := htrunc_unif (ε / (3 * CΛ)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hg (ε / (3 * CΛ)) (by positivity)
  let M : ℕ := max M₁ M₂
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hweak_M M Λ) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have ht1 : ‖Λ (f (φ k)) - Λ (lpTwoToOne (fM M (φ k)))‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖Λ (f (φ k) - lpTwoToOne (fM M (φ k)))‖
        ≤ ‖Λ‖ * ‖f (φ k) - lpTwoToOne (fM M (φ k))‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * (ε / (3 * CΛ)) :=
          mul_le_mul_of_nonneg_left (hM₁ M (le_max_left _ _) (φ k)) (norm_nonneg _)
      _ < CΛ * (ε / (3 * CΛ)) := by gcongr; dsimp [CΛ]; linarith
      _ = ε / 3 := by field_simp [hCΛ.ne']
  have ht2 : ‖Λ (lpTwoToOne (fM M (φ k))) - Λ (lpTwoToOne (gM M))‖ < ε / 3 := by
    simpa [Real.dist_eq] using hK k hk
  have ht3 : ‖Λ (lpTwoToOne (gM M)) - Λ g‖ < ε / 3 := by
    rw [← map_sub]
    have hd : ‖lpTwoToOne (gM M) - g‖ < ε / (3 * CΛ) := by
      simpa [dist_eq_norm] using hM₂ M (le_max_right _ _)
    calc ‖Λ (lpTwoToOne (gM M) - g)‖
        ≤ ‖Λ‖ * ‖lpTwoToOne (gM M) - g‖ := Λ.le_opNorm _
      _ ≤ CΛ * ‖lpTwoToOne (gM M) - g‖ := mul_le_mul_of_nonneg_right (by dsimp [CΛ]; linarith)
          (norm_nonneg _)
      _ < CΛ * (ε / (3 * CΛ)) := mul_lt_mul_of_pos_left hd hCΛ
      _ = ε / 3 := by field_simp [hCΛ.ne']
  rw [Real.dist_eq]
  calc |Λ (f (φ k)) - Λ g|
      = |(Λ (f (φ k)) - Λ (lpTwoToOne (fM M (φ k)))) +
         (Λ (lpTwoToOne (fM M (φ k))) - Λ (lpTwoToOne (gM M))) +
         (Λ (lpTwoToOne (gM M)) - Λ g)| := by ring_nf
    _ ≤ |Λ (f (φ k)) - Λ (lpTwoToOne (fM M (φ k)))| +
        |Λ (lpTwoToOne (fM M (φ k))) - Λ (lpTwoToOne (gM M))| +
        |Λ (lpTwoToOne (gM M)) - Λ g| := by
          linarith [abs_add_le (Λ (f (φ k)) - Λ (lpTwoToOne (fM M (φ k))) +
            (Λ (lpTwoToOne (fM M (φ k))) - Λ (lpTwoToOne (gM M))))
            (Λ (lpTwoToOne (gM M)) - Λ g),
            abs_add_le (Λ (f (φ k)) - Λ (lpTwoToOne (fM M (φ k))))
            (Λ (lpTwoToOne (fM M (φ k))) - Λ (lpTwoToOne (gM M)))]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        simp only [Real.norm_eq_abs] at ht1 ht2 ht3; linarith
    _ = ε := by ring

/-- **Dunford–Pettis Theorem (1939, full iff)**: on ANY finite measure space `[IsFiniteMeasure μ]`,
a subset `S : Set (Lp ℝ 1 μ)` is relatively weakly sequentially compact (every sequence in `S`
has a weakly convergent subsequence in `Lp ℝ 1 μ`) if and only if `S` is uniformly integrable
(which in Mathlib's `UniformIntegrable` definition includes `L¹`-boundedness). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Dunford–Pettis theorem, full equivalence)"]
theorem dunford_pettis_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (S : Set (Lp ℝ 1 μ)) :
    (∀ f : ℕ → Lp ℝ 1 μ, (∀ n, f n ∈ S) →
      ∃ g : Lp ℝ 1 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ Λ : StrongDual ℝ (Lp ℝ 1 μ), Tendsto (fun k ↦ Λ (f (φ k))) atTop (𝓝 (Λ g))) ↔
    UniformIntegrable (fun f : S ↦ (f.1 : α → ℝ)) 1 μ := by
  constructor
  · intro hseq
    -- Step 1: `L¹`-boundedness via Uniform Boundedness Principle (`banach_steinhaus`).
    have hbdd : ∃ C : ℝ≥0, ∀ f : S, eLpNorm (f.1 : α → ℝ) 1 μ ≤ C := by
      by_contra hnb; push Not at hnb
      have hex : ∀ n : ℕ, ∃ f : Lp ℝ 1 μ, f ∈ S ∧ (n : ℝ) < ‖f‖ := fun n ↦ by
        obtain ⟨⟨f, hfS⟩, hlt⟩ := hnb (n : ℝ≥0)
        refine ⟨f, hfS, ?_⟩
        rw [Lp.norm_def]
        have := ENNReal.toReal_strict_mono (Lp.memLp f).eLpNorm_ne_top hlt
        simpa using this
      choose f hfS hfgt using hex
      obtain ⟨g, φ, hφ, hw⟩ := hseq f hfS
      let ev : ℕ → StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) :=
        fun k ↦ NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) (f (φ k))
      have hpw : ∀ Λ : StrongDual ℝ (Lp ℝ 1 μ), ∃ CΛ : ℝ, ∀ k, ‖ev k Λ‖ ≤ CΛ := fun Λ ↦ by
        obtain ⟨R, hR⟩ :=
          (Metric.isBounded_range_of_tendsto (fun k ↦ Λ (f (φ k))) (hw Λ)).subset_closedBall 0
        refine ⟨R, fun k ↦ ?_⟩
        have := hR (mem_range_self k)
        simpa [ev, Metric.mem_closedBall, dist_zero_right] using this
      obtain ⟨C, hC⟩ := banach_steinhaus hpw
      obtain ⟨k, hk⟩ := exists_nat_gt C
      have hle : ‖f (φ k)‖ ≤ C := by
        have h1 : ‖ev k‖ ≤ C := hC k
        change ‖NormedSpace.inclusionInDoubleDualLi ℝ (f (φ k))‖ ≤ C at h1
        rwa [LinearIsometry.norm_map] at h1
      have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ.id_le k)
      linarith [hfgt (φ k)]
    -- Step 2: Uniform integrability via `vhs_unifIntegrable_of_setIntegral_tendsto`.
    refine ⟨?_, hbdd⟩
    by_contra hnotui
    rw [unifIntegrable_iff] at hnotui
    push Not at hnotui
    obtain ⟨ε, hε, hbad⟩ := hnotui
    have hex_n : ∀ n : ℕ, ∃ (f : Lp ℝ 1 μ) (s : Set α),
        f ∈ S ∧ μ s ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧ ε < eLpNorm (f : α → ℝ) 1 (μ.restrict s) := fun n ↦ by
      obtain ⟨⟨f, hfS⟩, s, hμs, hlt⟩ := hbad ((2⁻¹ : ℝ≥0∞) ^ n) (ENNReal.pow_pos (by norm_num) n)
      exact ⟨f, s, hfS, hμs, hlt⟩
    choose f s hfS hμs hlt using hex_n
    obtain ⟨g, φ, hφ, hw⟩ := hseq f hfS
    have hset_t : ∀ t : Set α, MeasurableSet t →
        Tendsto (fun k ↦ ∫ x in t, (f (φ k) : α → ℝ) x ∂μ) atTop
          (𝓝 (∫ x in t, (g : α → ℝ) x ∂μ)) := fun t _ ↦ hw (setIntegralCLM t)
    have hui_sub := vhs_unifIntegrable_of_setIntegral_tendsto hset_t
    obtain ⟨δ, hδ, hδ_bd⟩ := unifIntegrable_iff.mp hui_sub ε hε
    have ht_zero : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (φ k)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp hφ.tendsto_atTop
    obtain ⟨k, hk⟩ := (ht_zero.eventually (gt_mem_nhds hδ)).exists
    have := hδ_bd k (s (φ k)) ((hμs (φ k)).trans hk.le)
    exact not_lt_of_ge this (hlt (φ k))
  · intro hUI f hfS
    exact ui_imp_weakly_seq_compact (ui_comp hUI (fun n ↦ ⟨f n, hfS n⟩))

/-- **Set-Integral Characterization of Weak Convergence in `L¹(μ)`**:
for any uniformly integrable sequence `f : ℕ → Lp ℝ 1 μ` and `g : Lp ℝ 1 μ` on a finite measure
space, `f` converges weakly to `g` in `Lp ℝ 1 μ` iff `∫_s f n → ∫_s g` for every measurable `s`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Weak convergence in L¹ via set integrals)"]
theorem dunford_pettis_set_integral_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ} {g : Lp ℝ 1 μ}
    (hUI : UniformIntegrable (fun n ↦ (f n : α → ℝ)) 1 μ) :
    (∀ Λ : StrongDual ℝ (Lp ℝ 1 μ), Tendsto (fun n ↦ Λ (f n)) atTop (𝓝 (Λ g))) ↔
    (∀ s : Set α, MeasurableSet s →
      Tendsto (fun n ↦ ∫ x in s, (f n : α → ℝ) x ∂μ) atTop (𝓝 (∫ x in s, (g : α → ℝ) x ∂μ))) := by
  refine ⟨fun hw s _ ↦ hw (setIntegralCLM s), fun hset Λ ↦ ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨h, φ, hφ, hw⟩ := ui_imp_weakly_seq_compact (ui_comp hUI ns)
  have hhg : h = g := by
    refine Lp.ext ?_
    have heq_I : ∀ s : Set α, MeasurableSet s →
        ∫ x in s, (h : α → ℝ) x ∂μ = ∫ x in s, (g : α → ℝ) x ∂μ := fun s hs ↦
      tendsto_nhds_unique (hw (setIntegralCLM s)) ((hset s hs).comp (hns.comp hφ.tendsto_atTop))
    have hae_sub : ∫ x in {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x ≥ 0},
        ((h - g : Lp ℝ 1 μ) x) ∂μ = 0 := by
      set sp := {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x ≥ 0}
      have hsp_m : MeasurableSet sp := measurableSet_le measurable_const
        (Lp.aestronglyMeasurable (h - g)).stronglyMeasurable_mk.measurable
      have h1 : (fun x ↦ ((h - g : Lp ℝ 1 μ) : α → ℝ) x) =ᵐ[μ.restrict sp]
          fun x ↦ (h : α → ℝ) x - (g : α → ℝ) x := (Lp.coeFn_sub h g).restrict
      rw [integral_congr_ae h1,
          integral_sub (lp_one_integrable h).integrableOn (lp_one_integrable g).integrableOn,
          heq_I sp hsp_m, sub_self]
    have hae_neg : ∫ x in {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x < 0},
        ((h - g : Lp ℝ 1 μ) x) ∂μ = 0 := by
      set sn := {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x < 0}
      have hsn_m : MeasurableSet sn := measurableSet_lt
        (Lp.aestronglyMeasurable (h - g)).stronglyMeasurable_mk.measurable measurable_const
      have h1 : (fun x ↦ ((h - g : Lp ℝ 1 μ) : α → ℝ) x) =ᵐ[μ.restrict sn]
          fun x ↦ (h : α → ℝ) x - (g : α → ℝ) x := (Lp.coeFn_sub h g).restrict
      rw [integral_congr_ae h1,
          integral_sub (lp_one_integrable h).integrableOn (lp_one_integrable g).integrableOn,
          heq_I sn hsn_m, sub_self]
    have hnn_int : ∫ x, |(h - g : Lp ℝ 1 μ) x| ∂μ = 0 := by
      set sp := {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x ≥ 0}
      set sn := {x | (Lp.aestronglyMeasurable (h - g)).mk (h - g) x < 0}
      have hsp_m : MeasurableSet sp := measurableSet_le measurable_const
        (Lp.aestronglyMeasurable (h - g)).stronglyMeasurable_mk.measurable
      have hsn_m : MeasurableSet sn := measurableSet_lt
        (Lp.aestronglyMeasurable (h - g)).stronglyMeasurable_mk.measurable measurable_const
      have hdisj : Disjoint sp sn := Set.disjoint_left.mpr fun x h1 h2 ↦
        not_lt_of_ge (show (0 : ℝ) ≤ (Lp.aestronglyMeasurable (h - g)).mk (h - g) x from h1) h2
      have hunion : sp ∪ sn = univ := by ext x; simp [sp, sn, le_or_gt]
      rw [← setIntegral_univ, ← hunion,
          setIntegral_union hdisj hsn_m (lp_one_integrable (h - g)).abs.integrableOn
            (lp_one_integrable (h - g)).abs.integrableOn]
      have h1 : ∫ x in sp, |(h - g : Lp ℝ 1 μ) x| ∂μ = 0 := by
        rw [← hae_sub]
        exact integral_congr_ae (by
          filter_upwards [(Lp.aestronglyMeasurable (h - g)).ae_eq_mk.restrict,
            ae_restrict_mem hsp_m] with x hmk hnn
          exact abs_of_nonneg (by rwa [hmk]))
      have h2 : ∫ x in sn, |(h - g : Lp ℝ 1 μ) x| ∂μ = 0 := by
        rw [← neg_zero, ← hae_neg, ← integral_neg]
        exact integral_congr_ae (by
          filter_upwards [(Lp.aestronglyMeasurable (h - g)).ae_eq_mk.restrict,
            ae_restrict_mem hsn_m] with x hmk hlt
          exact abs_of_neg (by rwa [hmk]))
      rw [h1, h2, add_zero]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (lp_one_integrable (h - g)).abs).mp hnn_int
    filter_upwards [hae0, Lp.coeFn_sub h g] with x hx hsub
    have h0 : |((h - g : Lp ℝ 1 μ) : α → ℝ) x| = 0 := hx
    rw [hsub] at h0; exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  subst hhg
  exact ⟨φ, hw Λ⟩

end OptimizationDynamics.Foundations.MeasureTheory.DunfordPettisTheorem
