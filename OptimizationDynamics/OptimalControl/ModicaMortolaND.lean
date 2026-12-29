/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ModicaMortola1D
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional Modica–Mortola Phase-Field Γ-Convergence (All d ≥ 1)

Lifts `ModicaMortola1D.lean` to arbitrary dimension `d = n + 1 ≥ 1` on any axis-aligned box
`Q = ∏ i : Fin d, (a i, b i) ⊂ ℝ^d`, reusing `doubleWell s = (1 - s²)²`,
`mmPrimitive s = s - s³/3`, `mmSurfaceTension = 4 / 3`, and `tanhTransition`:

1. **Exact `d`-D pointwise AM–GM & isotropic gradient lower bound**
   (`mm_pointwise_amgm_nd`, `mm_energy_ge_tv_nd`, `mm_energy_ge_dir_tv_nd`):
   `∫_Q |1 - u²| ‖∇u‖₂ ≤ F_ε(u)` and `∫_Q |∂_i (Φ ∘ u)| ≤ F_ε(u)` for every `i : Fin d`.
2. **Exact `d`-D double-well concentration bound** (`mm_doubleWell_integral_le_nd`):
   `∫_Q (1 - u²)² ≤ 2 ε F_ε(u)`.
3. **Unconditional `d`-D `liminf` inequality for planar interfaces** (`mm_liminf_planar_nd`):
   for ANY sequence of `C¹` functions `u_k` with `ε_k → 0⁺` such that
   `∫_Q |Φ(u_k x) - Φ(χ(x))| → 0` (where `χ(x) = if x₀ ≤ x i then 1 else -1`, `x₀ ∈ (a i, b i)`),
   **`mmSurfaceTension * mmSliceArea a b i ≤ liminf_{k → ∞} mmEnergyND a b (ε k) (u k)`**!
4. **Unconditional `d`-D planar-interface recovery sequence (`limsup` + `L¹` convergence +
   exact exponential rate `O(exp(-2 δ / ε))`)**:
   - `mm_planar_energy_eq_nd`: exact Fubini factorization
     `F_ε(tanh((x_i - x₀) / ε)) = mmSliceArea a b i * F_ε^{1D}(tanh((· - x₀) / ε))`.
   - `mm_planar_energy_le_nd`: universal upper bound `≤ (4 / 3) * mmSliceArea a b i`.
   - `mm_planar_energy_tendsto_nd`: exact limit `(4 / 3) * mmSliceArea a b i` as `ε_k → 0⁺`.
   - `mm_planar_l1_tendsto_nd`: exact `L¹(Q)` convergence to `if x₀ ≤ x i then 1 else -1`.
   - `mm_planar_energy_gap_le_nd`: exact exponential gap
     `0 ≤ (4/3) * Area - F_ε(u_ε) ≤ 8 * Area * exp(-2 δ / ε)` where `δ = min (x₀ - a i) (b i - x₀)`.

Background references: Modica–Mortola (1977) and Braides (2002) (absent from `docs/references.bib`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace OptimizationDynamics.OptimalControl.ModicaMortolaND

open OptimizationDynamics.OptimalControl.ModicaMortola1D

/-- Open axis-aligned box `Q = ∏ i : Fin d, (a i, b i)` in `Fin d → ℝ`. -/
def mmBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ fun i : Fin d ↦ Ioo (a i) (b i)

/-- Cross-sectional `(d - 1)`-dimensional box obtained by dropping coordinate `i`. -/
def mmBoxSlice {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set (Fin n → ℝ) :=
  Set.pi univ fun j : Fin n ↦ Ioo (a (i.succAbove j)) (b (i.succAbove j))

/-- Exact `(d - 1)`-dimensional Lebesgue area `∏_{j ≠ i} (b_j - a_j)` of the slice `{x_i = x₀}`. -/
def mmSliceArea {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∏ j : Fin n, (b (i.succAbove j) - a (i.succAbove j))

/-- Squared Euclidean gradient norm `‖∇u(x)‖₂² = ∑ i, (∂_i u(x))²`. -/
def mmGradSq {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2

/-- Classical `d`-dimensional Modica–Mortola phase-field energy on `mmBox a b`:
`F_ε(u) = ∫_Q ((ε / 2) ‖∇u(x)‖₂² + (1 / (2 ε)) (1 - u(x)²)²) dx`. -/
def mmEnergyND {d : ℕ} (a b : Fin d → ℝ) (ε : ℝ) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in mmBox a b, ((ε / 2) * mmGradSq u x + (1 / (2 * ε)) * doubleWell (u x))

/-- Optimal `d`-D planar-interface recovery profile `u_ε(x) = tanh((x_i - x₀) / ε)`. -/
def tanhPlanarND {d : ℕ} (i : Fin d) (x₀ ε : ℝ) (x : Fin d → ℝ) : ℝ :=
  tanhTransition x₀ ε (x i)

/-- Sharp planar phase jump `χ(x) = +1` for `x_i ≥ x₀`, `-1` for `x_i < x₀`. -/
def planarJumpND {d : ℕ} (i : Fin d) (x₀ : ℝ) (x : Fin d → ℝ) : ℝ :=
  if x₀ ≤ x i then 1 else -1

lemma mmBox_measurableSet {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (mmBox a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

lemma mmBoxSlice_measurableSet {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (mmBoxSlice a b i) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

lemma mmBox_subset_closed {d : ℕ} (a b : Fin d → ℝ) :
    mmBox a b ⊆ Set.pi univ fun i : Fin d ↦ Icc (a i) (b i) :=
  fun _ hx i hi ↦ Ioo_subset_Icc_self (hx i hi)

lemma mmBox_isCompact_closure_integrableOn {d : ℕ} (a b : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (mmBox a b) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set (mmBox_subset_closed a b)

lemma mmBoxSlice_isCompact_closure_integrableOn {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (mmBoxSlice a b i) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (fun _ hx j hj ↦ Ioo_subset_Icc_self (hx j hj))

lemma mmSliceArea_nonneg {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) : 0 ≤ mmSliceArea a b i :=
  Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab (i.succAbove j))

lemma mmSliceArea_pos {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j < b j)
    (i : Fin (n + 1)) : 0 < mmSliceArea a b i :=
  Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab (i.succAbove j))

lemma volume_mmBoxSlice_toReal {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) :
    (volume (mmBoxSlice a b i)).toReal = mmSliceArea a b i := by
  unfold mmBoxSlice mmSliceArea
  have hpi : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hpi, Measure.pi_pi]
  simp_rw [Real.volume_Ioo]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hab (i.succAbove j))),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab (i.succAbove j)))]

/-- Exact Fubini factorization over coordinate `i` on `mmBox a b`. -/
lemma setIntegral_mmBox_piFinSuccAbove {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (mmBox a b) volume) :
    ∫ x in mmBox a b, f x =
      ∫ y in mmBoxSlice a b i, ∫ t in Ioo (a i) (b i), f (i.insertNth t y) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let ei := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hset : ei ⁻¹' mmBox a b = Ioo (a i) (b i) ×ˢ mmBoxSlice a b i := by
    ext ⟨t, y⟩
    simp only [mem_preimage, mem_prod, mmBox, mmBoxSlice, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro h
      refine ⟨by simpa [ei] using h i, fun j ↦ ?_⟩
      simpa [ei, Fin.insertNth_apply_succAbove] using h (i.succAbove j)
    · rintro ⟨ht, hy⟩ k
      by_cases hki : k = i
      · subst hki; simpa [ei] using ht
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa [ei, Fin.insertNth_apply_succAbove] using hy j
  have hind : ∫ x in mmBox a b, f x = ∫ p in Ioo (a i) (b i) ×ˢ mmBoxSlice a b i, f (ei p) := by
    rw [← integral_indicator (mmBox_measurableSet a b),
      ← integral_indicator (measurableSet_Ioo.prod (mmBoxSlice_measurableSet a b i))]
    have hcomp := hmp.symm.integral_comp' (g := (mmBox a b).indicator f)
    rw [← hcomp]
    congr 1; funext p
    have hiff : (ei p ∈ mmBox a b) ↔ p ∈ Ioo (a i) (b i) ×ˢ mmBoxSlice a b i := by
      change p ∈ ei ⁻¹' mmBox a b ↔ _; rw [hset]
    by_cases hp : p ∈ Ioo (a i) (b i) ×ˢ mmBoxSlice a b i
    · rw [Set.indicator_of_mem (hiff.mpr hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (mt hiff.mp hp), Set.indicator_of_notMem hp]
  have hf_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (ei p))
      ((volume.restrict (Ioo (a i) (b i))).prod (volume.restrict (mmBoxSlice a b i))) := by
    rw [Measure.prod_restrict]
    have h1 : Integrable ((mmBox a b).indicator f) volume :=
      (integrable_indicator_iff (mmBox_measurableSet a b)).mpr hf
    have h2 : Integrable (fun p ↦ (mmBox a b).indicator f (ei p)) volume :=
      (hmp.symm.integrable_comp_emb ei.measurableEmbedding).mpr h1
    refine (h2.integrableOn (s := Ioo (a i) (b i) ×ˢ mmBoxSlice a b i)).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioo.prod (mmBoxSlice_measurableSet a b i))
    have hmem : ei p ∈ mmBox a b := by
      change p ∈ ei ⁻¹' mmBox a b; rw [hset]; exact hp
    exact Set.indicator_of_mem hmem f
  rw [hind, show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
    ← Measure.prod_restrict]
  exact integral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ f (ei p)) hf_prod

lemma mmGradSq_nonneg {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ mmGradSq u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma continuous_mmGradSq {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (mmGradSq u) := by
  unfold mmGradSq
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  exact continuous_finsetSum _ fun i _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp hfd).pow 2

/-- **Exact `d`-D pointwise Modica–Mortola AM–GM inequality**:
`|1 - s²| * √(∑_i p_i²) ≤ (ε / 2) * ∑_i p_i² + (1 / (2 ε)) * (1 - s²)²`. -/
@[main_result, folklore]
theorem mm_pointwise_amgm_nd {d : ℕ} {ε : ℝ} (hε : 0 < ε) (s : ℝ) (p : Fin d → ℝ) :
    |1 - s ^ 2| * Real.sqrt (∑ i : Fin d, p i ^ 2) ≤
      (ε / 2) * (∑ i : Fin d, p i ^ 2) + (1 / (2 * ε)) * doubleWell s := by
  have h := modicaMortola_pointwise_amgm hε s (Real.sqrt (∑ i : Fin d, p i ^ 2))
  have hnn : 0 ≤ ∑ i : Fin d, p i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn] at h

/-- **Unconditional `d`-D Modica–Mortola isotropic total-variation lower bound**:
for ANY `C¹` function `u : (Fin d → ℝ) → ℝ` and ANY `ε > 0`:
`∫_Q |1 - u(x)²| ‖∇u(x)‖₂ dx ≤ mmEnergyND a b ε u`. -/
@[main_result, folklore]
theorem mm_energy_ge_tv_nd {d : ℕ} (a b : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in mmBox a b, |1 - u x ^ 2| * Real.sqrt (mmGradSq u x) ≤ mmEnergyND a b ε u := by
  have hcL : Continuous (fun x ↦ |1 - u x ^ 2| * Real.sqrt (mmGradSq u x)) :=
    ((continuous_const.sub (hu.continuous.pow 2)).abs).mul
      (continuous_mmGradSq hu).sqrt
  have hcR : Continuous (fun x ↦ (ε / 2) * mmGradSq u x + (1 / (2 * ε)) * doubleWell (u x)) :=
    (continuous_const.mul (continuous_mmGradSq hu)).add
      (continuous_const.mul ((continuous_const.sub (hu.continuous.pow 2)).pow 2))
  exact setIntegral_mono_on
    (mmBox_isCompact_closure_integrableOn a b hcL)
    (mmBox_isCompact_closure_integrableOn a b hcR)
    (mmBox_measurableSet a b)
    fun x _ ↦ mm_pointwise_amgm_nd hε (u x) (fun i ↦ fderiv ℝ u x (Pi.single i 1))

/-- **Unconditional `d`-D directional TV lower bound**:
`∫_Q |∂_i (mmPrimitive ∘ u)(x)| dx ≤ mmEnergyND a b ε u` for every coordinate `i : Fin d`. -/
theorem mm_energy_ge_dir_tv_nd {d : ℕ} (a b : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : Fin d) {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in mmBox a b, |1 - u x ^ 2| * |fderiv ℝ u x (Pi.single i 1)| ≤ mmEnergyND a b ε u := by
  have hcL : Continuous (fun x ↦ |1 - u x ^ 2| * |fderiv ℝ u x (Pi.single i 1)|) :=
    ((continuous_const.sub (hu.continuous.pow 2)).abs).mul
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (hu.continuous_fderiv (by decide))).abs)
  have hcM : Continuous (fun x ↦ |1 - u x ^ 2| * Real.sqrt (mmGradSq u x)) :=
    ((continuous_const.sub (hu.continuous.pow 2)).abs).mul
      (continuous_mmGradSq hu).sqrt
  have hle : ∫ x in mmBox a b, |1 - u x ^ 2| * |fderiv ℝ u x (Pi.single i 1)| ≤
      ∫ x in mmBox a b, |1 - u x ^ 2| * Real.sqrt (mmGradSq u x) :=
    setIntegral_mono_on
      (mmBox_isCompact_closure_integrableOn a b hcL)
      (mmBox_isCompact_closure_integrableOn a b hcM)
      (mmBox_measurableSet a b) fun x _ ↦
        mul_le_mul_of_nonneg_left
          (by
            rw [← Real.sqrt_sq_eq_abs]
            have hle_s : (fderiv ℝ u x (Pi.single i 1)) ^ 2 ≤ mmGradSq u x :=
              Finset.single_le_sum (f := fun j : Fin d ↦ (fderiv ℝ u x (Pi.single j 1)) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            exact Real.sqrt_le_sqrt hle_s)
          (abs_nonneg _)
  exact hle.trans (mm_energy_ge_tv_nd a b hε hu)

/-- **Unconditional `d`-D double-well concentration bound**:
`∫_Q (1 - u(x)²)² dx ≤ 2 ε * mmEnergyND a b ε u`! -/
@[main_result, folklore]
theorem mm_doubleWell_integral_le_nd {d : ℕ} (a b : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in mmBox a b, doubleWell (u x) ≤ 2 * ε * mmEnergyND a b ε u := by
  unfold mmEnergyND
  rw [← integral_const_mul]
  have hcL : Continuous (fun x ↦ doubleWell (u x)) :=
    (continuous_const.sub (hu.continuous.pow 2)).pow 2
  have hcR : Continuous (fun x ↦
      2 * ε * ((ε / 2) * mmGradSq u x + (1 / (2 * ε)) * doubleWell (u x))) :=
    continuous_const.mul
      ((continuous_const.mul (continuous_mmGradSq hu)).add (continuous_const.mul hcL))
  exact setIntegral_mono_on
    (mmBox_isCompact_closure_integrableOn a b hcL)
    (mmBox_isCompact_closure_integrableOn a b hcR)
    (mmBox_measurableSet a b) fun x _ ↦ by
      have h := doubleWell_le_two_eps_density hε (u x) (Real.sqrt (mmGradSq u x))
      rwa [Real.sq_sqrt (mmGradSq_nonneg u x)] at h

/-- **Unconditional `d`-D Modica–Mortola quantitative `liminf` inequality** for a planar interface
`{x_i = x₀}` inside any box `Q = ∏_j (a_j, b_j)` and any `0 < δ < min (x₀ - a_i) (b_i - x₀)`:
`mmSurfaceTension * mmSliceArea a b i ≤ mmEnergyND a b ε u + (2 / δ) * ∫_Q |Φ(u) - Φ(χ)|`! -/
@[main_result, folklore]
theorem mm_energy_ge_planar_sub_l1_nd {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ j, a j < b j) (i : Fin (n + 1)) {x₀ δ ε : ℝ}
    (hδ : 0 < δ) (hlo : a i + δ ≤ x₀) (hhi : x₀ + δ ≤ b i) (hε : 0 < ε)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    mmSurfaceTension * mmSliceArea a b i -
        δ⁻¹ * ∫ x in mmBox a b, |mmPrimitive (u x) - mmPrimitive (planarJumpND i x₀ x)| ≤
      mmEnergyND a b ε u := by
  let g : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ |1 - u x ^ 2| * |fderiv ℝ u x (Pi.single i 1)|
  let e : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ |mmPrimitive (u x) - mmPrimitive (planarJumpND i x₀ x)|
  have hg_cont : Continuous g :=
    ((continuous_const.sub (hu.continuous.pow 2)).abs).mul
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (hu.continuous_fderiv (by decide))).abs)
  have he_int : IntegrableOn e (mmBox a b) volume := by
    have h1 : IntegrableOn (fun x ↦ mmPrimitive (u x)) (mmBox a b) volume :=
      mmBox_isCompact_closure_integrableOn a b (continuous_mmPrimitive.comp hu.continuous)
    have h2 : IntegrableOn (fun x ↦ mmPrimitive (planarJumpND i x₀ x)) (mmBox a b) volume := by
      have hm : AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ ↦
          mmPrimitive (planarJumpND i x₀ x)) (volume.restrict (mmBox a b)) :=
        (continuous_mmPrimitive.measurable.comp
          (measurable_const.ite (measurableSet_le measurable_const (measurable_pi_apply i))
            measurable_const)).aestronglyMeasurable
      have hfin : volume (mmBox a b) ≠ ⊤ := by
        have hsub := measure_mono (μ := volume) (mmBox_subset_closed a b)
        have hc_fin : volume (Set.pi univ fun j : Fin (n + 1) ↦ Icc (a j) (b j)) < ⊤ :=
          (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
        exact (lt_of_le_of_lt hsub hc_fin).ne
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hfin)) hm
        (Eventually.of_forall fun x ↦ ?_)
      unfold planarJumpND mmPrimitive; split_ifs <;> norm_num
    exact (h1.sub h2).norm
  have hg_int : IntegrableOn g (mmBox a b) volume :=
    mmBox_isCompact_closure_integrableOn a b hg_cont
  have hslice : ∀ y : Fin n → ℝ,
      mmSurfaceTension - δ⁻¹ * ∫ t in Ioo (a i) (b i), e (i.insertNth t y) ≤
        ∫ t in Ioo (a i) (b i), g (i.insertNth t y) := fun y ↦ by
    let γ : ℝ → (Fin (n + 1) → ℝ) := fun t ↦ i.insertNth t y
    have hγ_c : Continuous γ := by
      rw [continuous_pi_iff]; intro k
      by_cases hki : k = i
      · subst hki; simpa [γ] using continuous_id'
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa [γ, Fin.insertNth_apply_succAbove] using continuous_const
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (Pi.single i (1 : ℝ)) t := fun t ↦ by
      have hf : HasFDerivAt γ
          (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
            if k = i then ContinuousLinearMap.id ℝ ℝ else 0) t := by
        refine hasFDerivAt_pi.mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki
          have heq : (fun s : ℝ ↦ γ s k) = id := funext fun s ↦ by simp [γ]
          rw [heq]; simpa using (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := t)
        · have heq : (fun s : ℝ ↦ γ s k) = fun _ ↦ γ 0 k := by
            funext s; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simp [γ, Fin.insertNth_apply_succAbove]
          rw [heq]; simpa [hki] using hasFDerivAt_const (γ 0 k) t
      refine hf.hasDerivAt.congr_deriv ?_
      ext k; by_cases hki : k = i
      · subst hki; simp [Pi.single_eq_same]
      · simp [hki]
    have hΦ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ mmPrimitive (u (γ s)))
        ((1 - u (γ t) ^ 2) * fderiv ℝ u (γ t) (Pi.single i 1)) t := fun t ↦ by
      have hu_d : HasDerivAt (fun s ↦ u (γ s)) (fderiv ℝ u (γ t) (Pi.single i 1)) t :=
        ((hu.differentiable (by decide) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)
      exact (hasDerivAt_mmPrimitive (u (γ t))).comp t hu_d
    have hΦ_dc : Continuous (fun t ↦ (1 - u (γ t) ^ 2) * fderiv ℝ u (γ t) (Pi.single i 1)) :=
      (continuous_const.sub ((hu.continuous.comp hγ_c).pow 2)).mul
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
          ((hu.continuous_fderiv (by decide)).comp hγ_c))
    have hvar : ∀ t₁ ∈ Ioo (a i) (a i + δ), ∀ t₂ ∈ Ioo (b i - δ) (b i),
        mmSurfaceTension - e (γ t₁) - e (γ t₂) ≤ ∫ t in Ioo (a i) (b i), g (γ t) := by
      intro t₁ ht₁ t₂ ht₂
      have h12 : t₁ ≤ t₂ := by linarith [ht₁.2, ht₂.1, hlo, hhi]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := t₂)
        (fun t _ ↦ hΦ_d t) (hΦ_dc.intervalIntegrable _ _)
      have hbd1 : |mmPrimitive (u (γ t₂)) - mmPrimitive (u (γ t₁))| ≤
          ∫ t in Ioo (a i) (b i), g (γ t) := by
        calc |mmPrimitive (u (γ t₂)) - mmPrimitive (u (γ t₁))|
            = |∫ t in t₁..t₂, (1 - u (γ t) ^ 2) * fderiv ℝ u (γ t) (Pi.single i 1)| := by
                rw [hftc]
          _ ≤ ∫ t in t₁..t₂, |(1 - u (γ t) ^ 2) * fderiv ℝ u (γ t) (Pi.single i 1)| :=
                intervalIntegral.abs_integral_le_integral_abs h12
          _ = ∫ t in Ioc t₁ t₂, g (γ t) := by
                rw [intervalIntegral.integral_of_le h12]
                refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ abs_mul _ _
          _ ≤ ∫ t in Ioo (a i) (b i), g (γ t) := by
                have hsub : Ioc t₁ t₂ ⊆ Ioo (a i) (b i) :=
                  fun t ht ↦ ⟨by linarith [ht₁.1, ht.1], by linarith [ht₂.2, ht.2]⟩
                exact setIntegral_mono_set
                  ((hg_cont.comp hγ_c).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (Eventually.of_forall hsub)
      have hj1 : planarJumpND i x₀ (γ t₁) = -1 := by
        unfold planarJumpND; simp [γ, not_le.mpr (by linarith [ht₁.2, hlo] : t₁ < x₀)]
      have hj2 : planarJumpND i x₀ (γ t₂) = 1 := by
        unfold planarJumpND; simp [γ, (by linarith [ht₂.1, hhi] : x₀ ≤ t₂)]
      have htri : mmSurfaceTension - e (γ t₁) - e (γ t₂) ≤
          |mmPrimitive (u (γ t₂)) - mmPrimitive (u (γ t₁))| := by
        rw [← mmPrimitive_jump]
        dsimp only [e]; rw [hj1, hj2]
        have h1 := le_abs_self (mmPrimitive (u (γ t₁)) - mmPrimitive (-1))
        have h2 := neg_le_abs (mmPrimitive (u (γ t₂)) - mmPrimitive 1)
        have h3 := le_abs_self (mmPrimitive (u (γ t₂)) - mmPrimitive (u (γ t₁)))
        linarith
      exact htri.trans hbd1
    set I₁ : Set ℝ := Ioo (a i) (a i + δ)
    set I₂ : Set ℝ := Ioo (b i - δ) (b i)
    have hI₁_sub : I₁ ⊆ Ioo (a i) (b i) := fun t ht ↦ ⟨ht.1, by linarith [ht.2, hlo, hhi]⟩
    have hI₂_sub : I₂ ⊆ Ioo (a i) (b i) := fun t ht ↦ ⟨by linarith [ht.1, hlo, hhi], ht.2⟩
    have hdisj : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      linarith [ht₁.2, ht₂.1, hlo, hhi]
    have hI₁_vol : volume I₁ = ENNReal.ofReal δ := by rw [Real.volume_Ioo]; congr 1; ring
    have hI₂_vol : volume I₂ = ENNReal.ofReal δ := by rw [Real.volume_Ioo]; congr 1; ring
    have he_c : IntegrableOn (fun t ↦ e (γ t)) (Ioo (a i) (b i)) volume := by
      have h1 : IntegrableOn (fun t ↦ mmPrimitive (u (γ t))) (Ioo (a i) (b i)) volume :=
        ((continuous_mmPrimitive.comp (hu.continuous.comp hγ_c)).continuousOn.integrableOn_Icc
          ).mono_set Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun t ↦ mmPrimitive (planarJumpND i x₀ (γ t)))
          (Ioo (a i) (b i)) volume := by
        have hm : AEStronglyMeasurable (fun t : ℝ ↦ mmPrimitive (planarJumpND i x₀ (γ t)))
            (volume.restrict (Ioo (a i) (b i))) := by
          have heq : (fun t : ℝ ↦ mmPrimitive (planarJumpND i x₀ (γ t))) =
              fun t ↦ mmPrimitive (if x₀ ≤ t then (1 : ℝ) else -1) := by
            funext t; simp [planarJumpND, γ]
          rw [heq]
          exact (continuous_mmPrimitive.measurable.comp
            (measurable_const.ite (measurableSet_le measurable_const measurable_id)
              measurable_const)).aestronglyMeasurable
        have hf : volume (Ioo (a i) (b i)) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hf)) hm
          (Eventually.of_forall fun t ↦ by unfold planarJumpND mmPrimitive; split_ifs <;> norm_num)
      exact (h1.sub h2).norm
    have hint_t2 : ∀ t₁ ∈ I₁,
        δ * (mmSurfaceTension - e (γ t₁)) - ∫ t₂ in I₂, e (γ t₂) ≤
          δ * ∫ t in Ioo (a i) (b i), g (γ t) := fun t₁ ht₁ ↦ by
      have hf2 : volume I₂ ≠ ⊤ := by rw [hI₂_vol]; exact ENNReal.ofReal_ne_top
      have hmono := setIntegral_mono_on
        (f := fun t₂ ↦ mmSurfaceTension - e (γ t₁) - e (γ t₂))
        ((integrableOn_const (C := mmSurfaceTension - e (γ t₁)) (hs := hf2)).sub
          (he_c.mono_set hI₂_sub))
        (integrableOn_const (C := ∫ t in Ioo (a i) (b i), g (γ t)) (hs := hf2))
        measurableSet_Ioo (hvar t₁ ht₁)
      rw [integral_sub (integrableOn_const (C := mmSurfaceTension - e (γ t₁)) (hs := hf2))
          (he_c.mono_set hI₂_sub),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        Measure.real_def, hI₂_vol, ENNReal.toReal_ofReal hδ.le] at hmono
      exact hmono
    have hf1 : volume I₁ ≠ ⊤ := by rw [hI₁_vol]; exact ENNReal.ofReal_ne_top
    have hc1 : IntegrableOn (fun _ : ℝ ↦ mmSurfaceTension) I₁ volume :=
      integrableOn_const (C := mmSurfaceTension) (hs := hf1)
    have hsub1 : IntegrableOn (fun t₁ ↦ mmSurfaceTension - e (γ t₁)) I₁ volume :=
      hc1.sub (he_c.mono_set hI₁_sub)
    have hmono1 := setIntegral_mono_on
      (f := fun t₁ ↦ δ * (mmSurfaceTension - e (γ t₁)) - ∫ t₂ in I₂, e (γ t₂))
      ((hsub1.const_mul δ).sub (integrableOn_const (C := ∫ t₂ in I₂, e (γ t₂)) (hs := hf1)))
      (integrableOn_const (C := δ * ∫ t in Ioo (a i) (b i), g (γ t)) (hs := hf1))
      measurableSet_Ioo hint_t2
    have hci2 : IntegrableOn (fun _ : ℝ ↦ ∫ t₂ in I₂, e (γ t₂)) I₁ volume :=
      integrableOn_const (C := ∫ t₂ in I₂, e (γ t₂)) (hs := hf1)
    rw [integral_sub (hsub1.const_mul δ) hci2,
        integral_const_mul,
        integral_sub hc1 (he_c.mono_set hI₁_sub),
        setIntegral_const, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Measure.real_def, hI₁_vol, ENNReal.toReal_ofReal hδ.le] at hmono1
    have hsum_e : (∫ t₁ in I₁, e (γ t₁)) + (∫ t₂ in I₂, e (γ t₂)) ≤
        ∫ t in Ioo (a i) (b i), e (γ t) := by
      rw [← setIntegral_union hdisj measurableSet_Ioo
        (he_c.mono_set hI₁_sub) (he_c.mono_set hI₂_sub)]
      exact setIntegral_mono_set he_c (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Set.union_subset hI₁_sub hI₂_sub))
    have hdiv : δ * δ * mmSurfaceTension - δ * ∫ t in Ioo (a i) (b i), e (γ t) ≤
        δ * δ * ∫ t in Ioo (a i) (b i), g (γ t) := by nlinarith
    exact le_of_mul_le_mul_left
      (by
        have : δ * δ * (mmSurfaceTension - δ⁻¹ * ∫ t in Ioo (a i) (b i), e (γ t)) =
            δ * δ * mmSurfaceTension - δ * ∫ t in Ioo (a i) (b i), e (γ t) := by
          field_simp [hδ.ne']
        linarith) (mul_pos hδ hδ)
  have h1 := setIntegral_mmBox_piFinSuccAbove a b i hg_int
  have h2 := setIntegral_mmBox_piFinSuccAbove a b i he_int
  have hS_fin : volume (mmBoxSlice a b i) ≠ ⊤ := by
    have hsub := measure_mono (μ := volume) (fun (y : Fin n → ℝ) hy j hj ↦
      Ioo_subset_Icc_self (hy j hj) : mmBoxSlice a b i ⊆ Set.pi univ fun j ↦ Icc _ _)
    exact (lt_of_le_of_lt hsub (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top).ne
  have hg_y_int : IntegrableOn (fun y ↦ ∫ t in Ioo (a i) (b i), g (i.insertNth t y))
      (mmBoxSlice a b i) volume := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let ei := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hi : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (ei p))
        ((volume.restrict (Ioo (a i) (b i))).prod (volume.restrict (mmBoxSlice a b i))) := by
      rw [Measure.prod_restrict]
      have h1' : Integrable ((mmBox a b).indicator g) volume :=
        (integrable_indicator_iff (mmBox_measurableSet a b)).mpr hg_int
      have h2' := (hmp.symm.integrable_comp_emb ei.measurableEmbedding).mpr h1'
      refine (h2'.integrableOn (s := Ioo (a i) (b i) ×ˢ mmBoxSlice a b i)).congr_fun
        (fun p hp ↦ ?_) (measurableSet_Ioo.prod (mmBoxSlice_measurableSet a b i))
      have hm : ei p ∈ mmBox a b := by
        intro k _; by_cases hki : k = i
        · subst hki; simpa [ei] using hp.1
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa [ei, Fin.insertNth_apply_succAbove] using hp.2 j (mem_univ j)
      exact Set.indicator_of_mem hm g
    exact hi.integral_prod_right
  have he_y_int : IntegrableOn (fun y ↦ ∫ t in Ioo (a i) (b i), e (i.insertNth t y))
      (mmBoxSlice a b i) volume := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let ei := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hi : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ e (ei p))
        ((volume.restrict (Ioo (a i) (b i))).prod (volume.restrict (mmBoxSlice a b i))) := by
      rw [Measure.prod_restrict]
      have h1' : Integrable ((mmBox a b).indicator e) volume :=
        (integrable_indicator_iff (mmBox_measurableSet a b)).mpr he_int
      have h2' := (hmp.symm.integrable_comp_emb ei.measurableEmbedding).mpr h1'
      refine (h2'.integrableOn (s := Ioo (a i) (b i) ×ˢ mmBoxSlice a b i)).congr_fun
        (fun p hp ↦ ?_) (measurableSet_Ioo.prod (mmBoxSlice_measurableSet a b i))
      have hm : ei p ∈ mmBox a b := by
        intro k _; by_cases hki : k = i
        · subst hki; simpa [ei] using hp.1
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa [ei, Fin.insertNth_apply_succAbove] using hp.2 j (mem_univ j)
      exact Set.indicator_of_mem hm e
    exact hi.integral_prod_right
  have hcS : IntegrableOn (fun _ : Fin n → ℝ ↦ mmSurfaceTension) (mmBoxSlice a b i) volume :=
    integrableOn_const (C := mmSurfaceTension) (hs := hS_fin)
  have hint_bd := setIntegral_mono_on
    (f := fun y ↦ mmSurfaceTension - δ⁻¹ * ∫ t in Ioo (a i) (b i), e (i.insertNth t y))
    (hcS.sub (he_y_int.const_mul δ⁻¹)) hg_y_int (mmBoxSlice_measurableSet a b i) fun y _ ↦ hslice y
  rw [integral_sub hcS (he_y_int.const_mul δ⁻¹),
    setIntegral_const, smul_eq_mul, Measure.real_def,
    volume_mmBoxSlice_toReal (fun j ↦ (hab j).le) i,
    integral_const_mul, ← h1, ← h2] at hint_bd
  linarith [mm_energy_ge_dir_tv_nd a b hε i hu, mul_comm mmSurfaceTension (mmSliceArea a b i)]

/-- **Unconditional `d`-D Modica–Mortola `liminf` inequality** for a planar interface `{x_i = x₀}`:
whenever `u_k ∈ C¹`, `ε_k > 0`, and `∫_Q |Φ(u_k) - Φ(χ)| → 0`,
`mmSurfaceTension * mmSliceArea a b i ≤ liminf_{k → ∞} mmEnergyND a b (ε k) (u k)`! -/
@[main_result, folklore]
theorem mm_liminf_planar_nd {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ j, a j < b j) (i : Fin (n + 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (a i) (b i))
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    {u : ℕ → (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k))
    (hL1 : Tendsto (fun k ↦
      ∫ x in mmBox a b, |mmPrimitive (u k x) - mmPrimitive (planarJumpND i x₀ x)|)
      atTop (𝓝 0))
    {L : ℝ} (hlim : ∀ᶠ k in atTop, mmEnergyND a b (ε k) (u k) ≤ L) :
    mmSurfaceTension * mmSliceArea a b i ≤ L := by
  set δ : ℝ := min (x₀ - a i) (b i - x₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  have hlo : a i + δ ≤ x₀ := by
    have h1 := min_le_left (x₀ - a i) (b i - x₀)
    have h2 : 0 < x₀ - a i := sub_pos.mpr hx₀.1
    have h3 : 0 < min (x₀ - a i) (b i - x₀) := lt_min h2 (sub_pos.mpr hx₀.2)
    dsimp only [δ]; linarith
  have hhi : x₀ + δ ≤ b i := by
    have h1 := min_le_right (x₀ - a i) (b i - x₀)
    have h2 : 0 < b i - x₀ := sub_pos.mpr hx₀.2
    have h3 : 0 < min (x₀ - a i) (b i - x₀) := lt_min (sub_pos.mpr hx₀.1) h2
    dsimp only [δ]; linarith
  have ht : Tendsto (fun k ↦ mmSurfaceTension * mmSliceArea a b i -
      δ⁻¹ * ∫ x in mmBox a b, |mmPrimitive (u k x) - mmPrimitive (planarJumpND i x₀ x)|)
      atTop (𝓝 (mmSurfaceTension * mmSliceArea a b i)) := by
    simpa using tendsto_const_nhds.sub (hL1.const_mul δ⁻¹)
  exact le_of_tendsto ht (by
    filter_upwards [hlim] with k hk
    exact (mm_energy_ge_planar_sub_l1_nd hab i hδ hlo hhi (hε k) (hu k)).trans hk)

lemma mmGradSq_tanhPlanarND {d : ℕ} (i : Fin d) (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    mmGradSq (tanhPlanarND i x₀ ε) x = (deriv (tanhTransition x₀ ε) (x i)) ^ 2 := by
  unfold mmGradSq
  have hd := hasDerivAt_tanhTransition x₀ hε (x i)
  have hproj : HasFDerivAt (fun z : Fin d → ℝ ↦ z i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
    hasFDerivAt_apply i x
  have hfd : HasFDerivAt (tanhPlanarND i x₀ ε)
      ((deriv (tanhTransition x₀ ε) (x i)) • ContinuousLinearMap.proj (R := ℝ) i) x := by
    change HasFDerivAt (tanhTransition x₀ ε ∘ fun z : Fin d → ℝ ↦ z i) _ x
    rw [hd.deriv]
    exact hd.comp_hasFDerivAt x hproj
  rw [hfd.fderiv, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exact `d`-D planar-interface energy factorization (Fubini)**:
`mmEnergyND a b ε (tanhPlanarND i x₀ ε) =
  mmSliceArea a b i * modicaMortolaEnergyC1 (a i) (b i) ε (tanhTransition x₀ ε)`! -/
@[main_result, folklore]
theorem mm_planar_energy_eq_nd {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mmEnergyND a b ε (tanhPlanarND i x₀ ε) =
      mmSliceArea a b i * modicaMortolaEnergyC1 (a i) (b i) ε (tanhTransition x₀ ε) := by
  let g1 : ℝ → ℝ := fun t ↦
    (ε / 2) * (deriv (tanhTransition x₀ ε) t) ^ 2 +
      (1 / (2 * ε)) * doubleWell (tanhTransition x₀ ε t)
  have hpt : (fun x : Fin (n + 1) → ℝ ↦
      (ε / 2) * mmGradSq (tanhPlanarND i x₀ ε) x +
        (1 / (2 * ε)) * doubleWell (tanhPlanarND i x₀ ε x)) =
      fun x ↦ g1 (x i) := by
    funext x; rw [mmGradSq_tanhPlanarND i x₀ hε x]; rfl
  have hg1_c : Continuous g1 := by
    have hd : deriv (tanhTransition x₀ ε) =
        fun t ↦ (1 / ε) * (1 - tanhTransition x₀ ε t ^ 2) :=
      funext fun t ↦ (hasDerivAt_tanhTransition x₀ hε t).deriv
    dsimp [g1, doubleWell]; rw [hd]
    have hc := (contDiff_tanhTransition x₀ ε).continuous
    continuity
  unfold mmEnergyND
  rw [hpt]
  have hf_int : IntegrableOn (fun x : Fin (n + 1) → ℝ ↦ g1 (x i)) (mmBox a b) volume :=
    mmBox_isCompact_closure_integrableOn a b (hg1_c.comp (continuous_apply i))
  rw [setIntegral_mmBox_piFinSuccAbove a b i hf_int]
  simp only [Fin.insertNth_apply_same, setIntegral_const, smul_eq_mul, Measure.real_def,
    volume_mmBoxSlice_toReal hab i]
  congr 1
  unfold modicaMortolaEnergyC1
  rw [intervalIntegral.integral_of_le (hab i), integral_Ioc_eq_integral_Ioo]

/-- **Universal `d`-D planar recovery upper bound**:
`mmEnergyND a b ε (tanhPlanarND i x₀ ε) ≤ (4 / 3) * mmSliceArea a b i`. -/
theorem mm_planar_energy_le_nd {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mmEnergyND a b ε (tanhPlanarND i x₀ ε) ≤ mmSurfaceTension * mmSliceArea a b i := by
  rw [mm_planar_energy_eq_nd hab i x₀ hε, mul_comm mmSurfaceTension]
  exact mul_le_mul_of_nonneg_left (tanhTransition_energy_le (hab i) hε) (mmSliceArea_nonneg hab i)

/-- **Exact `d`-D Modica–Mortola planar-interface energy convergence (`limsup` + `lim`)**:
`mmEnergyND a b (ε k) (tanhPlanarND i x₀ (ε k)) → mmSurfaceTension * mmSliceArea a b i`! -/
@[main_result, folklore]
theorem mm_planar_energy_tendsto_nd {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (a i) (b i))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ mmEnergyND a b (ε k) (tanhPlanarND i x₀ (ε k)))
      atTop (𝓝 (mmSurfaceTension * mmSliceArea a b i)) := by
  have heq : (fun k ↦ mmEnergyND a b (ε k) (tanhPlanarND i x₀ (ε k))) =
      fun k ↦ mmSliceArea a b i *
        modicaMortolaEnergyC1 (a i) (b i) (ε k) (tanhTransition x₀ (ε k)) :=
    funext fun k ↦ mm_planar_energy_eq_nd hab i x₀ (hε_pos k)
  rw [heq, mul_comm mmSurfaceTension]
  exact (tanhTransition_energy_tendsto hx₀ hε_pos hε_lim).const_mul (mmSliceArea a b i)

/-- **Exact `d`-D `L¹(Q)` convergence of the planar `tanh` recovery sequence** to `planarJumpND`. -/
@[main_result, folklore]
theorem mm_planar_l1_tendsto_nd {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) (x₀ : ℝ)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in mmBox a b, |tanhPlanarND i x₀ (ε k) x - planarJumpND i x₀ x|)
      atTop (𝓝 0) := by
  have heq : ∀ k, ∫ x in mmBox a b, |tanhPlanarND i x₀ (ε k) x - planarJumpND i x₀ x| =
      mmSliceArea a b i * ∫ t in Ioo (a i) (b i),
        |tanhTransition x₀ (ε k) t - (if x₀ ≤ t then 1 else -1)| := fun k ↦ by
    have hint : IntegrableOn (fun x : Fin (n + 1) → ℝ ↦
        |tanhPlanarND i x₀ (ε k) x - planarJumpND i x₀ x|) (mmBox a b) volume := by
      have hm1 : Measurable (fun x : Fin (n + 1) → ℝ ↦ tanhPlanarND i x₀ (ε k) x) :=
        (contDiff_tanhTransition x₀ (ε k)).continuous.measurable.comp (measurable_pi_apply i)
      have hm2 : Measurable (fun x : Fin (n + 1) → ℝ ↦ planarJumpND i x₀ x) :=
        measurable_const.ite (measurableSet_le measurable_const (measurable_pi_apply i))
          measurable_const
      have hm : AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ ↦
          |tanhPlanarND i x₀ (ε k) x - planarJumpND i x₀ x|) (volume.restrict (mmBox a b)) :=
        (continuous_abs.measurable.comp (hm1.sub hm2)).aestronglyMeasurable
      have hfin : volume (mmBox a b) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (mmBox_subset_closed a b))
          (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top).ne
      refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := hfin)) hm
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.mp (tanhReal_abs_le_one ((x i - x₀) / ε k))
      unfold tanhPlanarND tanhTransition planarJumpND
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [setIntegral_mmBox_piFinSuccAbove a b i hint]
    simp only [tanhPlanarND, planarJumpND, Fin.insertNth_apply_same, setIntegral_const,
      smul_eq_mul, Measure.real_def, volume_mmBoxSlice_toReal hab i]
  simp_rw [heq]
  simpa using (tanhTransition_l1_tendsto (hab i) hε_pos hε_lim).const_mul (mmSliceArea a b i)

/-- **Exact exponential `O(exp(-2 δ / ε))` convergence rate** for the `d`-D planar interface:
`0 ≤ (4 / 3) * Area - F_ε(u_ε) ≤ 8 * Area * exp(-2 δ / ε)` where `δ = min (x₀ - a i) (b i - x₀)`. -/
@[main_result, folklore]
theorem mm_planar_energy_gap_le_nd {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (n + 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (a i) (b i)) {ε : ℝ} (hε : 0 < ε) :
    let δ := min (x₀ - a i) (b i - x₀)
    mmSurfaceTension * mmSliceArea a b i - mmEnergyND a b ε (tanhPlanarND i x₀ ε) ≤
      8 * mmSliceArea a b i * Real.exp (-2 * δ / ε) := by
  intro δ
  have h1_gap : ∀ t : ℝ, 0 ≤ t → 1 - tanhReal t ≤ 2 * Real.exp (-2 * t) := fun t ht ↦ by
    unfold tanhReal
    have hd : 0 < Real.exp t + Real.exp (-t) := by positivity
    have hnum : 1 - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
        2 * Real.exp (-t) / (Real.exp t + Real.exp (-t)) := by field_simp [hd.ne']; ring
    rw [hnum, div_le_iff₀ hd]
    have hmul : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 ≤ Real.exp (-2 * t) * Real.exp (-t) := by positivity
    nlinarith
  have hΦ_lip : ∀ s : ℝ, |s| ≤ 1 → mmPrimitive 1 - mmPrimitive s ≤ 2 * (1 - s) := fun s hs ↦ by
    unfold mmPrimitive
    have hb := abs_le.mp hs
    have : (1 - 1 ^ 3 / 3) - (s - s ^ 3 / 3) = (1 - s) * (2 - s - s ^ 2) / 3 := by ring
    rw [this]
    have h1 : 0 ≤ 1 - s := by linarith [hb.2]
    have h2 : 2 - s - s ^ 2 ≤ 6 := by nlinarith [hb.1, hb.2]
    nlinarith
  have hδ_le_r : δ ≤ b i - x₀ := min_le_right _ _
  have hδ_le_l : δ ≤ x₀ - a i := min_le_left _ _
  have htb : (1 : ℝ) - tanhTransition x₀ ε (b i) ≤ 2 * Real.exp (-2 * δ / ε) := by
    unfold tanhTransition
    calc 1 - tanhReal ((b i - x₀) / ε)
        ≤ 2 * Real.exp (-2 * ((b i - x₀) / ε)) := h1_gap _ (div_nonneg (sub_pos.mpr hx₀.2).le hε.le)
      _ ≤ 2 * Real.exp (-2 * δ / ε) := by
          gcongr; have : -2 * ((b i - x₀) / ε) = -2 * (b i - x₀) / ε := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hta : (1 : ℝ) + tanhTransition x₀ ε (a i) ≤ 2 * Real.exp (-2 * δ / ε) := by
    have hodd : tanhTransition x₀ ε (a i) = -tanhReal ((x₀ - a i) / ε) := by
      unfold tanhTransition tanhReal
      have : (a i - x₀) / ε = -((x₀ - a i) / ε) := by ring
      rw [this, neg_neg, show Real.exp (-((x₀ - a i) / ε)) - Real.exp ((x₀ - a i) / ε) =
        -(Real.exp ((x₀ - a i) / ε) - Real.exp (-((x₀ - a i) / ε))) by ring]
      ring
    rw [hodd, show (1 : ℝ) + -tanhReal ((x₀ - a i) / ε) = 1 - tanhReal ((x₀ - a i) / ε) by ring]
    calc 1 - tanhReal ((x₀ - a i) / ε)
        ≤ 2 * Real.exp (-2 * ((x₀ - a i) / ε)) := h1_gap _ (div_nonneg (sub_pos.mpr hx₀.1).le hε.le)
      _ ≤ 2 * Real.exp (-2 * δ / ε) := by
          gcongr; have : -2 * ((x₀ - a i) / ε) = -2 * (x₀ - a i) / ε := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hgap1 : mmSurfaceTension - modicaMortolaEnergyC1 (a i) (b i) ε (tanhTransition x₀ ε) ≤
      8 * Real.exp (-2 * δ / ε) := by
    rw [← mmPrimitive_jump, tanhTransition_energy_eq (a i) (b i) x₀ hε]
    have hB := hΦ_lip (tanhTransition x₀ ε (b i)) (tanhReal_abs_le_one _)
    have hA_le : |tanhTransition x₀ ε (a i)| ≤ 1 := tanhReal_abs_le_one _
    have hA := hΦ_lip (-tanhTransition x₀ ε (a i)) (by rwa [abs_neg])
    have hodd_Φ : mmPrimitive (-tanhTransition x₀ ε (a i)) =
        -mmPrimitive (tanhTransition x₀ ε (a i)) := by unfold mmPrimitive; ring
    have h1_Φ : mmPrimitive (-1) = -mmPrimitive 1 := by unfold mmPrimitive; ring
    rw [hodd_Φ] at hA; rw [h1_Φ]
    linarith
  rw [mm_planar_energy_eq_nd hab i x₀ hε]
  calc mmSurfaceTension * mmSliceArea a b i -
        mmSliceArea a b i * modicaMortolaEnergyC1 (a i) (b i) ε (tanhTransition x₀ ε)
      = mmSliceArea a b i *
          (mmSurfaceTension - modicaMortolaEnergyC1 (a i) (b i) ε (tanhTransition x₀ ε)) := by ring
    _ ≤ mmSliceArea a b i * (8 * Real.exp (-2 * δ / ε)) :=
          mul_le_mul_of_nonneg_left hgap1 (mmSliceArea_nonneg hab i)
    _ = 8 * mmSliceArea a b i * Real.exp (-2 * δ / ε) := by ring

end OptimizationDynamics.OptimalControl.ModicaMortolaND
